// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use hekate_core::errors::{self, Error};
use subtle::{Choice, ConditionallySelectable};

pub const LIMB_BITS: usize = 32;

/// Divides `t` by `n` branch-free into `q`, leaving the remainder
/// in the low words of `acc`, one word wider than `n`.
pub fn divrem(t: &[u32], n: &[u32], q: &mut [u32], acc: &mut [u32]) -> errors::Result<()> {
    let limbs = q.len();

    q.fill(0);
    acc.fill(0);

    let mut overflow = 0u32;
    for bit in (0..t.len() * LIMB_BITS).rev() {
        let mut carry = (t[bit / LIMB_BITS] >> (bit % LIMB_BITS)) & 1;
        for limb in acc.iter_mut() {
            let out = *limb >> (LIMB_BITS - 1);
            *limb = (*limb << 1) | carry;
            carry = out;
        }

        let ge = geq(acc, n);
        sub_masked(acc, n, ge);

        let take = ge.unwrap_u8() as u32;
        let fits = u32::from(bit < limbs * LIMB_BITS);

        overflow |= take & (fits ^ 1);
        q[(bit / LIMB_BITS) % limbs] |= (take & fits) << (bit % LIMB_BITS);
    }

    if overflow != 0 {
        return Err(Error::Protocol {
            protocol: "modmul_chiplet",
            message: "quotient outruns its limbs",
        });
    }

    Ok(())
}

/// Measures the bit length of a public little-endian value.
pub fn bit_length(words: &[u32]) -> usize {
    words.iter().rposition(|&word| word != 0).map_or(0, |i| {
        LIMB_BITS * (i + 1) - words[i].leading_zeros() as usize
    })
}

/// Reads bits `start..start + len` of little-endian `words`,
/// zero past their end; `len` is at most 128.
pub fn bits(words: &[u32], start: usize, len: usize) -> u128 {
    let first = start / LIMB_BITS;

    let word = |j: usize| u128::from(words.get(first + j).copied().unwrap_or(0));

    let low = word(0) | word(1) << 32 | word(2) << 64 | word(3) << 96;

    let value = match start % LIMB_BITS {
        0 => low,
        shift => (low >> shift) | (word(4) << (128 - shift)),
    };

    match len {
        128.. => value,
        _ => value & ((1u128 << len) - 1),
    }
}

/// Multiplies `a` by `b` into `out`, `a.len() + b.len()` limbs, schoolbook and branch-free.
pub fn mul(a: &[u32], b: &[u32], out: &mut [u32]) {
    out.fill(0);

    for (i, &ai) in a.iter().enumerate() {
        let mut carry = 0u64;
        for (j, &bj) in b.iter().enumerate() {
            let t = u64::from(ai) * u64::from(bj) + u64::from(out[i + j]) + carry;

            out[i + j] = t as u32;
            carry = t >> LIMB_BITS;
        }

        out[i + b.len()] = carry as u32;
    }
}

/// Writes the borrow out of every bit of `a − b` into `out`,
/// branch-free; its top bit is the borrow out of `a − b`.
pub fn borrows(a: &[u32], b: &[u32], out: &mut [u32]) {
    let mut borrow = 0u64;
    for k in 0..a.len() {
        let d = u64::from(a[k])
            .wrapping_sub(u64::from(b[k]))
            .wrapping_sub(borrow);

        let next = d >> 63;
        let into = a[k] ^ b[k] ^ (d as u32);

        out[k] = (into >> 1) | ((next as u32) << (LIMB_BITS - 1));
        borrow = next;
    }
}

/// Whether `r >= n`: `r - n` borrows out
/// of the top limb exactly when `r < n`.
fn geq(r: &[u32], n: &[u32]) -> Choice {
    let limbs = n.len();

    let mut borrow = 0u64;
    for k in 0..limbs {
        let d = u64::from(r[k])
            .wrapping_sub(u64::from(n[k]))
            .wrapping_sub(borrow);

        borrow = d >> 63;
    }

    let top = u64::from(r[limbs]).wrapping_sub(borrow);

    !Choice::from((top >> 63) as u8)
}

fn sub_masked(r: &mut [u32], n: &[u32], take: Choice) {
    let limbs = n.len();

    let mut borrow = 0u32;
    for k in 0..limbs {
        let (d, b1) = r[k].overflowing_sub(u32::conditional_select(&0, &n[k], take));
        let (d, b2) = d.overflowing_sub(borrow);

        r[k] = d;
        borrow = u32::from(b1 | b2);
    }

    r[limbs] = r[limbs].wrapping_sub(borrow);
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use alloc::vec::Vec;

    fn from_u128(value: u128, limbs: usize) -> Vec<u32> {
        (0..limbs)
            .map(|k| match k < 4 {
                true => (value >> (32 * k)) as u32,
                false => 0,
            })
            .collect()
    }

    fn to_u128(limbs: &[u32]) -> u128 {
        limbs
            .iter()
            .enumerate()
            .fold(0u128, |acc, (k, &v)| acc | (u128::from(v) << (32 * k)))
    }

    #[test]
    fn mul_matches_wide_product() {
        let a = from_u128(0x0123_4567_89ab_cdef, 2);
        let b = from_u128(0xfedc_ba98_7654_3210, 2);

        let mut product = vec![0u32; 4];

        mul(&a, &b, &mut product);

        assert_eq!(
            to_u128(&product),
            0x0123_4567_89ab_cdefu128 * 0xfedc_ba98_7654_3210
        );
    }

    #[test]
    fn divrem_reproduces_dividend() {
        let t = from_u128(0xdead_beef_cafe_babe_1234_5678_9abc_def0, 8);
        let n = from_u128(0x0000_0000_0000_0001_0000_0000_0000_0003, 4);

        let mut q = vec![0u32; 4];
        let mut acc = vec![0u32; 5];

        divrem(&t, &n, &mut q, &mut acc).unwrap();

        let dividend = to_u128(&t[..4]);
        let modulus = to_u128(&n);

        assert_eq!(to_u128(&q), dividend / modulus);
        assert_eq!(to_u128(&acc[..4]), dividend % modulus);
    }

    #[test]
    fn divrem_rejects_wide_quotient() {
        let mut t = vec![0u32; 8];
        t[7] = 1;

        let n = from_u128(3, 4);

        let mut q = vec![0u32; 4];
        let mut acc = vec![0u32; 5];

        assert!(divrem(&t, &n, &mut q, &mut acc).is_err());
    }

    #[test]
    fn divrem_fills_quotient_past_modulus_width() {
        let t = from_u128(0xdead_beef_cafe_babe_1234_5678_9abc_def0, 4);
        let n = from_u128(0x0001_0000_0003, 2);

        let mut q = vec![0u32; 3];
        let mut acc = vec![0u32; 3];

        divrem(&t, &n, &mut q, &mut acc).unwrap();

        let dividend = to_u128(&t);
        let modulus = to_u128(&n);

        assert_eq!(to_u128(&q), dividend / modulus);
        assert_eq!(to_u128(&acc[..2]), dividend % modulus);
    }

    #[test]
    fn bits_read_across_words() {
        let value = 0xdead_beef_cafe_babe_1234_5678_9abc_def0u128;
        let words = from_u128(value, 4);

        for (start, len) in [(0, 128), (4, 36), (28, 64), (60, 68), (100, 40)] {
            let expected = match len {
                128 => value >> start,
                _ => (value >> start) & ((1u128 << len) - 1),
            };

            assert_eq!(bits(&words, start, len), expected, "{start}+{len}");
        }
    }

    #[test]
    fn borrows_match_bit_serial_subtraction() {
        let a = from_u128(0x0000_0001_8000_0000_0000_0000_0000_0005, 4);
        let b = from_u128(0x0000_0000_ffff_ffff_0000_0001_0000_0007, 4);

        let mut out = vec![0u32; 4];

        borrows(&a, &b, &mut out);

        let (a, b) = (to_u128(&a), to_u128(&b));

        let mut borrow = 0u128;
        for k in 0..128 {
            let (ak, bk) = ((a >> k) & 1, (b >> k) & 1);

            borrow = ((1 ^ ak) & bk) | ((1 ^ (ak ^ bk)) & borrow);

            assert_eq!((to_u128(&out) >> k) & 1, borrow, "bit {k}");
        }
    }

    #[test]
    fn bit_length_counts_to_top_bit() {
        assert_eq!(bit_length(&[0, 0]), 0);
        assert_eq!(bit_length(&[1, 0]), 1);
        assert_eq!(bit_length(&[0, 0x4000_0000]), 63);
        assert_eq!(bit_length(&crate::chiplets::modmul::PALLAS_P_MODULUS), 255);
    }
}
