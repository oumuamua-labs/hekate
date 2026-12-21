// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! RSA PKCS#1 v1.5 signature encoding for SHA-256 (RFC 8017 §9.2), as base-2^32 limbs.
//!
//! `EM = 0x00 || 0x01 || 0xFF… || 0x00 || DigestInfo || H`, as wide as the modulus.
//! Limbs run little-endian, hence the digest lands in limbs `0..8` with its word
//! order reversed, and the limbs above are the encoding constants.

use hekate_core::errors::{self, Error};

/// Fewest bytes ahead of `DigestInfo`, RFC 8017 §9.2 step 3.
const MIN_PREFIX: usize = 11;

/// Words of one SHA-256 digest.
pub const DIGEST_WORDS: usize = 8;

/// RFC 8017 §9.2 note 1, the `DigestInfo` DER prefix for `id-sha256`.
#[rustfmt::skip]
pub const DIGEST_INFO_SHA256: [u8; 19] = [
    0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01,
    0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20,
];

/// Encodes `digest`, big-endian words from `H[0]`,
/// into `em`, as wide as `em` and at least 62 bytes.
pub fn encode_sha256(digest: &[u32; DIGEST_WORDS], em: &mut [u32]) -> errors::Result<()> {
    let bytes = 4 * em.len();

    let info_at = match bytes.checked_sub(4 * DIGEST_WORDS + DIGEST_INFO_SHA256.len()) {
        Some(at) if at >= MIN_PREFIX => at,
        _ => {
            return Err(Error::Protocol {
                protocol: "rsa_pkcs1",
                message: "encoding narrower than 62 bytes",
            });
        }
    };

    em.fill(0);

    for i in 0..info_at + DIGEST_INFO_SHA256.len() {
        let byte = match i {
            0 => 0x00,
            1 => 0x01,
            i if i + 1 < info_at => 0xff,
            i if i + 1 == info_at => 0x00,
            i => DIGEST_INFO_SHA256[i - info_at],
        };

        let at = bytes - 1 - i;
        em[at / 4] |= u32::from(byte) << (8 * (at % 4));
    }

    for (j, limb) in em.iter_mut().take(DIGEST_WORDS).enumerate() {
        *limb = digest[digest_word_of_limb(j)];
    }

    Ok(())
}

/// Finds the digest word that limb `j` of the encoding holds.
pub fn digest_word_of_limb(j: usize) -> usize {
    DIGEST_WORDS - 1 - j
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use alloc::vec::Vec;

    /// RSA-2048, RSA-3072 and RSA-4096 encodings, in limbs.
    const WIDTHS: [usize; 3] = [64, 96, 128];

    /// `hekate rsa pkcs1 v1_5 sha256 statement`
    /// hashed with CPython `hashlib.sha256`.
    const DIGEST: [u32; DIGEST_WORDS] = [
        0xb692_4278,
        0xc87f_c712,
        0xefea_0807,
        0x2b20_75dc,
        0x134e_dafe,
        0x1c23_bf03,
        0x61a5_acdd,
        0x6bdb_36bc,
    ];

    fn encode(digest: &[u32; DIGEST_WORDS], limbs: usize) -> Vec<u32> {
        let mut em = vec![0u32; limbs];
        encode_sha256(digest, &mut em).unwrap();

        em
    }

    fn to_be_bytes(em: &[u32]) -> Vec<u8> {
        em.iter()
            .rev()
            .flat_map(|limb| limb.to_be_bytes())
            .collect()
    }

    #[test]
    fn digest_occupies_low_limbs_reversed() {
        let em = encode(&DIGEST, WIDTHS[0]);
        for j in 0..DIGEST_WORDS {
            assert_eq!(em[j], DIGEST[digest_word_of_limb(j)], "limb {j}");
        }
    }

    #[test]
    fn padding_is_independent_of_digest() {
        for limbs in WIDTHS {
            let padding = encode(&[0; DIGEST_WORDS], limbs);
            let em = encode(&DIGEST, limbs);

            assert_eq!(em[DIGEST_WORDS..], padding[DIGEST_WORDS..]);
            assert!(padding[..DIGEST_WORDS].iter().all(|&limb| limb == 0));
        }
    }

    #[test]
    fn encoding_matches_rfc_8017_byte_layout() {
        for limbs in WIDTHS {
            let bytes = to_be_bytes(&encode(&DIGEST, limbs));
            let digest_at = bytes.len() - 4 * DIGEST_WORDS;
            let info_at = digest_at - DIGEST_INFO_SHA256.len();

            assert_eq!(bytes[0], 0x00);
            assert_eq!(bytes[1], 0x01);
            assert!(bytes[2..info_at - 1].iter().all(|&b| b == 0xff));
            assert_eq!(bytes[info_at - 1], 0x00);
            assert_eq!(bytes[info_at..digest_at], DIGEST_INFO_SHA256);

            for (i, &word) in DIGEST.iter().enumerate() {
                let at = digest_at + 4 * i;
                assert_eq!(bytes[at..at + 4], word.to_be_bytes());
            }
        }
    }

    #[test]
    fn top_limb_leads_with_zero_and_one_octets() {
        for limbs in WIDTHS {
            assert_eq!(encode(&DIGEST, limbs)[limbs - 1], 0x0001_ffff);
        }
    }

    #[test]
    fn narrow_encoding_rejected() {
        // 15 limbs hold 60 bytes, two below the 62 the encoding needs
        let mut em = [0u32; 15];
        assert!(encode_sha256(&DIGEST, &mut em).is_err());
    }
}
