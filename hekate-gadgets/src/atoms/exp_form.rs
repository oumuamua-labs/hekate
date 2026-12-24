// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Integers as exponents of a primitive element of GF(2^128)*.
//!
//! `x` travels as `G^x`: integer addition is a field multiplication
//! and `x · 2^j` is `j` Frobenius squarings. Every integer an AIR
//! carries this way must stay below the group order `2^128 - 1`;
//! past it the exponent wraps and the relation is void.

use hekate_core::errors::{self, Error};
use hekate_math::{BinaryFieldExtras, Flat, HardwareField, TowerField};

pub const GROUP_BITS: usize = 128;

const GROUP_ORDER: u128 = u128::MAX;
const GROUP_ORDER_PRIMES: [u128; 9] = [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721];

/// Half of GF(2^128)* is primitive.
const SEARCH_WINDOW: u128 = 4096;

/// `pow2[i] = G^(2^i)` for a primitive `G`.
#[derive(Clone, Debug)]
pub struct ExpBasis<F: HardwareField> {
    pow2: [Flat<F>; GROUP_BITS],
}

impl<F: TowerField + BinaryFieldExtras + HardwareField> ExpBasis<F> {
    /// # Errors
    /// `F` is not GF(2^128), or no primitive
    /// element was found in the search window.
    pub fn new() -> errors::Result<Self> {
        if F::BITS != GROUP_BITS {
            return Err(Error::Protocol {
                protocol: "exp_form",
                message: "exponent form needs GF(2^128); smaller towers have a \
                          group order below the column sums a bignum AIR produces",
            });
        }

        let generator = primitive_element::<F>().ok_or(Error::Protocol {
            protocol: "exp_form",
            message: "no primitive element of GF(2^128)* in the search window",
        })?;

        let mut pow2 = [Flat::from_raw(F::ZERO); GROUP_BITS];
        let mut acc = generator;

        for slot in pow2.iter_mut() {
            *slot = acc.to_hardware();
            acc = acc.square();
        }

        Ok(Self { pow2 })
    }

    pub fn tower_pow2(&self) -> [F; GROUP_BITS] {
        core::array::from_fn(|i| self.pow2[i].to_tower())
    }
}

fn pow<F: TowerField + BinaryFieldExtras>(base: F, mut exp: u128) -> F {
    let mut acc = F::ONE;
    let mut sq = base;

    while exp != 0 {
        if exp & 1 == 1 {
            acc *= sq;
        }

        sq = sq.square();
        exp >>= 1;
    }

    acc
}

/// Candidates start above 2^64: lower tower coordinates
/// lie in GF(2^64), whose element orders divide 2^64 - 1.
fn primitive_element<F: TowerField + BinaryFieldExtras>() -> Option<F> {
    let base = 1u128 << 64;

    (base..base + SEARCH_WINDOW).map(F::from).find(|&g| {
        GROUP_ORDER_PRIMES
            .iter()
            .all(|&p| pow(g, GROUP_ORDER / p) != F::ONE)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use hekate_math::{Block64, Block128};

    type F = Block128;

    #[test]
    fn generator_has_full_order() {
        let g = ExpBasis::<F>::new().unwrap().tower_pow2()[0];

        for &p in &GROUP_ORDER_PRIMES {
            assert_ne!(pow(g, GROUP_ORDER / p), F::ONE);
        }

        assert_eq!(pow(g, GROUP_ORDER), F::ONE);
    }

    #[test]
    fn narrow_towers_are_rejected() {
        assert!(ExpBasis::<Block64>::new().is_err());
    }

    #[test]
    fn squarings_are_doublings_of_the_exponent() {
        let basis = ExpBasis::<F>::new().unwrap();
        let g = basis.pow2[0].to_tower();

        for (i, power) in basis.pow2.iter().enumerate() {
            assert_eq!(power.to_tower(), pow(g, 1u128 << i));
        }

        assert_eq!(basis.tower_pow2()[..], basis.pow2.map(Flat::to_tower)[..]);
    }

    #[test]
    fn addition_is_multiplication() {
        let g = ExpBasis::<F>::new().unwrap().tower_pow2()[0];

        let a = 0x1234_5678_9abc_def0u128;
        let b = 0x0fed_cba9_8765_4321u128;

        assert_eq!(pow(g, a) * pow(g, b), pow(g, a + b));
    }

    #[test]
    fn frobenius_shifts_exponent() {
        let g = ExpBasis::<F>::new().unwrap().tower_pow2()[0];

        let x = 0xdead_beef_u128;

        let mut acc = pow(g, x);
        for j in 1..=32 {
            acc = acc.square();
            assert_eq!(acc, pow(g, x << j), "j = {j}");
        }
    }
}
