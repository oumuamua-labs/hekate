// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use alloc::vec;
use alloc::vec::Vec;
use hekate_core::errors;
use hekate_core::trace::{ColumnType, TraceBuilder};
use hekate_math::{Block32, Block256};
use hekate_program::circuit::{Circuit, Col, ColRange};

use super::{ModmulCall, ModmulParams, Modulus, public_words, result_words, service};

type F = Block256;

/// Host columns of one modmul request, `x`, `y`, the result and,
/// for public moduli, the modulus, in that order from `phys_base`.
pub struct ModmulRequest {
    /// Left operand, 32-bit words.
    pub x: ColRange,

    /// Right operand, 32-bit words.
    pub y: ColRange,

    /// `x · y mod M`, or the whole `x · y` in unreduced tables, 32-bit words.
    pub result: ColRange,

    /// Modulus words, declared for public moduli only.
    pub modulus: Option<ColRange>,

    /// Shape of the table the request calls.
    params: ModmulParams,

    /// First physical column of the request in the host layout.
    phys_base: usize,
}

impl ModmulRequest {
    /// Counts the request's columns under `params`.
    pub fn columns(params: &ModmulParams) -> usize {
        2 * params.words + result_words(params) + public_words(params)
    }

    /// Lists the request's physical column types.
    pub fn layout(params: &ModmulParams) -> Vec<ColumnType> {
        vec![ColumnType::B32; Self::columns(params)]
    }

    /// Declares the request's columns, the first at
    /// physical column `phys_base` of the host layout.
    pub fn declare(cx: &mut Circuit<F>, params: &ModmulParams, phys_base: usize) -> Self {
        let x = cx.columns(params.words, ColumnType::B32);
        let y = cx.columns(params.words, ColumnType::B32);
        let result = cx.columns(result_words(params), ColumnType::B32);

        let modulus = match params.modulus {
            Modulus::Fixed(_) | Modulus::Unreduced => None,
            Modulus::Public => Some(cx.columns(params.words, ColumnType::B32)),
        };

        Self {
            x,
            y,
            result,
            modulus,
            params: *params,
            phys_base,
        }
    }

    /// Requests one product from the modmul table on each row `selector`
    /// marks, and pins the request's words to zero on every other row.
    pub fn connect(&self, cx: &mut Circuit<F>, selector: Col) -> errors::Result<()> {
        let values: Vec<Col> = self
            .x
            .iter()
            .chain(self.y.iter())
            .chain(self.result.iter())
            .chain(self.modulus.iter().flat_map(|m| m.iter()))
            .collect();

        cx.call(&service(&self.params), &values, selector)?;

        let cs = cx.cs();
        let idle = cs.one() + cs.col(selector.index());

        for col in values {
            cs.assert_zero_when(idle, cs.col(col.index()));
        }

        Ok(())
    }

    /// Writes the words of `call` into the row that requests
    /// it, refusing calls made under other parameters.
    pub fn write(
        &self,
        tb: &mut TraceBuilder,
        row: usize,
        call: &ModmulCall,
    ) -> errors::Result<()> {
        if call.params != self.params {
            return Err(errors::Error::Protocol {
                protocol: "modmul_chiplet",
                message: "the call belongs to another table",
            });
        }

        let groups = [
            Some(call.x()),
            Some(call.y()),
            Some(call.result()),
            self.modulus.map(|_| call.modulus()),
        ];

        let mut base = self.phys_base;
        for words in groups.into_iter().flatten() {
            for (j, &word) in words.iter().enumerate() {
                tb.set_b32(base + j, row, Block32::from(word))?;
            }

            base += words.len();
        }

        Ok(())
    }
}
