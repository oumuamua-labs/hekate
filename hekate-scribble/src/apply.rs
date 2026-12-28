// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! [`apply_mutation`] writes a tamper into a witness and checks nothing,
//! which suits a test that goes on to prove the tampered trace.
//!
//! # Examples
//!
//! ```
//! use hekate_core::trace::{ColumnType, Trace, TraceBuilder};
//! use hekate_math::Block256 as F;
//! use hekate_program::ProgramWitness;
//! use hekate_scribble::apply::apply_mutation;
//! use hekate_scribble::{Mutation, Target};
//!
//! # fn main() -> hekate_core::errors::Result<()> {
//! let trace = TraceBuilder::new(&[ColumnType::B32], 2)?.build();
//! let mut witness = ProgramWitness::<F>::new(trace);
//!
//! // Sets bits 0 and 2 of the last word, which is zero until then
//! let flip = Mutation::BitFlip {
//!     target: Target::Main,
//!     col: 0,
//!     row: 3,
//!     mask: 0b101,
//! };
//!
//! apply_mutation(&mut witness, &flip);
//!
//! let word: F = witness.trace.get_element(0, 3)?.to_tower();
//! assert_eq!(word, F::from(5u128));
//! # Ok(())
//! # }
//! ```

use crate::mutation::Mutation;
use hekate_core::trace::{ColumnTrace, TraceColumn};
use hekate_math::{Bit, Block8, Block16, Block32, Block64, Block128, HardwareField, TowerField};
use hekate_program::ProgramWitness;

/// Writes `mutation` into `witness`, and panics if it names
/// a table, column or row that the witness does not have.
pub fn apply_mutation<F: TowerField>(
    witness: &mut ProgramWitness<F, ColumnTrace>,
    mutation: &Mutation,
) {
    match mutation {
        Mutation::BitFlip {
            target,
            col,
            row,
            mask,
        } => xor_cell(target.resolve_mut(witness), *col, *row, *mask),
        Mutation::OutOfBounds {
            target,
            col,
            row,
            value,
        } => {
            let trace = target.resolve_mut(witness);
            write_value(column_at_mut(trace, *col), *col, *row, *value);
        }
        Mutation::FlipSelector { target, col, row } => {
            flip_bit_cell(target.resolve_mut(witness), *col, *row)
        }
        Mutation::SwapRows {
            target,
            row_a,
            row_b,
        } => {
            let trace = target.resolve_mut(witness);
            for column in &mut trace.columns {
                swap_cells(column, *row_a, *row_b);
            }
        }
        Mutation::SwapColumns {
            target,
            cols,
            row_a,
            row_b,
        } => {
            let trace = target.resolve_mut(witness);
            for col in cols {
                swap_cells(column_at_mut(trace, *col), *row_a, *row_b);
            }
        }
        Mutation::DuplicateRow {
            target,
            src_row,
            dst_row,
        } => {
            let trace = target.resolve_mut(witness);
            for column in &mut trace.columns {
                copy_cell(column, *src_row, *dst_row);
            }
        }
        Mutation::CopyColumns {
            target,
            cols,
            src_row,
            dst_row,
        } => {
            let trace = target.resolve_mut(witness);
            for col in cols {
                copy_cell(column_at_mut(trace, *col), *src_row, *dst_row);
            }
        }
        Mutation::ColumnUniformWrite { target, col, value } => {
            let trace = target.resolve_mut(witness);
            let column = column_at_mut(trace, *col);
            let n = column_len(column);

            for row in 0..n {
                write_value(column, *col, row, *value);
            }
        }
        Mutation::RowSegmentZero { target, rows, cols } => {
            let trace = target.resolve_mut(witness);
            for &col in cols {
                for &row in rows {
                    write_value(column_at_mut(trace, col), col, row, 0);
                }
            }
        }
        Mutation::MonotonicReplace {
            target,
            col,
            base,
            step,
        } => {
            let trace = target.resolve_mut(witness);
            let column = column_at_mut(trace, *col);
            let n = column_len(column);

            for row in 0..n {
                let value = base.wrapping_add((row as u128).wrapping_mul(*step));
                write_value(column, *col, row, value);
            }
        }
        Mutation::Compound(mutations) => {
            for m in mutations {
                apply_mutation(witness, m);
            }
        }
    }
}

fn column_len(column: &TraceColumn) -> usize {
    match column {
        TraceColumn::Bit(v) => v.len(),
        TraceColumn::B8(v) => v.len(),
        TraceColumn::B16(v) => v.len(),
        TraceColumn::B32(v) => v.len(),
        TraceColumn::B64(v) => v.len(),
        TraceColumn::B128(v) => v.len(),
    }
}

/// Writes the tower integer `value` into one cell,
/// in the hardware basis that traces are stored in.
fn write_value(column: &mut TraceColumn, col: usize, row: usize, value: u128) {
    match column {
        TraceColumn::Bit(v) => *row_mut(v, col, row) = Bit::from(value),
        TraceColumn::B8(v) => *row_mut(v, col, row) = Block8::from(value).to_hardware(),
        TraceColumn::B16(v) => *row_mut(v, col, row) = Block16::from(value).to_hardware(),
        TraceColumn::B32(v) => *row_mut(v, col, row) = Block32::from(value).to_hardware(),
        TraceColumn::B64(v) => *row_mut(v, col, row) = Block64::from(value).to_hardware(),
        TraceColumn::B128(v) => *row_mut(v, col, row) = Block128::from(value).to_hardware(),
    }
}

fn column_at_mut(trace: &mut ColumnTrace, col: usize) -> &mut TraceColumn {
    let n = trace.columns.len();
    trace
        .columns
        .get_mut(col)
        .unwrap_or_else(|| panic!("apply_mutation: column {col} out of bounds (trace has {n})"))
}

/// Flips in one cell the tower bits that `mask` sets.
fn xor_cell(trace: &mut ColumnTrace, col: usize, row: usize, mask: u128) {
    match column_at_mut(trace, col) {
        TraceColumn::Bit(v) => *row_mut(v, col, row) += Bit::from(mask),
        TraceColumn::B8(v) => *row_mut(v, col, row) += Block8::from(mask).to_hardware(),
        TraceColumn::B16(v) => *row_mut(v, col, row) += Block16::from(mask).to_hardware(),
        TraceColumn::B32(v) => *row_mut(v, col, row) += Block32::from(mask).to_hardware(),
        TraceColumn::B64(v) => *row_mut(v, col, row) += Block64::from(mask).to_hardware(),
        TraceColumn::B128(v) => *row_mut(v, col, row) += Block128::from(mask).to_hardware(),
    }
}

fn flip_bit_cell(trace: &mut ColumnTrace, col: usize, row: usize) {
    match column_at_mut(trace, col) {
        TraceColumn::Bit(v) => {
            let cell = row_mut(v, col, row);
            *cell = Bit::from(cell.get() ^ 1);
        }
        other => panic!(
            "FlipSelector requires a Bit column; column {col} is {:?}",
            other.column_type()
        ),
    }
}

fn swap_cells(column: &mut TraceColumn, a: usize, b: usize) {
    match column {
        TraceColumn::Bit(v) => v.swap(a, b),
        TraceColumn::B8(v) => v.swap(a, b),
        TraceColumn::B16(v) => v.swap(a, b),
        TraceColumn::B32(v) => v.swap(a, b),
        TraceColumn::B64(v) => v.swap(a, b),
        TraceColumn::B128(v) => v.swap(a, b),
    }
}

fn copy_cell(column: &mut TraceColumn, src: usize, dst: usize) {
    match column {
        TraceColumn::Bit(v) => v[dst] = v[src],
        TraceColumn::B8(v) => v[dst] = v[src],
        TraceColumn::B16(v) => v[dst] = v[src],
        TraceColumn::B32(v) => v[dst] = v[src],
        TraceColumn::B64(v) => v[dst] = v[src],
        TraceColumn::B128(v) => v[dst] = v[src],
    }
}

fn row_mut<T>(v: &mut [T], col: usize, row: usize) -> &mut T {
    let n = v.len();
    v.get_mut(row).unwrap_or_else(|| {
        panic!("apply_mutation: row {row} out of bounds in column {col} (column has {n})")
    })
}
