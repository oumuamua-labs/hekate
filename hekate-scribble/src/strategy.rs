// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! [`mutation_strategy`] draws the tampers of a random run, for use in a proptest of your own.
//!
//! # Examples
//!
//! ```
//! # use hekate_core::trace::{ColumnType, TraceBuilder};
//! # use hekate_math::Block256 as F;
//! # use hekate_program::ProgramWitness;
//! use hekate_scribble::strategy::mutation_strategy;
//! use hekate_scribble::{MutationKind, ScribbleConfig};
//! use proptest::prop_assert_eq;
//! use proptest::test_runner::TestRunner;
//!
//! # fn main() -> hekate_core::errors::Result<()> {
//! # let trace = TraceBuilder::new(&[ColumnType::B32; 3], 2)?.build();
//! # let witness = ProgramWitness::<F>::new(trace);
//! let config = ScribbleConfig::default().mutations([MutationKind::BitFlip]);
//! let tampers = mutation_strategy(&witness, &config);
//!
//! // The closure is where your own check of each tamper goes
//! let result = TestRunner::default().run(&tampers, |tamper| {
//!     prop_assert_eq!(tamper.kind(), Some(MutationKind::BitFlip));
//!     Ok(())
//! });
//!
//! assert!(result.is_ok());
//! # Ok(())
//! # }
//! ```

use crate::config::ScribbleConfig;
use crate::mutation::{Mutation, MutationKind};
use crate::target::Target;
use hekate_core::trace::{ColumnTrace, ColumnType};
use hekate_math::TowerField;
use hekate_program::ProgramWitness;
use proptest::prelude::*;
use proptest::sample::select;
use proptest::strategy::{BoxedStrategy, Union};
use std::sync::Arc;

/// The columns and rows of one table that a run may set to zero.
#[derive(Clone, Debug)]
struct Segment {
    target: Target,
    allowed_cols: Arc<[usize]>,
    allowed_rows: Arc<[usize]>,
}

/// One column of a table and the rows a config allows in it.
#[derive(Clone, Debug)]
pub(crate) struct ColumnRows {
    target: Target,
    col: usize,
    col_type: ColumnType,
    allowed_rows: Arc<[usize]>,
}

impl ColumnRows {
    /// Gives the allowed rows in ascending order.
    pub(crate) fn rows(&self) -> &[usize] {
        &self.allowed_rows
    }

    /// Counts the bits of one cell.
    pub(crate) fn width(&self) -> usize {
        col_mask(self.col_type).count_ones() as usize
    }

    /// Lists the flips of each single bit at `row`, the lowest bit first.
    pub(crate) fn bit_flips(&self, row: usize) -> impl Iterator<Item = Mutation> {
        let (target, col) = (self.target, self.col);

        (0..self.width()).map(move |bit| Mutation::BitFlip {
            target,
            col,
            row,
            mask: 1 << bit,
        })
    }
}

/// Builds a strategy that draws random tampers of `witness`
/// within the limits of `config`. It panics if none is left.
pub fn mutation_strategy<F: TowerField>(
    witness: &ProgramWitness<F, ColumnTrace>,
    config: &ScribbleConfig,
) -> BoxedStrategy<Mutation> {
    let shapes = snapshot(witness, config);
    let mut subs: Vec<BoxedStrategy<Mutation>> = Vec::new();

    if config.is_kind_allowed(MutationKind::BitFlip) {
        let columns = columns_for(MutationKind::BitFlip, &shapes, config);
        if !columns.is_empty() {
            subs.push(bitflip_strategy(columns));
        }
    }

    if config.is_kind_allowed(MutationKind::OutOfBounds) {
        let columns = columns_for(MutationKind::OutOfBounds, &shapes, config);
        if !columns.is_empty() {
            subs.push(out_of_bounds_strategy(columns));
        }
    }

    if config.is_kind_allowed(MutationKind::FlipSelector) {
        let columns = columns_for(MutationKind::FlipSelector, &shapes, config);
        if !columns.is_empty() {
            subs.push(flip_selector_strategy(columns));
        }
    }

    if config.is_kind_allowed(MutationKind::ColumnUniformWrite) {
        let columns = columns_for(MutationKind::ColumnUniformWrite, &shapes, config);
        if !columns.is_empty() {
            subs.push(column_uniform_write_strategy(columns));
        }
    }

    if config.is_kind_allowed(MutationKind::MonotonicReplace) {
        let columns = columns_for(MutationKind::MonotonicReplace, &shapes, config);
        if !columns.is_empty() {
            subs.push(monotonic_replace_strategy(columns));
        }
    }

    if config.is_kind_allowed(MutationKind::RowSegmentZero) {
        let segments = segments_for(&shapes, config);
        if !segments.is_empty() {
            subs.push(row_segment_zero_strategy(segments));
        }
    }

    let row_targets: Vec<(Target, Arc<[usize]>)> = shapes
        .iter()
        .filter_map(|(t, n, _)| {
            let rows: Vec<usize> = (0..*n).filter(|r| config.is_row_allowed(*r)).collect();
            (rows.len() >= 2).then_some((*t, Arc::from(rows)))
        })
        .collect();

    if config.is_kind_allowed(MutationKind::SwapRows) && !row_targets.is_empty() {
        subs.push(swap_rows_strategy(row_targets.clone()));
    }

    if config.is_kind_allowed(MutationKind::DuplicateRow) && !row_targets.is_empty() {
        subs.push(duplicate_row_strategy(row_targets));
    }

    if subs.is_empty() {
        panic!(
            "mutation_strategy: no candidate mutations.\n  config = {:?}\n  witness shapes = {:?}",
            config, shapes,
        );
    }

    Union::new(subs).boxed()
}

/// Lists the columns `config` allows, each with its allowed rows.
pub(crate) fn flippable_columns<F: TowerField>(
    witness: &ProgramWitness<F, ColumnTrace>,
    config: &ScribbleConfig,
) -> Vec<ColumnRows> {
    columns_for(MutationKind::BitFlip, &snapshot(witness, config), config)
}

/// Lists the tables `config` allows, each with its height and column types.
fn snapshot<F: TowerField>(
    witness: &ProgramWitness<F, ColumnTrace>,
    config: &ScribbleConfig,
) -> Vec<(Target, usize, Vec<ColumnType>)> {
    let mut out = Vec::new();
    if config.is_target_allowed(Target::Main) {
        push_shape(&mut out, Target::Main, &witness.trace);
    }

    for (i, ct) in witness.chiplet_traces.iter().enumerate() {
        let target = Target::Chiplet(i);
        if config.is_target_allowed(target) {
            push_shape(&mut out, target, ct);
        }
    }

    out
}

fn push_shape(
    out: &mut Vec<(Target, usize, Vec<ColumnType>)>,
    target: Target,
    trace: &ColumnTrace,
) {
    if trace.columns.is_empty() {
        return;
    }

    let num_rows = trace.columns[0].len();
    let col_types: Vec<ColumnType> = trace.columns.iter().map(|c| c.column_type()).collect();

    out.push((target, num_rows, col_types));
}

/// Lists the columns that `kind` may change, each with its allowed rows.
fn columns_for(
    kind: MutationKind,
    shapes: &[(Target, usize, Vec<ColumnType>)],
    config: &ScribbleConfig,
) -> Vec<ColumnRows> {
    let mut out = Vec::new();
    for (target, num_rows, col_types) in shapes {
        let allowed_rows: Vec<usize> = (0..*num_rows)
            .filter(|r| config.is_row_allowed(*r))
            .collect();

        if allowed_rows.is_empty() {
            continue;
        }

        let allowed_rows: Arc<[usize]> = Arc::from(allowed_rows);

        for (col, t) in col_types.iter().enumerate() {
            if !config.is_col_allowed(col) {
                continue;
            }

            if !kind_compatible(kind, *t) {
                continue;
            }

            out.push(ColumnRows {
                target: *target,
                col,
                col_type: *t,
                allowed_rows: Arc::clone(&allowed_rows),
            });
        }
    }

    out
}

fn kind_compatible(kind: MutationKind, t: ColumnType) -> bool {
    match kind {
        MutationKind::FlipSelector => matches!(t, ColumnType::Bit),
        _ => true,
    }
}

fn col_mask(t: ColumnType) -> u128 {
    match t {
        ColumnType::Bit => 1,
        ColumnType::B8 => 0xFF,
        ColumnType::B16 => 0xFFFF,
        ColumnType::B32 => 0xFFFF_FFFF,
        ColumnType::B64 => 0xFFFF_FFFF_FFFF_FFFF,
        ColumnType::B128 => u128::MAX,
    }
}

fn bitflip_strategy(columns: Vec<ColumnRows>) -> BoxedStrategy<Mutation> {
    select(columns)
        .prop_flat_map(|column| {
            let max = col_mask(column.col_type);
            let n = column.allowed_rows.len();

            (Just(column), 0..n, 1u128..=max)
        })
        .prop_map(|(column, row_idx, mask)| Mutation::BitFlip {
            target: column.target,
            col: column.col,
            row: column.allowed_rows[row_idx],
            mask,
        })
        .boxed()
}

fn out_of_bounds_strategy(columns: Vec<ColumnRows>) -> BoxedStrategy<Mutation> {
    select(columns)
        .prop_flat_map(|column| {
            let n = column.allowed_rows.len();
            (Just(column), 0..n, any::<u128>())
        })
        .prop_map(|(column, row_idx, value)| Mutation::OutOfBounds {
            target: column.target,
            col: column.col,
            row: column.allowed_rows[row_idx],
            value,
        })
        .boxed()
}

fn flip_selector_strategy(columns: Vec<ColumnRows>) -> BoxedStrategy<Mutation> {
    select(columns)
        .prop_flat_map(|column| {
            let n = column.allowed_rows.len();
            (Just(column), 0..n)
        })
        .prop_map(|(column, row_idx)| Mutation::FlipSelector {
            target: column.target,
            col: column.col,
            row: column.allowed_rows[row_idx],
        })
        .boxed()
}

fn swap_rows_strategy(targets: Vec<(Target, Arc<[usize]>)>) -> BoxedStrategy<Mutation> {
    select(targets)
        .prop_flat_map(|(target, rows)| {
            let n = rows.len();
            (Just(target), Just(rows), 0..n, 0..n)
        })
        .prop_filter("row_a != row_b", |(_, _, a, b)| a != b)
        .prop_map(|(target, rows, ia, ib)| Mutation::SwapRows {
            target,
            row_a: rows[ia],
            row_b: rows[ib],
        })
        .boxed()
}

fn duplicate_row_strategy(targets: Vec<(Target, Arc<[usize]>)>) -> BoxedStrategy<Mutation> {
    select(targets)
        .prop_flat_map(|(target, rows)| {
            let n = rows.len();
            (Just(target), Just(rows), 0..n, 0..n)
        })
        .prop_filter("src_row != dst_row", |(_, _, s, d)| s != d)
        .prop_map(|(target, rows, is, id)| Mutation::DuplicateRow {
            target,
            src_row: rows[is],
            dst_row: rows[id],
        })
        .boxed()
}

fn column_uniform_write_strategy(columns: Vec<ColumnRows>) -> BoxedStrategy<Mutation> {
    select(columns)
        .prop_flat_map(|column| {
            let max = col_mask(column.col_type);
            (Just(column), 0u128..=max)
        })
        .prop_map(|(column, value)| Mutation::ColumnUniformWrite {
            target: column.target,
            col: column.col,
            value,
        })
        .boxed()
}

fn monotonic_replace_strategy(columns: Vec<ColumnRows>) -> BoxedStrategy<Mutation> {
    select(columns)
        .prop_flat_map(|column| {
            let max = col_mask(column.col_type);
            (Just(column), 0u128..=max, 0u128..=max)
        })
        .prop_map(|(column, base, step)| Mutation::MonotonicReplace {
            target: column.target,
            col: column.col,
            base,
            step,
        })
        .boxed()
}

fn segments_for(
    shapes: &[(Target, usize, Vec<ColumnType>)],
    config: &ScribbleConfig,
) -> Vec<Segment> {
    shapes
        .iter()
        .filter_map(|(target, num_rows, col_types)| {
            let allowed_cols: Vec<usize> = (0..col_types.len())
                .filter(|c| config.is_col_allowed(*c))
                .collect();
            let allowed_rows: Vec<usize> = (0..*num_rows)
                .filter(|r| config.is_row_allowed(*r))
                .collect();

            if allowed_cols.is_empty() || allowed_rows.is_empty() {
                return None;
            }

            Some(Segment {
                target: *target,
                allowed_cols: Arc::from(allowed_cols),
                allowed_rows: Arc::from(allowed_rows),
            })
        })
        .collect()
}

fn row_segment_zero_strategy(segments: Vec<Segment>) -> BoxedStrategy<Mutation> {
    select(segments)
        .prop_flat_map(|seg| {
            let n_cols = seg.allowed_cols.len();
            let n_rows = seg.allowed_rows.len();
            let col_idx = proptest::collection::vec(0..n_cols, 1..=n_cols.min(8));
            let row_idx = proptest::collection::vec(0..n_rows, 1..=n_rows.min(8));

            (Just(seg), row_idx, col_idx)
        })
        .prop_map(|(seg, row_idx, idx)| {
            let mut cols: Vec<usize> = idx.into_iter().map(|i| seg.allowed_cols[i]).collect();
            let mut rows: Vec<usize> = row_idx.into_iter().map(|i| seg.allowed_rows[i]).collect();

            rows.sort_unstable();
            rows.dedup();

            cols.sort_unstable();
            cols.dedup();

            Mutation::RowSegmentZero {
                target: seg.target,
                rows,
                cols,
            }
        })
        .boxed()
}
