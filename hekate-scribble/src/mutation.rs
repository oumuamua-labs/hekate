// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! A [`Mutation`] is one change to a witness, called a tamper throughout this
//! crate. A [`MutationKind`] names a sort of change that random runs draw.
//!
//! # Examples
//!
//! ```
//! use hekate_scribble::Target;
//! use hekate_scribble::mutation::{Mutation, MutationKind};
//!
//! // The lowest bit of column 2 on row 5, in the table given
//! let flip = |target| Mutation::BitFlip {
//!     target,
//!     col: 2,
//!     row: 5,
//!     mask: 1,
//! };
//!
//! let main = flip(Target::Main);
//! assert_eq!(main.kind(), Some(MutationKind::BitFlip));
//!
//! // Both cells changed as one tamper, which random runs never draw
//! let both = Mutation::Compound(vec![main, flip(Target::Chiplet(0))]);
//! assert_eq!(both.kind(), None);
//! ```

use crate::target::Target;

/// One change to a witness. `target` names the table, and `col` and `row`
/// are positions in its trace. `mask` and `value` are tower integers,
/// like the 7 in `Block32(7)`, and a narrow column keeps their low bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mutation {
    /// A flip of the bits set in `mask`, in one cell.
    BitFlip {
        target: Target,
        col: usize,
        row: usize,
        mask: u128,
    },

    /// One cell set to `value`, such as a word past the range it may hold.
    OutOfBounds {
        target: Target,
        col: usize,
        row: usize,
        value: u128,
    },

    /// A flip of one `Bit` cell. Any other type of column panics.
    FlipSelector {
        target: Target,
        col: usize,
        row: usize,
    },

    /// A swap of two rows, in every column.
    SwapRows {
        target: Target,
        row_a: usize,
        row_b: usize,
    },

    /// A swap of two rows in `cols` alone, which leaves selectors in place.
    SwapColumns {
        target: Target,
        cols: Vec<usize>,
        row_a: usize,
        row_b: usize,
    },

    /// A copy of `src_row` over `dst_row`, in every column.
    DuplicateRow {
        target: Target,
        src_row: usize,
        dst_row: usize,
    },

    /// A copy of `src_row` over `dst_row`, in `cols` alone.
    CopyColumns {
        target: Target,
        cols: Vec<usize>,
        src_row: usize,
        dst_row: usize,
    },

    /// One `value` on every row of `col`, such as a selector that never fires.
    ColumnUniformWrite {
        target: Target,
        col: usize,
        value: u128,
    },

    /// Zeros in the cells of `cols` on `rows`, as if those rows were padding.
    RowSegmentZero {
        target: Target,
        rows: Vec<usize>,
        cols: Vec<usize>,
    },

    /// A count in `col`, `base + i * step` on row `i`, such as a made-up clock.
    MonotonicReplace {
        target: Target,
        col: usize,
        base: u128,
        step: u128,
    },

    /// Several changes judged as one, such as a chiplet
    /// row and the main row that it answers.
    Compound(Vec<Mutation>),
}

/// The kinds of [`Mutation`] that random runs draw. `SwapColumns`,
/// `CopyColumns` and `Compound` have too many forms for chance to
/// find the telling ones, and a test builds them by hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MutationKind {
    /// Random bits flipped in one cell.
    BitFlip,

    /// A random value written to one cell.
    OutOfBounds,

    /// One `Bit` cell flipped. A flip that only
    /// the fixed-column check catches is drawn again.
    FlipSelector,

    /// Two rows swapped in every column.
    SwapRows,

    /// One row copied over another.
    DuplicateRow,

    /// One random value on every row of a column.
    ColumnUniformWrite,

    /// Up to eight rows set to zero in up to eight columns.
    RowSegmentZero,

    /// A count with a random start and step, on every row of a column.
    MonotonicReplace,
}

impl Mutation {
    /// Names the kind, or `None` for a mutation that random runs never draw.
    pub fn kind(&self) -> Option<MutationKind> {
        match self {
            Mutation::BitFlip { .. } => Some(MutationKind::BitFlip),
            Mutation::OutOfBounds { .. } => Some(MutationKind::OutOfBounds),
            Mutation::FlipSelector { .. } => Some(MutationKind::FlipSelector),
            Mutation::SwapRows { .. } => Some(MutationKind::SwapRows),
            Mutation::DuplicateRow { .. } => Some(MutationKind::DuplicateRow),
            Mutation::ColumnUniformWrite { .. } => Some(MutationKind::ColumnUniformWrite),
            Mutation::RowSegmentZero { .. } => Some(MutationKind::RowSegmentZero),
            Mutation::MonotonicReplace { .. } => Some(MutationKind::MonotonicReplace),
            Mutation::SwapColumns { .. } | Mutation::CopyColumns { .. } | Mutation::Compound(_) => {
                None
            }
        }
    }
}
