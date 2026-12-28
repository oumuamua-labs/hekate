// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! A [`Target`] names the table of a witness that a tamper changes.
//!
//! # Examples
//!
//! ```
//! use hekate_core::trace::{ColumnType, TraceBuilder};
//! use hekate_math::Block256 as F;
//! use hekate_program::ProgramWitness;
//! use hekate_scribble::target::Target;
//!
//! # fn main() -> hekate_core::errors::Result<()> {
//! // A main trace of one column, with a chiplet of three beside it
//! let main = TraceBuilder::new(&[ColumnType::B32], 2)?.build();
//! let chiplet = TraceBuilder::new(&[ColumnType::Bit; 3], 4)?.build();
//! let witness = ProgramWitness::<F>::new(main).with_chiplets(vec![chiplet]);
//!
//! assert_eq!(Target::Main.resolve(&witness).columns.len(), 1);
//! assert_eq!(Target::Chiplet(0).resolve(&witness).columns.len(), 3);
//! # Ok(())
//! # }
//! ```

use hekate_core::trace::ColumnTrace;
use hekate_math::TowerField;
use hekate_program::ProgramWitness;
use hekate_sdk::preflight::TableId;

/// The table that a tamper changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Target {
    /// The main trace.
    Main,

    /// The chiplet trace at this position in the witness.
    Chiplet(usize),
}

impl Target {
    /// Borrows this table's trace from `witness`, to change it.
    ///
    /// # Panics
    /// `witness` has no chiplet at this position.
    pub fn resolve_mut<'w, F: TowerField>(
        &self,
        witness: &'w mut ProgramWitness<F, ColumnTrace>,
    ) -> &'w mut ColumnTrace {
        match self {
            Self::Main => &mut witness.trace,
            Self::Chiplet(idx) => {
                let n = witness.chiplet_traces.len();
                witness.chiplet_traces.get_mut(*idx).unwrap_or_else(|| {
                    panic!("Target::Chiplet({idx}) out of bounds (witness has {n} chiplet traces)")
                })
            }
        }
    }

    /// Borrows this table's trace from `witness`.
    ///
    /// # Panics
    /// `witness` has no chiplet at this position.
    pub fn resolve<'w, F: TowerField>(
        &self,
        witness: &'w ProgramWitness<F, ColumnTrace>,
    ) -> &'w ColumnTrace {
        match self {
            Self::Main => &witness.trace,
            Self::Chiplet(idx) => {
                let n = witness.chiplet_traces.len();
                witness.chiplet_traces.get(*idx).unwrap_or_else(|| {
                    panic!("Target::Chiplet({idx}) out of bounds (witness has {n} chiplet traces)")
                })
            }
        }
    }
}

impl From<Target> for TableId {
    fn from(target: Target) -> Self {
        match target {
            Target::Main => Self::Main,
            Target::Chiplet(idx) => Self::Chiplet(idx),
        }
    }
}
