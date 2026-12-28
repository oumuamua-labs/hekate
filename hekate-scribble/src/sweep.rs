// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! [`escaped_bit_flips`] flips every bit of a clean trace, one at a time,
//! and lists the flips that preflight misses. Each one is a bit that
//! the checks leave free in this trace, for a cheating prover to set at will.
//!
//! A single free bit can hide from the few hundred random tampers of
//! [`assert_all_caught`], and a sweep finds it. Tampers of several bits
//! at once are left to those random runs.
//!
//! [`assert_all_caught`]: crate::check::assert_all_caught
//!
//! # Examples
//!
//! ```
//! use hekate_core::trace::{ColumnType, TraceBuilder};
//! use hekate_math::{Block32, Block256 as F};
//! use hekate_program::circuit::Circuit;
//! use hekate_program::{ProgramInstance, ProgramWitness};
//! use hekate_scribble::{Mutation, ScribbleConfig, escaped_bit_flips};
//!
//! # fn main() -> hekate_core::errors::Result<()> {
//! // SUM is A + B on each of four rows, and no constraint reads SPARE
//! let mut layout = vec![ColumnType::B32; 3];
//! layout.push(ColumnType::Bit);
//!
//! let mut cx = Circuit::<F>::new("XorSum", 4)?;
//! cx.schema(&layout);
//!
//! let cs = cx.cs();
//! cs.constrain(cs.col(0) + cs.col(1) + cs.col(2));
//!
//! let program = cx.compile()?;
//! let instance = ProgramInstance::new(4, vec![]);
//!
//! // A is the row index and B is 5
//! let mut trace = TraceBuilder::new(&layout, 2)?;
//! for (row, sum) in [5, 4, 7, 6].into_iter().enumerate() {
//!     trace.set_b32(0, row, Block32(row as u32))?;
//!     trace.set_b32(1, row, Block32(5))?;
//!     trace.set_b32(2, row, Block32(sum))?;
//! }
//!
//! let witness = ProgramWitness::new(trace.build());
//!
//! let config = ScribbleConfig::default();
//! let escaped = escaped_bit_flips(&program, &instance, &witness, config);
//!
//! // Every bit of the three words is caught, and SPARE escapes on each row
//! assert_eq!(escaped.len(), 4);
//! assert!(matches!(escaped[0], Mutation::BitFlip { col: 3, row: 0, .. }));
//! # Ok(())
//! # }
//! ```

use crate::check::{CaseRunner, Outcome, clean_baseline};
use crate::config::ScribbleConfig;
use crate::mutation::Mutation;
use crate::strategy::{ColumnRows, flippable_columns};
use hekate_core::trace::{ColumnTrace, TraceCompatibleField};
use hekate_program::{Program, ProgramInstance, ProgramWitness};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// The flips a thread takes at a time. With fewer, the threads
/// of a sweep over single-bit columns wait for each other.
const FLIPS_PER_JOB: usize = 64;

/// Flips each bit of `witness` that `config` allows, one at a time, and
/// lists the flips that preflight misses, by table, column, row and bit.
/// The kinds and the number of cases set on `config` play no part.
///
/// # Panics
/// `witness` itself fails preflight, or `config` allows no cell.
pub fn escaped_bit_flips<P, F>(
    air: &P,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F, ColumnTrace>,
    config: ScribbleConfig,
) -> Vec<Mutation>
where
    P: Program<F>,
    F: TraceCompatibleField,
{
    let columns = flippable_columns(witness, &config);
    if columns.is_empty() {
        panic!("scribble: no cell to flip under {config:?}");
    }

    let jobs = columns.iter().flat_map(|column| {
        let rows_per_job = FLIPS_PER_JOB.div_ceil(column.width());

        column
            .rows()
            .chunks(rows_per_job)
            .map(move |rows| (column, rows))
    });

    let baseline = clean_baseline(air, instance, witness);

    let open = || CaseRunner::new(air, instance, witness, &baseline);

    #[cfg(feature = "parallel")]
    let escaped = {
        let mut found: Vec<(usize, Vec<Mutation>)> = jobs
            .enumerate()
            .par_bridge()
            .map_init(open, |runner, (at, job)| (at, escapes_of(runner, job)))
            .filter(|(_, escapes)| !escapes.is_empty())
            .collect();

        found.sort_unstable_by_key(|&(at, _)| at);

        found.into_iter().flat_map(|(_, escapes)| escapes).collect()
    };

    #[cfg(not(feature = "parallel"))]
    let escaped = {
        let mut runner = open();

        jobs.flat_map(|job| escapes_of(&mut runner, job)).collect()
    };

    escaped
}

/// Tries the flips of one job and keeps the ones that escape.
fn escapes_of<P, F>(
    runner: &mut CaseRunner<'_, P, F>,
    (column, rows): (&ColumnRows, &[usize]),
) -> Vec<Mutation>
where
    P: Program<F>,
    F: TraceCompatibleField,
{
    rows.iter()
        .flat_map(|&row| column.bit_flips(row))
        .filter(|flip| runner.run(flip) == Outcome::Escaped)
        .collect()
}
