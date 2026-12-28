// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! [`assert_all_caught`] tries random tampers on a witness, and fails
//! the test if preflight misses one. [`check_single_mutation`] tries
//! one tamper that you choose and returns its [`Verdict`].
//!
//! Random runs and sweeps recheck only the rows that a tamper changed.
//! The environment variable `HEKATE_SCRIBBLE_ORACLE=both` adds a whole
//! preflight to every check, which is slower and panics if the two disagree.
//!
//! # Examples
//!
//! ```
//! # use hekate_core::errors;
//! # use hekate_core::trace::{ColumnType, TraceBuilder};
//! # use hekate_math::{Block32, Block256 as F};
//! # use hekate_program::circuit::Circuit;
//! # use hekate_program::{ProgramInstance, ProgramWitness};
//! use hekate_scribble::check::{Verdict, assert_all_caught, check_single_mutation};
//! use hekate_scribble::{Mutation, MutationKind, ScribbleConfig, Target};
//!
//! # fn main() -> errors::Result<()> {
//! # let layout = [ColumnType::B32; 3];
//! # let mut cx = Circuit::<F>::new("XorSum", 4)?;
//! # cx.schema(&layout);
//! # let cs = cx.cs();
//! # cs.constrain(cs.col(0) + cs.col(1) + cs.col(2));
//! # let program = cx.compile()?;
//! # let instance = ProgramInstance::new(4, vec![]);
//! # let mut trace = TraceBuilder::new(&layout, 2)?;
//! # for (row, sum) in [5, 4, 7, 6].into_iter().enumerate() {
//! #     trace.set_b32(0, row, Block32(row as u32))?;
//! #     trace.set_b32(1, row, Block32(5))?;
//! #     trace.set_b32(2, row, Block32(sum))?;
//! # }
//! # let witness = ProgramWitness::new(trace.build());
//! // Each row of this program holds two words and, in column 2, their sum
//! let flip = Mutation::BitFlip {
//!     target: Target::Main,
//!     col: 2,
//!     row: 1,
//!     mask: 1,
//! };
//!
//! let verdict = check_single_mutation(&program, &instance, &witness, &flip);
//! assert!(matches!(verdict, Verdict::Caught(_)));
//!
//! // The rows may trade places, and the run keeps to single-cell kinds
//! let config = ScribbleConfig::default()
//!     .mutations([MutationKind::BitFlip, MutationKind::OutOfBounds]);
//!
//! assert_all_caught(&program, &instance, &witness, config);
//! # Ok(())
//! # }
//! ```

use crate::apply::apply_mutation;
use crate::config::ScribbleConfig;
use crate::mutation::{Mutation, MutationKind};
use crate::strategy::mutation_strategy;
use crate::target::Target;
use hekate_core::trace::{ColumnTrace, Trace, TraceColumn, TraceCompatibleField};
use hekate_math::{Bit, Block8, Block16, Block32, Block64, Block128, Flat, TowerField};
use hekate_program::{Program, ProgramInstance, ProgramWitness};
use hekate_sdk::preflight::baseline::{Baseline, Judge};
use hekate_sdk::preflight::{Check, PreflightReport, preflight};
use proptest::test_runner::{Config as PtConfig, TestCaseError, TestRunner};
use std::cell::RefCell;
use std::env;

const ORACLE_ENV: &str = "HEKATE_SCRIBBLE_ORACLE";
const PREFLIGHT_FAILED: &str =
    "preflight failed during scribble check (mutation produced invalid trace shape)";

/// How a run judges its tampers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Oracle {
    /// From the rows that the tamper changed.
    Local,

    /// With a whole preflight as well, and the two must agree.
    Both,
}

impl Oracle {
    fn from_env() -> Self {
        match env::var(ORACLE_ENV) {
            Ok(value) => Self::parse(Some(&value)),
            Err(env::VarError::NotPresent) => Self::parse(None),
            Err(env::VarError::NotUnicode(_)) => panic!("scribble: {ORACLE_ENV} is not unicode"),
        }
    }

    fn parse(value: Option<&str>) -> Self {
        match value {
            None | Some("local") => Self::Local,
            Some("both") => Self::Both,
            Some(other) => {
                panic!("scribble: {ORACLE_ENV} must be `local` or `both`, got `{other}`")
            }
        }
    }
}

/// The value of one cell, in the type of its column.
#[derive(Clone, Copy)]
enum CellValue {
    Bit(Bit),
    B8(Flat<Block8>),
    B16(Flat<Block16>),
    B32(Flat<Block32>),
    B64(Flat<Block64>),
    B128(Flat<Block128>),
}

/// One cell and the value it held before the tamper.
struct CellPatch {
    target: Target,
    col: usize,
    row: usize,
    value: CellValue,
}

/// A tampered witness whose cells are put back on drop, which
/// keeps a panic in preflight from leaking into the next case.
struct RestoreGuard<'a, F: TraceCompatibleField> {
    witness: &'a mut ProgramWitness<F, ColumnTrace>,
    patches: Vec<CellPatch>,
}

impl<'a, F: TraceCompatibleField> Drop for RestoreGuard<'a, F> {
    fn drop(&mut self) {
        restore_all(self.witness, &self.patches);
    }
}

/// One tamper's outcome on a witness that passes preflight.
pub enum Verdict<F> {
    /// Preflight fails, and its report says where.
    Caught(PreflightReport<F>),

    /// Preflight passes. Either a constraint is missing or the change is allowed.
    Escaped,

    /// Every cell kept its value, which leaves nothing to judge.
    Unchanged,
}

/// A [`Verdict`] with the failed check in place of the full report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Outcome {
    /// The first check that fails.
    Caught(Check),

    /// No check fails.
    Escaped,

    /// Every cell kept its value.
    Unchanged,
}

/// A scratch copy of the witness, with the judge of the tampers made to it.
pub(crate) struct CaseRunner<'a, P, F: TraceCompatibleField> {
    air: &'a P,
    instance: &'a ProgramInstance<F>,
    oracle: Oracle,
    judge: Judge<'a, F>,
    witness: ProgramWitness<F, ColumnTrace>,
}

impl<'a, P, F> CaseRunner<'a, P, F>
where
    P: Program<F>,
    F: TraceCompatibleField,
{
    /// Copies `witness`, the one `baseline` was prepared from.
    pub(crate) fn new(
        air: &'a P,
        instance: &'a ProgramInstance<F>,
        witness: &ProgramWitness<F, ColumnTrace>,
        baseline: &'a Baseline<'a, F>,
    ) -> Self {
        Self {
            air,
            instance,
            oracle: Oracle::from_env(),
            judge: baseline.judge(),
            witness: clone_witness(witness),
        }
    }

    /// Applies `mutation`, judges the result and puts the witness back.
    pub(crate) fn run(&mut self, mutation: &Mutation) -> Outcome {
        let Self {
            air,
            instance,
            oracle,
            judge,
            witness,
        } = self;

        let caught = check_in_place(witness, mutation, |tampered, patches| {
            let full = || preflight(*air, instance, tampered).expect(PREFLIGHT_FAILED);

            // The judge takes one table and a `Compound` may write several
            let target = patches[0].target;
            if patches.iter().any(|patch| patch.target != target) {
                return full().first_failure();
            }

            let rows = patches.iter().map(|patch| patch.row);
            let local = judge
                .first_failure(tampered, target.into(), rows)
                .expect(PREFLIGHT_FAILED);

            if *oracle == Oracle::Both {
                let report = full();
                assert_eq!(
                    local,
                    report.first_failure(),
                    "scribble: local and full oracles disagree on {mutation:?}\nfull:\n{report}"
                );
            }

            local
        });

        match caught {
            None => Outcome::Unchanged,
            Some(None) => Outcome::Escaped,
            Some(Some(check)) => Outcome::Caught(check),
        }
    }
}

/// Applies `mutation` to a copy of `witness` and runs preflight on it.
/// If `witness` itself fails preflight, every tamper looks caught.
pub fn check_single_mutation<P, F>(
    air: &P,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F, ColumnTrace>,
    mutation: &Mutation,
) -> Verdict<F>
where
    P: Program<F>,
    F: TraceCompatibleField,
{
    let mut scratch = clone_witness(witness);

    let report = check_in_place(&mut scratch, mutation, |tampered, _| {
        preflight(air, instance, tampered).expect(PREFLIGHT_FAILED)
    });

    match report {
        None => Verdict::Unchanged,
        Some(report) if report.is_clean() => Verdict::Escaped,
        Some(report) => Verdict::Caught(report),
    }
}

/// Tries random tampers on `witness`, which must pass preflight itself, and
/// fails the test with the smallest one that preflight misses. `config` sets
/// how many to try and which tables, columns, rows and kinds to draw from.
pub fn assert_all_caught<P, F>(
    air: &P,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F, ColumnTrace>,
    config: ScribbleConfig,
) where
    P: Program<F>,
    F: TraceCompatibleField,
{
    let baseline = clean_baseline(air, instance, witness);
    assert_cases_caught(air, instance, witness, &baseline, config);
}

/// Runs [`assert_all_caught`] on the main trace and then on each chiplet.
/// Every table gets the full number of cases, whatever targets `config` has.
pub fn assert_all_caught_all_targets<P, F>(
    air: &P,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F, ColumnTrace>,
    config: ScribbleConfig,
) where
    P: Program<F>,
    F: TraceCompatibleField,
{
    let baseline = clean_baseline(air, instance, witness);
    let n = witness.chiplet_traces.len();

    for target in std::iter::once(Target::Main).chain((0..n).map(Target::Chiplet)) {
        let config = config.clone().target(target);
        assert_cases_caught(air, instance, witness, &baseline, config);
    }
}

/// Prepares `witness` for judging tampers, and panics if it fails preflight.
pub(crate) fn clean_baseline<'a, P, F>(
    air: &P,
    instance: &'a ProgramInstance<F>,
    witness: &'a ProgramWitness<F, ColumnTrace>,
) -> Baseline<'a, F>
where
    P: Program<F>,
    F: TraceCompatibleField,
{
    match Baseline::new(air, instance, witness).expect("preflight failed on the clean witness") {
        Ok(baseline) => baseline,
        Err(report) => panic!(
            "scribble: clean witness fails preflight, every tamper would count as caught\n{report}"
        ),
    }
}

/// Draws the tampers of one run and panics with the smallest that escapes.
fn assert_cases_caught<P, F>(
    air: &P,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F, ColumnTrace>,
    baseline: &Baseline<'_, F>,
    config: ScribbleConfig,
) where
    P: Program<F>,
    F: TraceCompatibleField,
{
    let strategy = mutation_strategy(witness, &config);

    let mut runner = TestRunner::new(PtConfig {
        cases: config.case_count(),
        ..PtConfig::default()
    });

    let cases = RefCell::new(CaseRunner::new(air, instance, witness, baseline));
    let result = runner.run(&strategy, |mutation: Mutation| {
        let flips_selector = mutation.kind() == Some(MutationKind::FlipSelector);
        match cases.borrow_mut().run(&mutation) {
            Outcome::Caught(Check::FixedColumn) if flips_selector => {
                Err(TestCaseError::reject("the pin alone catches the flip"))
            }
            Outcome::Caught(_) => Ok(()),
            Outcome::Escaped => Err(TestCaseError::fail("mutation escaped preflight")),
            Outcome::Unchanged => Err(TestCaseError::reject("mutation changes no cell")),
        }
    });

    if let Err(err) = result {
        panic!("scribble: {err}");
    }
}

/// Applies `mutation`, hands the changed witness to `judge` and
/// puts it back. Gives `None` without judging if no cell changed.
fn check_in_place<F, R>(
    witness: &mut ProgramWitness<F, ColumnTrace>,
    mutation: &Mutation,
    judge: impl FnOnce(&ProgramWitness<F, ColumnTrace>, &[CellPatch]) -> R,
) -> Option<R>
where
    F: TraceCompatibleField,
{
    let patches = snapshot_for_mutation(witness, mutation);
    let guard = RestoreGuard { witness, patches };

    apply_mutation(guard.witness, mutation);

    if is_noop(guard.witness, &guard.patches) {
        return None;
    }

    Some(judge(guard.witness, &guard.patches))
}

/// Copies a `ProgramWitness`, which has no `Clone`, field by field.
/// A field added to it is lost here until this function copies it.
fn clone_witness<F, T>(witness: &ProgramWitness<F, T>) -> ProgramWitness<F, T>
where
    F: TowerField,
    T: Trace + Clone,
{
    ProgramWitness::new(witness.trace.clone()).with_chiplets(witness.chiplet_traces.clone())
}

/// Records every cell that `mutation` writes, with the value it holds now.
fn snapshot_for_mutation<F: TraceCompatibleField>(
    witness: &ProgramWitness<F, ColumnTrace>,
    mutation: &Mutation,
) -> Vec<CellPatch> {
    let mut patches = Vec::new();
    collect_patches(witness, mutation, &mut patches);

    patches
}

fn collect_patches<F: TraceCompatibleField>(
    witness: &ProgramWitness<F, ColumnTrace>,
    mutation: &Mutation,
    patches: &mut Vec<CellPatch>,
) {
    match mutation {
        Mutation::BitFlip {
            target, col, row, ..
        }
        | Mutation::OutOfBounds {
            target, col, row, ..
        }
        | Mutation::FlipSelector { target, col, row } => {
            patches.push(snapshot_cell(witness, *target, *col, *row));
        }
        Mutation::SwapRows {
            target,
            row_a,
            row_b,
        } => {
            let trace = target.resolve(witness);
            for col in 0..trace.columns.len() {
                patches.push(snapshot_cell(witness, *target, col, *row_a));
                patches.push(snapshot_cell(witness, *target, col, *row_b));
            }
        }
        Mutation::SwapColumns {
            target,
            cols,
            row_a,
            row_b,
        } => {
            for &col in cols {
                patches.push(snapshot_cell(witness, *target, col, *row_a));
                patches.push(snapshot_cell(witness, *target, col, *row_b));
            }
        }
        Mutation::DuplicateRow {
            target, dst_row, ..
        } => {
            let trace = target.resolve(witness);
            for col in 0..trace.columns.len() {
                patches.push(snapshot_cell(witness, *target, col, *dst_row));
            }
        }
        Mutation::CopyColumns {
            target,
            cols,
            dst_row,
            ..
        } => {
            for &col in cols {
                patches.push(snapshot_cell(witness, *target, col, *dst_row));
            }
        }
        Mutation::ColumnUniformWrite { target, col, .. } => {
            let trace = target.resolve(witness);
            let n = trace.columns[*col].len();

            for row in 0..n {
                patches.push(snapshot_cell(witness, *target, *col, row));
            }
        }
        Mutation::RowSegmentZero { target, rows, cols } => {
            for &col in cols {
                for &row in rows {
                    patches.push(snapshot_cell(witness, *target, col, row));
                }
            }
        }
        Mutation::MonotonicReplace { target, col, .. } => {
            let trace = target.resolve(witness);
            let n = trace.columns[*col].len();

            for row in 0..n {
                patches.push(snapshot_cell(witness, *target, *col, row));
            }
        }
        Mutation::Compound(ms) => {
            for sub in ms {
                collect_patches(witness, sub, patches);
            }
        }
    }
}

fn snapshot_cell<F: TraceCompatibleField>(
    witness: &ProgramWitness<F, ColumnTrace>,
    target: Target,
    col: usize,
    row: usize,
) -> CellPatch {
    let trace = target.resolve(witness);
    let value = read_cell(&trace.columns[col], row);

    CellPatch {
        target,
        col,
        row,
        value,
    }
}

fn read_cell(column: &TraceColumn, row: usize) -> CellValue {
    match column {
        TraceColumn::Bit(v) => CellValue::Bit(v[row]),
        TraceColumn::B8(v) => CellValue::B8(v[row]),
        TraceColumn::B16(v) => CellValue::B16(v[row]),
        TraceColumn::B32(v) => CellValue::B32(v[row]),
        TraceColumn::B64(v) => CellValue::B64(v[row]),
        TraceColumn::B128(v) => CellValue::B128(v[row]),
    }
}

fn restore_all<F: TraceCompatibleField>(
    witness: &mut ProgramWitness<F, ColumnTrace>,
    patches: &[CellPatch],
) {
    for patch in patches.iter().rev() {
        let trace = patch.target.resolve_mut(witness);
        write_cell(&mut trace.columns[patch.col], patch.row, patch.value);
    }
}

fn write_cell(column: &mut TraceColumn, row: usize, value: CellValue) {
    match (column, value) {
        (TraceColumn::Bit(v), CellValue::Bit(x)) => v[row] = x,
        (TraceColumn::B8(v), CellValue::B8(x)) => v[row] = x,
        (TraceColumn::B16(v), CellValue::B16(x)) => v[row] = x,
        (TraceColumn::B32(v), CellValue::B32(x)) => v[row] = x,
        (TraceColumn::B64(v), CellValue::B64(x)) => v[row] = x,
        (TraceColumn::B128(v), CellValue::B128(x)) => v[row] = x,
        _ => unreachable!("cell type mismatch in snapshot/restore"),
    }
}

/// Tests whether every recorded cell still holds its value.
fn is_noop<F: TraceCompatibleField>(
    witness: &ProgramWitness<F, ColumnTrace>,
    patches: &[CellPatch],
) -> bool {
    patches.iter().all(|p| {
        let trace = p.target.resolve(witness);
        cell_equal(&trace.columns[p.col], p.row, p.value)
    })
}

fn cell_equal(column: &TraceColumn, row: usize, value: CellValue) -> bool {
    match (column, value) {
        (TraceColumn::Bit(v), CellValue::Bit(x)) => v[row].get() == x.get(),
        (TraceColumn::B8(v), CellValue::B8(x)) => v[row].into_raw().0 == x.into_raw().0,
        (TraceColumn::B16(v), CellValue::B16(x)) => v[row].into_raw().0 == x.into_raw().0,
        (TraceColumn::B32(v), CellValue::B32(x)) => v[row].into_raw().0 == x.into_raw().0,
        (TraceColumn::B64(v), CellValue::B64(x)) => v[row].into_raw().0 == x.into_raw().0,
        (TraceColumn::B128(v), CellValue::B128(x)) => v[row].into_raw().0 == x.into_raw().0,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use hekate_core::trace::ColumnType;
    use hekate_program::chiplet::ChipletDef;
    use hekate_program::circuit::{Circuit, CircuitProgram};

    const NUM_VARS: usize = 3;
    const N: usize = 1 << NUM_VARS;

    type F = Block128;

    /// Builds a free column in main beside a chiplet column held at zero.
    fn free_main_and_zero_chiplet() -> (CircuitProgram<F>, ProgramInstance<F>, ProgramWitness<F>) {
        let mut zero = Circuit::<F>::new("ZeroColumn", N).unwrap();
        zero.column(ColumnType::B32);

        let cs = zero.cs();
        cs.constrain(cs.col(0));

        let mut free = Circuit::<F>::new("FreeColumn", N).unwrap();

        free.column(ColumnType::B32);
        free.attach(ChipletDef::from_air(&zero.compile().unwrap()).unwrap());

        let mut trace = ColumnTrace::new(NUM_VARS).unwrap();

        trace
            .add_column(TraceColumn::B32(vec![Flat::from_raw(Block32(0)); N]))
            .unwrap();

        (
            free.compile().unwrap(),
            ProgramInstance::new(N, vec![]),
            ProgramWitness::new(trace.clone()).with_chiplets(vec![trace]),
        )
    }

    fn flip(target: Target, row: usize) -> Mutation {
        Mutation::BitFlip {
            target,
            col: 0,
            row,
            mask: 1,
        }
    }

    #[test]
    fn oracle_reads_local_and_both() {
        assert_eq!(Oracle::parse(None), Oracle::Local);
        assert_eq!(Oracle::parse(Some("local")), Oracle::Local);
        assert_eq!(Oracle::parse(Some("both")), Oracle::Both);
    }

    #[test]
    #[should_panic(expected = "must be `local` or `both`, got `bth`")]
    fn oracle_rejects_unknown_value() {
        Oracle::parse(Some("bth"));
    }

    #[test]
    #[should_panic(expected = "local and full oracles disagree")]
    fn both_oracle_panics_when_verdicts_differ() {
        let (air, instance, witness) = free_main_and_zero_chiplet();
        let baseline = clean_baseline(&air, &instance, &witness);

        let mut cases = CaseRunner::new(&air, &instance, &witness, &baseline);
        cases.oracle = Oracle::Both;

        // The judge never hears of this flip, and a whole preflight catches it
        apply_mutation(&mut cases.witness, &flip(Target::Chiplet(0), 5));

        cases.run(&flip(Target::Main, 1));
    }

    #[test]
    fn compound_over_two_tables_caught() {
        let (air, instance, witness) = free_main_and_zero_chiplet();
        let baseline = clean_baseline(&air, &instance, &witness);

        let mut cases = CaseRunner::new(&air, &instance, &witness, &baseline);

        let main = flip(Target::Main, 1);
        let both = Mutation::Compound(vec![main.clone(), flip(Target::Chiplet(0), 5)]);

        assert_eq!(cases.run(&both), Outcome::Caught(Check::Constraint));
        assert_eq!(cases.run(&main), Outcome::Escaped);
    }
}
