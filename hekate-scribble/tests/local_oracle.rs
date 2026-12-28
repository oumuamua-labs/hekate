// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder, TraceColumn};
use hekate_math::{Bit, Block32, Block256, Flat, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram};
use hekate_program::constraint::ConstraintAst;
use hekate_program::constraint::builder::ConstraintSystem;
use hekate_program::permutation::{PermutationCheckSpec, Source};
use hekate_program::{Air, FixedShape, Program, ProgramInstance, ProgramWitness};
use hekate_scribble::{
    Mutation, MutationKind, ScribbleConfig, Target, Verdict, assert_all_caught,
    check_single_mutation, escaped_bit_flips,
};
use hekate_sdk::preflight::{BusDiagnostic, Check, PreflightReport};
use std::iter;

const NUM_VARS: usize = 3;
const N: usize = 1 << NUM_VARS;
const X: usize = 0;

type F = Block256;

/// Two endpoints on one selector and key, balanced whatever the trace holds.
#[derive(Clone)]
struct MirroredBus {
    clock_bytes: usize,
}

impl Air<F> for MirroredBus {
    fn column_layout(&self) -> &[ColumnType] {
        &[ColumnType::Bit]
    }

    fn permutation_checks(&self) -> Vec<(String, PermutationCheckSpec)> {
        let clock = Source::RowIndexLeBytes(self.clock_bytes);
        let spec = PermutationCheckSpec::new(vec![(clock, b"k_clk")], Some(0));

        vec![
            ("mirrored".to_string(), spec.clone()),
            ("mirrored".to_string(), spec),
        ]
    }

    fn constraint_ast(&self) -> ConstraintAst<F> {
        ConstraintSystem::<F>::new().build()
    }
}

impl Program<F> for MirroredBus {}

fn emitting_at(row: usize, num_vars: usize) -> ProgramWitness<F> {
    let mut trace = TraceBuilder::new(&[ColumnType::Bit], num_vars).unwrap();
    trace.set_bit(0, row, Bit::ONE).unwrap();

    ProgramWitness::new(trace.build())
}

fn zero_trace(layout: &[ColumnType]) -> ColumnTrace {
    TraceBuilder::new(layout, NUM_VARS).unwrap().build()
}

/// Lists every flip in the order a sweep promises.
fn bit_flips(witness: &ProgramWitness<F>, config: &ScribbleConfig) -> Vec<Mutation> {
    let chiplets = (0..witness.chiplet_traces.len()).map(Target::Chiplet);

    let mut flips = Vec::new();
    for target in iter::once(Target::Main).chain(chiplets) {
        for (col, column) in target.resolve(witness).columns.iter().enumerate() {
            let width = match column.column_type() {
                ColumnType::Bit => 1,
                packed => 8 * packed.byte_size(),
            };

            for row in (0..column.len()).filter(|&row| config.is_row_allowed(row)) {
                flips.extend((0..width).map(|bit| Mutation::BitFlip {
                    target,
                    col,
                    row,
                    mask: 1 << bit,
                }));
            }
        }
    }

    flips
}

/// Checks a sweep against a whole preflight per flip, and gives
/// the escapes with the report of each flip that was caught.
fn sweep<P: Program<F>>(
    air: &P,
    witness: &ProgramWitness<F>,
    config: ScribbleConfig,
) -> (Vec<Mutation>, Vec<PreflightReport<F>>) {
    let instance = ProgramInstance::new(1 << witness.trace.num_vars, vec![]);

    let mut escaped = Vec::new();
    let mut reports = Vec::new();

    for flip in bit_flips(witness, &config) {
        match check_single_mutation(air, &instance, witness, &flip) {
            Verdict::Caught(report) => reports.push(report),
            Verdict::Escaped => escaped.push(flip),
            Verdict::Unchanged => panic!("{flip:?} changes no cell"),
        }
    }

    assert_eq!(escaped_bit_flips(air, &instance, witness, config), escaped);

    (escaped, reports)
}

fn only_bus(report: &PreflightReport<F>) -> &BusDiagnostic<F> {
    assert_eq!(report.first_failure(), Some(Check::Bus));

    &report.bus_diagnostics[0]
}

/// Builds a program whose constraints fire on odd rows
/// alone, and hold X at zero there and on the next row.
fn odd_gated_fixture() -> (
    CircuitProgram<F>,
    ProgramInstance<F>,
    ProgramWitness<F, ColumnTrace>,
) {
    let mut cx = Circuit::<F>::new("OddGated", N).unwrap();

    cx.column(ColumnType::B32);

    let odd = cx.column(ColumnType::Bit);

    cx.fix(
        odd,
        FixedShape::Cadence {
            stride: 2,
            count: N / 2,
            origin: 0,
            values: vec![F::ZERO, F::ONE],
        },
    );

    let cs = cx.cs();
    let q = cs.col(odd.index());

    cs.constrain(q * cs.next(X));
    cs.constrain(q * cs.col(X));

    let gate: Vec<Bit> = (0..N)
        .map(|r| if r % 2 == 1 { Bit::ONE } else { Bit::ZERO })
        .collect();

    let mut trace = ColumnTrace::new(NUM_VARS).unwrap();
    trace
        .add_column(TraceColumn::B32(vec![Flat::from_raw(Block32(0)); N]))
        .unwrap();
    trace.add_column(TraceColumn::Bit(gate)).unwrap();

    (
        cx.compile().unwrap(),
        ProgramInstance::new(N, vec![]),
        ProgramWitness::new(trace),
    )
}

fn even_row_flips(rows: impl IntoIterator<Item = usize>) -> ScribbleConfig {
    ScribbleConfig::default()
        .mutations([MutationKind::BitFlip])
        .include_cols([X])
        .include_rows(rows)
}

#[test]
fn local_oracle_rechecks_previous_row() {
    let (air, instance, witness) = odd_gated_fixture();

    assert_all_caught(&air, &instance, &witness, even_row_flips([2, 4, 6]));
}

#[test]
fn local_oracle_rechecks_last_row_for_row_zero() {
    let (air, instance, witness) = odd_gated_fixture();

    assert_all_caught(&air, &instance, &witness, even_row_flips([0]));
}

#[test]
fn sweep_reads_constraints_and_pins() {
    let (air, _, witness) = odd_gated_fixture();
    let (escaped, reports) = sweep(&air, &witness, ScribbleConfig::default());

    let caught_by = |check| {
        reports
            .iter()
            .filter(|report| report.first_failure() == Some(check))
            .count()
    };

    assert!(escaped.is_empty());
    assert_eq!(caught_by(Check::Constraint), 32 * N);
    assert_eq!(caught_by(Check::FixedColumn), N);
}

#[test]
fn sweep_reads_boundary() {
    let mut cx = Circuit::<F>::new("OneBoundary", N).unwrap();

    let x = cx.column(ColumnType::B32);
    cx.boundary(x, 3, F::ZERO);

    let air = cx.compile().unwrap();
    let witness = ProgramWitness::new(zero_trace(&[ColumnType::B32]));
    let (escaped, reports) = sweep(&air, &witness, ScribbleConfig::default());

    assert_eq!(escaped.len(), 32 * (N - 1));
    assert_eq!(reports.len(), 32);
    assert!(
        reports
            .iter()
            .all(|report| report.first_failure() == Some(Check::Boundary))
    );
}

#[test]
fn sweep_reads_lookup_rows() {
    let mut cx = Circuit::<F>::new("TwoColumnLookup", N).unwrap();

    for _ in 0..2 {
        let key = Source::Column(cx.column(ColumnType::B32).index());
        let spec = PermutationCheckSpec::new_lookup(vec![(key, b"k0")], None);

        cx.bus("lookup", spec);
    }

    let air = cx.compile().unwrap();
    let witness = ProgramWitness::new(zero_trace(&[ColumnType::B32; 2]));
    let (escaped, reports) = sweep(&air, &witness, ScribbleConfig::default());

    assert!(escaped.is_empty());
    assert!(
        reports
            .iter()
            .all(|report| only_bus(report).mismatching_rows.len() == 1)
    );
}

#[test]
fn sweep_reads_bus_of_packed_word() {
    let mut cx = Circuit::<F>::new("PackedKey", N).unwrap();

    let packed = cx.expand_bits(1, ColumnType::B32);
    let word = cx.reuse_pass_through(&packed).at(0);
    let copy = cx.column(ColumnType::B32);

    cx.column(ColumnType::Bit);

    for key in [word, copy] {
        let key = Source::Column(key.index());
        let spec = PermutationCheckSpec::new_lookup(vec![(key, b"k0")], None);

        cx.bus("lookup", spec);
    }

    let air = cx.compile().unwrap();
    let layout = [ColumnType::B32, ColumnType::B32, ColumnType::Bit];
    let witness = ProgramWitness::new(zero_trace(&layout));
    let (escaped, reports) = sweep(&air, &witness, ScribbleConfig::default());

    let free: Vec<Mutation> = (0..N)
        .map(|row| Mutation::BitFlip {
            target: Target::Main,
            col: 2,
            row,
            mask: 1,
        })
        .collect();

    assert_eq!(escaped, free);
    assert_eq!(reports.len(), 2 * 32 * N);
    assert!(
        reports
            .iter()
            .all(|report| only_bus(report).mismatching_rows.len() == 1)
    );
}

#[test]
fn sweep_reads_permutation_across_tables() {
    let keyed = |name| {
        let mut cx = Circuit::<F>::new(name, N).unwrap();

        let key = Source::Column(cx.column(ColumnType::B32).index());
        let clock = Source::RowIndexLeBytes(4);
        let spec = PermutationCheckSpec::new(vec![(key, b"k0"), (clock, b"k_clk")], None);

        cx.bus("keys", spec);

        cx
    };

    let responder = keyed("Responder").compile().unwrap();

    let mut host = keyed("Host");
    host.attach(ChipletDef::from_air(&responder).unwrap());

    let air = host.compile().unwrap();
    let trace = zero_trace(&[ColumnType::B32]);
    let witness = ProgramWitness::new(trace.clone()).with_chiplets(vec![trace]);
    let (escaped, reports) = sweep(&air, &witness, ScribbleConfig::default());

    assert!(escaped.is_empty());
    assert_eq!(reports.len(), 2 * 32 * N);
    assert!(reports.iter().all(|report| only_bus(report).bus_imbalance));
}

#[test]
fn sweep_reads_inert_bus() {
    let air = MirroredBus { clock_bytes: 4 };
    let (escaped, reports) = sweep(&air, &emitting_at(2, NUM_VARS), ScribbleConfig::default());

    assert_eq!(escaped.len(), N - 1);
    assert_eq!(reports.len(), 1);

    let bus = only_bus(&reports[0]);
    assert!(bus.inert && !bus.bus_imbalance);
}

#[test]
fn sweep_reads_clock_collision() {
    // A one-byte clock gives rows 0 and 256
    // the same value, and row 5 its own.
    let air = MirroredBus { clock_bytes: 1 };
    let config = ScribbleConfig::default().include_rows([5, 256]);
    let (escaped, reports) = sweep(&air, &emitting_at(0, 9), config);

    assert_eq!(escaped.len(), 1);
    assert_eq!(reports.len(), 1);

    let bus = only_bus(&reports[0]);
    assert!(!bus.clock_collisions.is_empty() && !bus.bus_imbalance);
}

#[test]
fn sweep_finds_free_virtual_bit() {
    const FREE: usize = 13;

    let mut cx = Circuit::<F>::new("OneFreeBit", N).unwrap();

    let word = cx.expand_bits(1, ColumnType::B32);

    let cs = cx.cs();
    for bit in (0..32).filter(|&bit| bit != FREE) {
        cs.constrain(cs.col(word.bits(0).at(bit).index()));
    }

    let air = cx.compile().unwrap();
    let witness = ProgramWitness::new(zero_trace(&[ColumnType::B32]));
    let (escaped, _) = sweep(&air, &witness, ScribbleConfig::default());

    let free: Vec<Mutation> = (0..N)
        .map(|row| Mutation::BitFlip {
            target: Target::Main,
            col: 0,
            row,
            mask: 1 << FREE,
        })
        .collect();

    assert_eq!(escaped, free);
}

#[test]
#[should_panic(expected = "no cell to flip")]
fn sweep_without_cells_panics() {
    let config = ScribbleConfig::default().exclude_cols([0]);

    escaped_bit_flips(
        &MirroredBus { clock_bytes: 4 },
        &ProgramInstance::new(N, vec![]),
        &emitting_at(2, NUM_VARS),
        config,
    );
}
