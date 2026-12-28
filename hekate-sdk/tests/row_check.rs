// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use hekate_core::errors;
use hekate_core::trace::{self, ColumnTrace, ColumnType, TraceColumn};
use hekate_math::{Bit, Block8, Block32, Block128, Flat, HardwareField, TowerField};
use hekate_program::circuit::{Circuit, CircuitProgram};
use hekate_program::permutation::{BusKind, PermutationCheckSpec, Side, Source};
use hekate_program::{FixedShape, ProgramInstance, ProgramWitness};
use hekate_sdk::preflight::baseline::Baseline;
use hekate_sdk::preflight::{
    Check, PreflightReport, TableId, check_air_constraints, check_air_rows, preflight,
};

const NUM_VARS: usize = 3;
const N: usize = 1 << NUM_VARS;
const PINNED_ROWS: usize = N / 2;

const X: usize = 0;
const PIN: usize = 1;

const ZERO: usize = 0;
const LEFT: usize = 1;
const RIGHT: usize = 2;
const SWITCH: usize = 3;

type F = Block128;

/// A change to the trace, the rows it writes and the check that catches it.
type Tamper = (fn(&mut ColumnTrace), &'static [usize], Option<Check>);

/// The failing constraints by index, row and value, then
/// the failing fixed cells by pin, row, actual and expected value.
type Violations = (
    Vec<(usize, usize, Flat<F>)>,
    Vec<(usize, usize, Flat<F>, Flat<F>)>,
);

fn constant_column_program() -> CircuitProgram<F> {
    let mut cx = Circuit::<F>::new("ConstantColumn", N).unwrap();

    cx.column(ColumnType::B32);

    let pin = cx.column(ColumnType::Bit);

    cx.fix(
        pin,
        FixedShape::Cadence {
            stride: 1,
            count: PINNED_ROWS,
            origin: 0,
            values: vec![F::ONE],
        },
    );

    let cs = cx.cs();

    cs.constrain(cs.next(X) + cs.col(X));

    cx.compile().unwrap()
}

fn trace_with(tamper: impl FnOnce(&mut ColumnTrace)) -> ColumnTrace {
    let x = vec![Flat::from_raw(Block32(5)); N];
    let pin = (0..N)
        .map(|r| if r < PINNED_ROWS { Bit::ONE } else { Bit::ZERO })
        .collect();

    let mut trace = ColumnTrace::new(NUM_VARS).unwrap();
    trace.add_column(TraceColumn::B32(x)).unwrap();
    trace.add_column(TraceColumn::Bit(pin)).unwrap();

    tamper(&mut trace);

    trace
}

fn set_x(trace: &mut ColumnTrace, row: usize, value: u32) {
    let TraceColumn::B32(x) = &mut trace.columns[X] else {
        panic!("X is a B32 column");
    };

    x[row] = Flat::from_raw(Block32(value));
}

fn set_pin(trace: &mut ColumnTrace, row: usize, value: Bit) {
    let TraceColumn::Bit(pin) = &mut trace.columns[PIN] else {
        panic!("PIN is a Bit column");
    };

    pin[row] = value;
}

fn full_check(program: &CircuitProgram<F>, trace: &ColumnTrace) -> Violations {
    let mut report = PreflightReport::new();
    check_air_constraints(program, trace, TableId::Main, &mut report).unwrap();

    violations(&report)
}

fn row_check(
    program: &CircuitProgram<F>,
    trace: &ColumnTrace,
    rows: &[usize],
) -> errors::Result<Violations> {
    let mut report = PreflightReport::new();
    check_air_rows(program, trace, TableId::Main, rows, &mut report)?;

    Ok(violations(&report))
}

fn violations(report: &PreflightReport<F>) -> Violations {
    (
        report
            .constraint_violations
            .iter()
            .map(|v| (v.constraint_idx, v.row_idx, v.value))
            .collect(),
        report
            .fixed_column_violations
            .iter()
            .map(|v| (v.pin_idx, v.row_idx, v.actual, v.expected))
            .collect(),
    )
}

fn packed_program() -> CircuitProgram<F> {
    let mut cx = Circuit::<F>::new("PackedByte", N).unwrap();

    cx.expand_bits(1, ColumnType::B8);

    let cs = cx.cs();

    cs.constrain(cs.col(0) * (cs.one() + cs.col(0)));

    cx.compile().unwrap()
}

fn packed_trace() -> ColumnTrace {
    let mut trace = ColumnTrace::new(NUM_VARS).unwrap();
    trace
        .add_column(TraceColumn::B8(vec![Flat::from_raw(Block8(0)); N]))
        .unwrap();

    trace
}

/// Builds a program that gives every check something to catch. ZERO is
/// constrained, LEFT is 5 on row 0, SWITCH is a fixed column, and a bus
/// of `kind` holds LEFT equal to RIGHT on each row.
fn judged_program(num_vars: usize, kind: BusKind) -> CircuitProgram<F> {
    let mut cx = Circuit::<F>::new("Judged", 1 << num_vars).unwrap();

    let cols = cx.schema(&[
        ColumnType::B32,
        ColumnType::B32,
        ColumnType::B32,
        ColumnType::Bit,
    ]);

    for (col, side) in [(LEFT, Side::Request), (RIGHT, Side::Response)] {
        let key = Source::Column(cols.at(col).index());
        let spec = match kind {
            BusKind::Lookup => PermutationCheckSpec::new_lookup(vec![(key, b"k0")], None),
            BusKind::Permutation => {
                let rank = Source::EmitRank(side);

                PermutationCheckSpec::new(vec![(key, b"k0"), (rank, b"k_rank")], None)
            }
        };

        cx.bus("sides", spec);
    }

    cx.boundary(cols.at(LEFT), 0, F::from(5u128));
    cx.fix(
        cols.at(SWITCH),
        FixedShape::Periodic {
            period: 2,
            values: vec![F::ZERO, F::ONE],
        },
    );

    let cs = cx.cs();
    cs.constrain(cs.col(ZERO));

    cx.compile().unwrap()
}

fn judged_witness(num_vars: usize, tamper: fn(&mut ColumnTrace)) -> ProgramWitness<F> {
    let num_rows = 1u32 << num_vars;
    let zero = vec![Block32(0).to_hardware(); num_rows as usize];
    let side: Vec<_> = (0..num_rows)
        .map(|row| Block32(row + 5).to_hardware())
        .collect();
    let switch = (0..num_rows).map(|row| Bit::from(row as u128)).collect();

    let mut trace = ColumnTrace::new(num_vars).unwrap();

    trace.add_column(TraceColumn::B32(zero)).unwrap();
    trace.add_column(TraceColumn::B32(side.clone())).unwrap();
    trace.add_column(TraceColumn::B32(side)).unwrap();
    trace.add_column(TraceColumn::Bit(switch)).unwrap();

    tamper(&mut trace);

    ProgramWitness::new(trace)
}

fn set_word(trace: &mut ColumnTrace, col: usize, row: usize, value: u32) {
    let TraceColumn::B32(words) = &mut trace.columns[col] else {
        panic!("column {col} holds no words");
    };

    words[row] = Block32(value).to_hardware();
}

fn flip_switch(trace: &mut ColumnTrace, row: usize) {
    let TraceColumn::Bit(switch) = &mut trace.columns[SWITCH] else {
        panic!("SWITCH is a Bit column");
    };

    switch[row] += Bit::ONE;
}

#[test]
fn row_check_matches_full_check_at_each_row() {
    let program = constant_column_program();
    let trace = trace_with(|t| {
        set_x(t, 3, 9);
        set_pin(t, 6, Bit::ONE);
    });

    let full = full_check(&program, &trace);

    assert_eq!(full.0.iter().map(|v| v.1).collect::<Vec<_>>(), [2, 3]);
    assert_eq!(full.1.iter().map(|v| v.1).collect::<Vec<_>>(), [6]);

    for row in 0..N {
        let at_row: Violations = (
            full.0.iter().filter(|v| v.1 == row).copied().collect(),
            full.1.iter().filter(|v| v.1 == row).copied().collect(),
        );

        assert_eq!(row_check(&program, &trace, &[row]).unwrap(), at_row);
    }
}

#[test]
fn row_check_reads_row_zero_from_last_row() {
    let program = constant_column_program();
    let trace = trace_with(|t| set_x(t, 0, 9));

    let (constraints, pins) = row_check(&program, &trace, &[N - 1]).unwrap();

    assert_eq!(constraints.iter().map(|v| v.1).collect::<Vec<_>>(), [N - 1]);
    assert!(pins.is_empty());
}

#[test]
fn row_check_over_every_row_matches_full_check() {
    let program = constant_column_program();
    let trace = trace_with(|t| {
        set_x(t, 0, 9);
        set_x(t, 5, 7);
        set_pin(t, 1, Bit::ZERO);
    });

    let rows: Vec<usize> = (0..N).rev().chain(0..N).collect();

    assert_eq!(
        row_check(&program, &trace, &rows).unwrap(),
        full_check(&program, &trace)
    );
}

#[test]
fn row_check_rejects_row_past_trace_height() {
    let program = packed_program();
    let trace = packed_trace();

    let err = row_check(&program, &trace, &[1, N]).unwrap_err();

    assert!(matches!(
        err,
        errors::Error::Trace(trace::Error::RowIndexOutOfBounds {
            row_idx: N,
            num_rows: N,
        })
    ));
}

#[test]
fn judge_names_check_of_whole_preflight() {
    let tampers: [Tamper; 5] = [
        (|t| set_word(t, ZERO, 3, 1), &[3], Some(Check::Constraint)),
        (
            |t| {
                set_word(t, LEFT, 0, 9);
                set_word(t, RIGHT, 0, 9);
            },
            &[0],
            Some(Check::Boundary),
        ),
        // LEFT swaps the words of rows 2 and 3,
        // which changes nothing but their order.
        (
            |t| {
                set_word(t, LEFT, 2, 8);
                set_word(t, LEFT, 3, 7);
            },
            &[2, 3],
            Some(Check::Bus),
        ),
        (|t| flip_switch(t, 4), &[4], Some(Check::FixedColumn)),
        (
            |t| {
                set_word(t, LEFT, 6, 77);
                set_word(t, RIGHT, 6, 77);
            },
            &[6],
            None,
        ),
    ];

    // Eight rows are judged one by one, and all 32 as a whole table
    for (kind, num_vars) in [
        (BusKind::Lookup, 3),
        (BusKind::Lookup, 5),
        (BusKind::Permutation, 3),
        (BusKind::Permutation, 5),
    ] {
        let program = judged_program(num_vars, kind);
        let instance = ProgramInstance::new(1 << num_vars, vec![]);
        let clean = judged_witness(num_vars, |_| {});

        let Ok(baseline) = Baseline::new(&program, &instance, &clean).unwrap() else {
            panic!("the fixture fails preflight");
        };

        let mut judge = baseline.judge();

        for (tamper, rows, expected) in tampers {
            let copy = judged_witness(num_vars, tamper);
            let whole = preflight(&program, &instance, &copy).unwrap();

            assert_eq!(whole.first_failure(), expected);

            let twice = rows.iter().rev().chain(rows).copied();
            let some = judge.first_failure(&copy, TableId::Main, twice).unwrap();

            assert_eq!(some, expected);

            let every = judge.first_failure(&copy, TableId::Main, 0..1 << num_vars);
            assert_eq!(every.unwrap(), expected);
        }
    }
}

#[test]
fn judge_rejects_rows_and_tables_it_lacks() {
    let program = judged_program(NUM_VARS, BusKind::Lookup);
    let instance = ProgramInstance::new(N, vec![]);
    let clean = judged_witness(NUM_VARS, |_| {});

    let Ok(baseline) = Baseline::new(&program, &instance, &clean).unwrap() else {
        panic!("the fixture fails preflight");
    };

    let mut judge = baseline.judge();

    assert!(matches!(
        judge.first_failure(&clean, TableId::Main, [1, N]),
        Err(errors::Error::Trace(trace::Error::RowIndexOutOfBounds {
            row_idx: N,
            num_rows: N,
        }))
    ));
    assert!(matches!(
        judge.first_failure(&clean, TableId::Chiplet(0), [1]),
        Err(errors::Error::Protocol {
            message: "tampered table is not in the clean witness",
            ..
        })
    ));

    let taller = judged_witness(NUM_VARS + 1, |_| {});
    assert!(matches!(
        judge.first_failure(&taller, TableId::Main, [1]),
        Err(errors::Error::Protocol {
            message: "tampered table and its clean one differ in height",
            ..
        })
    ));
}

#[test]
fn dirty_witness_gives_its_report() {
    let program = judged_program(NUM_VARS, BusKind::Lookup);
    let instance = ProgramInstance::new(N, vec![]);
    let dirty = judged_witness(NUM_VARS, |t| set_word(t, ZERO, 3, 1));

    let Err(report) = Baseline::new(&program, &instance, &dirty).unwrap() else {
        panic!("a dirty witness gave a baseline");
    };

    assert_eq!(report.first_failure(), Some(Check::Constraint));
}
