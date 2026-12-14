// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder};
use hekate_math::{Bit, Block16, Block32, Block128, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::Circuit;
use hekate_program::permutation::{BusKind, PermutationCheckSpec, Service, ServiceSlot, Source};
use hekate_program::{CadenceSegment, FixedShape, ProgramWitness, define_columns};
use hekate_verifier::prepared::Heights;

use crate::record::{Break, Case, Edit, F, fill_fixed, fixed_value, word};

const HOST_VARS: usize = 4;
const A_VARS: usize = 4;
const B_VARS: usize = 3;
const C_VARS: usize = 9;

const PIN_ROW: usize = 0;
const PIN: u32 = 0x5EED_0001;

define_columns! {
    HostColumns {
        V1: B32,
        S1: Bit,
        V2: B32,
        S2: Bit,
        X: B16,
        Y: B16,
        S3: Bit,
        Z: B32,
        PH: B8,
        S4: Bit,
        U: B32,
        S5: Bit,
        W: B32,
        S6: Bit,
        Z2: B32,
    }
}

define_columns! {
    AColumns {
        V1: B32,
        S1: Bit,
        X: B16,
        Y: B16,
        S3: Bit,
        Z: B32,
        PH: B8,
        S4: Bit,
        Z2: B32,
        PIN: B32,
    }
}

define_columns! {
    BColumns {
        V2: B32,
        S2: Bit,
        U: B32,
        SEND: Bit,
        RECV: Bit,
        W: B32,
        S6: Bit,
        SQ: B32,
        SQS: Bit,
    }
}

define_columns! {
    CColumns {
        BIT: Bit,
    }
}

pub fn case() -> errors::Result<Case> {
    let mut cx = Circuit::<F>::new("FormalHost", 1 << HOST_VARS)?;

    let cols = cx.schema(&HostColumns::build_layout());
    let col = |i: usize| cols.at(i);

    for (i, shape) in host_shapes() {
        cx.fix(col(i), shape);
    }

    {
        let cs = cx.cs();

        let at = |i: usize| cs.col(col(i).index());

        cs.assert_zero_when(cs.one() + at(HostColumns::S1), at(HostColumns::V1));
    }

    cx.call(&square(), &[col(HostColumns::V1)], col(HostColumns::S1))?;
    cx.call(&twist(), &[col(HostColumns::V2)], col(HostColumns::S2))?;

    let idx = |i: usize| col(i).index();

    cx.bus(
        "formal_row",
        row_spec(
            idx(HostColumns::X),
            idx(HostColumns::Y),
            Some(idx(HostColumns::S3)),
        ),
    );
    cx.bus(
        "formal_phase",
        phase_spec(
            idx(HostColumns::Z),
            idx(HostColumns::PH),
            idx(HostColumns::S4),
        ),
    );
    cx.bus(
        "formal_pair",
        PermutationCheckSpec::new(
            vec![
                (Source::Column(idx(HostColumns::U)), b"kappa_pair_value"),
                (Source::RowIndexByte(0), b"kappa_pair_clk"),
            ],
            Some(idx(HostColumns::S5)),
        ),
    );
    cx.bus(
        "formal_lookup",
        PermutationCheckSpec::new_lookup(
            vec![(Source::Column(idx(HostColumns::W)), b"kappa_lookup_value")],
            Some(idx(HostColumns::S6)),
        ),
    );
    cx.bus("formal_all", all_spec(idx(HostColumns::Z2)));

    cx.attach(chiplet_a()?);
    cx.attach(chiplet_b()?);
    cx.attach(chiplet_c()?);

    let program = cx.compile()?;

    Ok(Case {
        name: "buses",
        program,
        heights: Heights {
            main_rows: 1 << HOST_VARS,
            chiplet_rows: vec![1 << A_VARS, 1 << B_VARS, 1 << C_VARS],
        },
        public: Vec::new(),
        witness: ProgramWitness::new(host_trace()?).with_chiplets(vec![
            a_trace()?,
            b_trace()?,
            c_trace()?,
        ]),
        breaks: breaks(),
    })
}

fn chiplet_a() -> errors::Result<ChipletDef<F>> {
    let mut cx = Circuit::<F>::new("FormalA", 1 << A_VARS)?;

    let cols = cx.schema(&AColumns::build_layout());
    let col = |i: usize| cols.at(i);
    let idx = |i: usize| col(i).index();

    for (i, shape) in a_shapes() {
        cx.fix(col(i), shape);
    }

    {
        let cs = cx.cs();

        let at = |i: usize| cs.col(idx(i));

        cs.assert_zero_when(cs.one() + at(AColumns::S1), at(AColumns::V1));
        cs.constrain(at(AColumns::S1) * at(AColumns::S1) * at(AColumns::S1) + at(AColumns::S1));
    }

    cx.bus(
        square().bus_id,
        square().respond(&[idx(AColumns::V1)], idx(AColumns::S1))?,
    );
    cx.bus(
        "formal_row",
        row_spec(idx(AColumns::X), idx(AColumns::Y), Some(idx(AColumns::S3))),
    );
    cx.bus(
        "formal_phase",
        phase_spec(idx(AColumns::Z), idx(AColumns::PH), idx(AColumns::S4)),
    );
    cx.bus("formal_all", all_spec(idx(AColumns::Z2)));
    cx.boundary(col(AColumns::PIN), PIN_ROW, F::from(Block32(PIN)));

    ChipletDef::from_air(&cx.compile()?)
}

fn chiplet_b() -> errors::Result<ChipletDef<F>> {
    let mut cx = Circuit::<F>::new("FormalB", 1 << B_VARS)?;

    let cols = cx.schema(&BColumns::build_layout());
    let col = |i: usize| cols.at(i);
    let idx = |i: usize| col(i).index();

    for (i, shape) in b_shapes() {
        cx.fix(col(i), shape);
    }

    {
        let cs = cx.cs();

        let at = |i: usize| cs.col(idx(i));

        cs.constrain(at(BColumns::SEND) * at(BColumns::RECV));
        cs.assert_zero_when(cs.one() + at(BColumns::S2), at(BColumns::V2));
    }

    cx.bus(
        twist().bus_id,
        twist().respond(&[idx(BColumns::V2)], idx(BColumns::S2))?,
    );
    cx.call(&square(), &[col(BColumns::SQ)], col(BColumns::SQS))?;
    cx.bus(
        "formal_pair",
        PermutationCheckSpec::new_paired(
            vec![
                (Source::Column(idx(BColumns::U)), b"kappa_pair_value"),
                (Source::RowIndexByte(0), b"kappa_pair_clk"),
            ],
            idx(BColumns::SEND),
            idx(BColumns::RECV),
            BusKind::Permutation,
        ),
    );
    cx.bus(
        "formal_lookup",
        PermutationCheckSpec::new_lookup(
            vec![
                (Source::Column(idx(BColumns::W)), b"kappa_lookup_value"),
                (Source::Const(0), b"kappa_lookup_pad"),
            ],
            Some(idx(BColumns::S6)),
        ),
    );

    ChipletDef::from_air(&cx.compile()?)
}

fn chiplet_c() -> errors::Result<ChipletDef<F>> {
    let mut cx = Circuit::<F>::new("FormalC", 1 << C_VARS)?;

    let bit = cx.column(ColumnType::Bit);

    {
        let cs = cx.cs();

        cs.assert_boolean(cs.col(bit.index()));
    }

    ChipletDef::from_air(&cx.compile()?)
}

fn square() -> Service {
    Service {
        bus_id: "formal_square",
        kind: BusKind::Permutation,
        slots: vec![
            ServiceSlot::Value(b"kappa_square_value"),
            ServiceSlot::EmitRank,
        ],
    }
}

fn twist() -> Service {
    Service {
        bus_id: "formal_twist",
        kind: BusKind::Permutation,
        slots: vec![
            ServiceSlot::Value(b"kappa_twist_value"),
            ServiceSlot::Const(b"kappa_twist_tag", 0x7157),
            ServiceSlot::EmitRank,
        ],
    }
}

fn row_spec(x: usize, y: usize, selector: Option<usize>) -> PermutationCheckSpec {
    PermutationCheckSpec::new(
        vec![
            (Source::Columns(vec![x, y]), b"kappa_row_pair"),
            (Source::RowIndexByte(0), b"kappa_row_clk"),
            (Source::Const(0x0D), b"kappa_row_tag"),
        ],
        selector,
    )
}

fn phase_spec(z: usize, phase: usize, selector: usize) -> PermutationCheckSpec {
    PermutationCheckSpec::new(
        vec![
            (Source::Column(z), b"kappa_phase_value"),
            (Source::PhaseColumn(phase), b"kappa_phase"),
            (Source::RowIndexLeBytes(1), b"kappa_phase_clk"),
        ],
        Some(selector),
    )
}

fn all_spec(z: usize) -> PermutationCheckSpec {
    PermutationCheckSpec::new(
        vec![
            (Source::Column(z), b"kappa_all_value"),
            (Source::RowIndexByte(0), b"kappa_all_clk"),
        ],
        None,
    )
}

fn host_shapes() -> Vec<(usize, FixedShape<F>)> {
    vec![
        (
            HostColumns::S1,
            FixedShape::Cadence {
                stride: 4,
                count: 4,
                origin: 0,
                values: bits(&[1, 0, 0, 0]),
            },
        ),
        (
            HostColumns::S2,
            FixedShape::Segments(vec![
                CadenceSegment {
                    stride: 2,
                    count: 2,
                    origin: 1,
                    values: bits(&[1, 0]),
                },
                CadenceSegment {
                    stride: 4,
                    count: 1,
                    origin: 10,
                    values: bits(&[1, 0, 0, 1]),
                },
            ]),
        ),
        (
            HostColumns::S3,
            FixedShape::Dense(bits(&[0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0])),
        ),
        (HostColumns::PH, phase_shape()),
        (HostColumns::S4, phase_rows()),
        (HostColumns::S5, sparse(&[1, 4])),
        (HostColumns::S6, sparse(&[2, 6])),
    ]
}

fn a_shapes() -> Vec<(usize, FixedShape<F>)> {
    vec![
        (
            AColumns::S1,
            FixedShape::Periodic {
                period: 4,
                values: bits(&[0, 1, 0, 1]),
            },
        ),
        (AColumns::S3, sparse(&[2, 6, 7, 11])),
        (AColumns::PH, phase_shape()),
        (AColumns::S4, phase_rows()),
    ]
}

fn b_shapes() -> Vec<(usize, FixedShape<F>)> {
    vec![
        (BColumns::S2, sparse(&[0, 2, 5, 7])),
        (BColumns::SEND, sparse(&[1])),
        (BColumns::RECV, sparse(&[4])),
        (BColumns::S6, sparse(&[2, 6])),
        (BColumns::SQS, sparse(&[1, 3, 4, 6])),
    ]
}

fn phase_shape() -> FixedShape<F> {
    FixedShape::Periodic {
        period: 2,
        values: vec![F::from(Block128(5)), F::from(Block128(9))],
    }
}

fn phase_rows() -> FixedShape<F> {
    FixedShape::Periodic {
        period: 8,
        values: bits(&[0, 0, 0, 1, 0, 0, 0, 0]),
    }
}

fn sparse(rows: &[usize]) -> FixedShape<F> {
    FixedShape::Sparse(rows.iter().map(|&row| (row, F::ONE)).collect())
}

fn bits(values: &[u8]) -> Vec<F> {
    values
        .iter()
        .map(|&v| match v {
            1 => F::ONE,
            _ => F::ZERO,
        })
        .collect()
}

fn host_trace() -> errors::Result<ColumnTrace> {
    let layout = HostColumns::build_layout();
    let mut tb = TraceBuilder::new(&layout, HOST_VARS)?;

    let shapes = host_shapes();
    fill_fixed(&mut tb, &layout, &shapes, HOST_VARS)?;

    let on = |i: usize, row: usize| on(&shapes, i, row, HOST_VARS);
    let square_rows = rows_where(|row| on(HostColumns::S1, row), HOST_VARS);
    let twist_rows = rows_where(|row| on(HostColumns::S2, row), HOST_VARS);

    for (t, &row) in square_rows.iter().enumerate() {
        tb.set_b32(HostColumns::V1, row, Block32(square_value(t)))?;
    }

    for (t, &row) in twist_rows.iter().enumerate() {
        tb.set_b32(HostColumns::V2, row, Block32(twist_value(t)))?;
    }

    for row in 0..1 << HOST_VARS {
        tb.set_b16(HostColumns::X, row, Block16(word(1, row) as u16))?;
        tb.set_b16(HostColumns::Y, row, Block16(word(2, row) as u16))?;
        tb.set_b32(HostColumns::Z, row, Block32(word(3, row) as u32))?;
        tb.set_b32(HostColumns::U, row, Block32(word(4, row) as u32))?;
        tb.set_b32(HostColumns::W, row, Block32(word(5, row) as u32))?;
        tb.set_b32(HostColumns::Z2, row, Block32(word(6, row) as u32))?;
    }

    Ok(tb.build())
}

fn a_trace() -> errors::Result<ColumnTrace> {
    let layout = AColumns::build_layout();
    let mut tb = TraceBuilder::new(&layout, A_VARS)?;

    let shapes = a_shapes();
    fill_fixed(&mut tb, &layout, &shapes, A_VARS)?;

    let square_rows = rows_where(|row| on(&shapes, AColumns::S1, row, A_VARS), A_VARS);

    let host = host_shapes();
    let host_requests = rows_where(|row| on(&host, HostColumns::S1, row, HOST_VARS), HOST_VARS);

    for (t, &row) in square_rows.iter().enumerate() {
        let value = match t.checked_sub(host_requests.len()) {
            None => square_value(t),
            Some(i) => chiplet_square_value(i),
        };

        tb.set_b32(AColumns::V1, row, Block32(value))?;
    }

    for row in 0..1 << A_VARS {
        tb.set_b16(AColumns::X, row, Block16(word(1, row) as u16))?;
        tb.set_b16(AColumns::Y, row, Block16(word(2, row) as u16))?;
        tb.set_b32(AColumns::Z, row, Block32(word(3, row) as u32))?;
        tb.set_b32(AColumns::Z2, row, Block32(word(6, row) as u32))?;
        tb.set_b32(AColumns::PIN, row, Block32(word(7, row) as u32))?;
    }

    tb.set_b32(AColumns::PIN, PIN_ROW, Block32(PIN))?;

    Ok(tb.build())
}

fn b_trace() -> errors::Result<ColumnTrace> {
    let layout = BColumns::build_layout();
    let mut tb = TraceBuilder::new(&layout, B_VARS)?;

    let shapes = b_shapes();
    fill_fixed(&mut tb, &layout, &shapes, B_VARS)?;

    let twist_rows = rows_where(|row| on(&shapes, BColumns::S2, row, B_VARS), B_VARS);

    for (t, &row) in twist_rows.iter().enumerate() {
        tb.set_b32(BColumns::V2, row, Block32(twist_value(t)))?;
    }

    let square_rows = rows_where(|row| on(&shapes, BColumns::SQS, row, B_VARS), B_VARS);

    for (i, &row) in square_rows.iter().enumerate() {
        tb.set_b32(BColumns::SQ, row, Block32(chiplet_square_value(i)))?;
    }

    for row in 0..1 << B_VARS {
        tb.set_b32(BColumns::U, row, Block32(word(4, row) as u32))?;
        tb.set_b32(BColumns::W, row, Block32(word(5, row) as u32))?;
    }

    Ok(tb.build())
}

fn c_trace() -> errors::Result<ColumnTrace> {
    let mut tb = TraceBuilder::new(&CColumns::build_layout(), C_VARS)?;

    for row in 0..1 << C_VARS {
        tb.set_bit(CColumns::BIT, row, Bit::new((word(8, row) & 1) as u8))?;
    }

    Ok(tb.build())
}

fn breaks() -> Vec<Break> {
    let edit = |table: usize, col: usize, row: usize, value: u128| Edit {
        table,
        col,
        row,
        value,
    };

    let host = host_shapes();
    let emits = rows_where(|row| on(&host, HostColumns::S3, row, HOST_VARS), HOST_VARS);

    let key_of = |row: usize, from: usize| {
        [
            edit(0, HostColumns::X, row, u128::from(word(1, from) as u16)),
            edit(0, HostColumns::Y, row, u128::from(word(2, from) as u16)),
        ]
    };

    vec![
        Break {
            name: "kept",
            edits: vec![edit(3, CColumns::BIT, 0, u128::from(word(8, 0) & 1 ^ 1))],
        },
        Break {
            name: "permutation",
            edits: vec![edit(0, HostColumns::V1, 4, 0x1234)],
        },
        Break {
            name: "rank_order",
            edits: vec![
                edit(0, HostColumns::V1, 0, u128::from(square_value(1))),
                edit(0, HostColumns::V1, 4, u128::from(square_value(0))),
            ],
        },
        Break {
            name: "lookup",
            edits: vec![edit(2, BColumns::W, 2, 0x4321)],
        },
        Break {
            name: "key",
            edits: vec![edit(1, AColumns::X, 6, 0x0101)],
        },
        Break {
            name: "row_index",
            edits: [key_of(emits[0], emits[1]), key_of(emits[1], emits[0])]
                .into_iter()
                .flatten()
                .collect(),
        },
        Break {
            name: "paired",
            edits: vec![edit(2, BColumns::U, 4, 0x2222)],
        },
        Break {
            name: "chiplet_boundary",
            edits: vec![edit(1, AColumns::PIN, PIN_ROW, u128::from(PIN ^ 1))],
        },
        Break {
            name: "chiplet_rule",
            edits: vec![edit(2, BColumns::V2, 1, 0x99)],
        },
    ]
}

fn on(shapes: &[(usize, FixedShape<F>)], col: usize, row: usize, num_vars: usize) -> bool {
    shapes
        .iter()
        .find(|(c, _)| *c == col)
        .is_some_and(|(_, shape)| fixed_value(shape, row, num_vars) == 1)
}

fn rows_where(on: impl Fn(usize) -> bool, num_vars: usize) -> Vec<usize> {
    (0..1 << num_vars).filter(|&row| on(row)).collect()
}

fn square_value(t: usize) -> u32 {
    word(9, t) as u32 | 1
}

fn chiplet_square_value(i: usize) -> u32 {
    word(11, i) as u32 | 1
}

fn twist_value(t: usize) -> u32 {
    word(10, t) as u32 | 1
}
