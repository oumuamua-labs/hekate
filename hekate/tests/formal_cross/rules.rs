// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder};
use hekate_math::{Bit, Block8, Block16, Block32, Block64, Block128, TowerField};
use hekate_program::circuit::{Circuit, Col};
use hekate_program::{Air, CadenceSegment, FixedShape, ProgramWitness, define_columns};
use hekate_verifier::prepared::Heights;

use crate::record::{Break, Case, Edit, F, fill_fixed, fixed_value, word};

const NUM_VARS: usize = 4;
const ROWS: usize = 1 << NUM_VARS;

const A0: u128 = 0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210;
const K: u128 = 0x1F2E_3D4C_5B6A_7988_9706_A5B4_C3D2_E1F0;
const C5: u32 = 0xC0FF_EE05;
const Q7: u32 = 0x0BAD_F00D;
const R11: u64 = 0x1122_3344_5566_7788;
const Z: u32 = 0x5A5A_C3C3;
const Q_ROW: usize = 7;
const R_ROW: usize = 11;
const CUSTOM_ROW: usize = 5;
const W0: u32 = 0x3C3C_5A5A;

/// Step of `W`, whose rows alternate `W0` and `W0 + WC`: its ungated
/// next-row root holds on the last row only if next reads row 0.
const WC: u32 = 0x0F1E_2D3C;

const FIXED: [usize; 8] = [
    RulesColumns::LAST,
    RulesColumns::FIRST,
    RulesColumns::CUSTOM,
    RulesColumns::PERIODIC,
    RulesColumns::SPARSE,
    RulesColumns::DENSE,
    RulesColumns::CADENCE,
    RulesColumns::SEGMENTS,
];

define_columns! {
    RulesColumns {
        E8: B8,
        E16: B16,
        E32: B32,
        E64: B64,
        A: B128,
        B: B128,
        CUBE: B128,
        PARITY: Bit,
        P16: B16,
        Q: B32,
        R: B64,
        Z: B32,
        MIX: B128,
        W: B32,
        LAST: Bit,
        FIRST: Bit,
        CUSTOM: Bit,
        PERIODIC: B8,
        SPARSE: B32,
        DENSE: Bit,
        CADENCE: Bit,
        SEGMENTS: Bit,
    }
}

pub fn case() -> errors::Result<Case> {
    let mut cx = Circuit::<F>::new("FormalRules", ROWS)?;

    let e8 = cx.expand_bits(1, ColumnType::B8);
    let e16 = cx.expand_bits(1, ColumnType::B16);
    let e32 = cx.expand_bits(1, ColumnType::B32);
    let e64 = cx.expand_bits(1, ColumnType::B64);

    let w8 = cx.reuse_pass_through(&e8).at(0);
    let w16 = cx.reuse_pass_through(&e16).at(0);
    let w32 = cx.reuse_pass_through(&e32).at(0);
    let w64 = cx.reuse_pass_through(&e64).at(0);

    let a = cx.column(ColumnType::B128);
    let b = cx.column(ColumnType::B128);
    let cube = cx.column(ColumnType::B128);
    let parity = cx.column(ColumnType::Bit);

    let p16 = cx.columns(1, ColumnType::B16);
    let p16_phys = cx.physical(p16)?;
    let p16_bits = cx.reuse_expand_bits(p16_phys);

    let q = cx.column(ColumnType::B32);
    let r = cx.column(ColumnType::B64);
    let z = cx.column(ColumnType::B32);
    let mix = cx.column(ColumnType::B128);
    let w = cx.column(ColumnType::B32);

    let layout = RulesColumns::build_layout();
    let fixed = FIXED.map(|col| cx.column(layout[col]));

    for (&col, shape) in fixed.iter().zip(shapes()) {
        cx.fix(col, shape);
    }

    let [last, first, custom, ..] = fixed;

    {
        let cs = cx.cs();

        let at = |c: Col| cs.col(c.index());

        cs.assert_zero_when(at(last), cs.next(a.index()) + at(a) * at(a) + cs.one());
        cs.constrain(at(b) + cs.scale(F::from(Block128(K)), at(a)));
        cs.assert_zero_when(at(first), at(a) + cs.constant(F::from(Block128(A0))));
        cs.assert_zero_when(at(custom), at(w32) + cs.constant(F::from(Block32(C5))));
        cs.constrain(cs.next(z.index()) + at(z));
        cs.constrain(cs.next(w.index()) + at(w) + cs.constant(F::from(Block32(WC))));

        let byte: Vec<_> = (0..8)
            .map(|k| cs.col(e8.bits(0).at(k).index()))
            .chain([at(parity)])
            .collect();

        cs.constrain(cs.sum(&byte));

        cs.assert_boolean(cs.col(e16.bits(0).at(3).index()));
        cs.assert_boolean(cs.col(e64.bits(0).at(40).index()));
        cs.assert_boolean(cs.col(p16_bits.bits(0).at(2).index()));

        cs.constrain(at(cube) + at(a) * (at(a) * at(b)));

        let packed = [
            (w8, e8.bits(0)),
            (w16, e16.bits(0)),
            (w32, e32.bits(0)),
            (w64, e64.bits(0)),
            (p16.at(0), p16_bits.bits(0)),
        ];

        for (whole, bits) in packed {
            let terms: Vec<_> = bits
                .iter()
                .enumerate()
                .map(|(k, bit)| cs.scale(F::from(Block128(1 << k)), at(bit)))
                .chain([at(whole)])
                .collect();

            cs.constrain(cs.sum(&terms));
        }

        let weighted: Vec<_> = fixed
            .iter()
            .zip(mix_scales())
            .map(|(&col, scale)| cs.scale(F::from(scale), at(col)))
            .chain([at(mix)])
            .collect();

        cs.constrain(cs.sum(&weighted));
    }

    cx.boundary(q, Q_ROW, F::from(Block32(Q7)));
    cx.publish(r, R_ROW);

    let program = cx.compile()?;
    assert_eq!(program.column_layout(), layout);

    Ok(Case {
        name: "rules",
        program,
        heights: Heights {
            main_rows: ROWS,
            chiplet_rows: Vec::new(),
        },
        public: vec![F::from(Block64(R11))],
        witness: ProgramWitness::new(trace()?),
        breaks: breaks(),
    })
}

fn shapes() -> [FixedShape<F>; 8] {
    let f = |v: u128| F::from(Block128(v));

    [
        FixedShape::LastRow,
        FixedShape::FirstRow,
        FixedShape::Custom((0..NUM_VARS).map(|k| CUSTOM_ROW >> k & 1 == 1).collect()),
        FixedShape::Periodic {
            period: 4,
            values: [3, 1, 4, 1].map(f).to_vec(),
        },
        FixedShape::Sparse(vec![(3, f(0xBEEF)), (9, f(7))]),
        FixedShape::Dense((0..ROWS).map(|row| f(u128::from(row % 3 == 0))).collect()),
        FixedShape::Cadence {
            stride: 4,
            count: 3,
            origin: 2,
            values: [1, 0, 0, 1].map(f).to_vec(),
        },
        FixedShape::Segments(vec![
            CadenceSegment {
                stride: 2,
                count: 2,
                origin: 0,
                values: [1, 0].map(f).to_vec(),
            },
            CadenceSegment {
                stride: 3,
                count: 2,
                origin: 8,
                values: [0, 1, 1].map(f).to_vec(),
            },
        ]),
    ]
}

fn trace() -> errors::Result<ColumnTrace> {
    let layout = RulesColumns::build_layout();
    let mut tb = TraceBuilder::new(&layout, NUM_VARS)?;

    let shapes = shapes();
    let scales = mix_scales();
    let custom = shape_of(RulesColumns::CUSTOM);

    let mut a = Block128(A0);
    for row in 0..ROWS {
        let b = Block128(K) * a;
        let mix = shapes
            .iter()
            .zip(scales)
            .fold(Block128::ZERO, |sum, (shape, scale)| {
                sum + scale * Block128(fixed_value(shape, row, NUM_VARS))
            });

        let e8 = word(1, row) as u8;
        let e32 = match fixed_value(&custom, row, NUM_VARS) {
            1 => C5,
            _ => word(3, row) as u32,
        };
        let q = match row {
            Q_ROW => Q7,
            _ => word(6, row) as u32,
        };
        let r = match row {
            R_ROW => R11,
            _ => word(7, row),
        };

        tb.set_b8(RulesColumns::E8, row, Block8(e8))?;
        tb.set_b16(RulesColumns::E16, row, Block16(word(2, row) as u16))?;
        tb.set_b32(RulesColumns::E32, row, Block32(e32))?;
        tb.set_b64(RulesColumns::E64, row, Block64(word(4, row)))?;
        tb.set_b128(RulesColumns::A, row, a)?;
        tb.set_b128(RulesColumns::B, row, b)?;
        tb.set_b128(RulesColumns::CUBE, row, a * (a * b))?;
        tb.set_bit(
            RulesColumns::PARITY,
            row,
            Bit::new((e8.count_ones() % 2) as u8),
        )?;
        tb.set_b16(RulesColumns::P16, row, Block16(word(5, row) as u16))?;
        tb.set_b32(RulesColumns::Q, row, Block32(q))?;
        tb.set_b64(RulesColumns::R, row, Block64(r))?;
        tb.set_b32(RulesColumns::Z, row, Block32(Z))?;
        tb.set_b128(RulesColumns::MIX, row, mix)?;
        tb.set_b32(
            RulesColumns::W,
            row,
            Block32(match row % 2 {
                0 => W0,
                _ => W0 ^ WC,
            }),
        )?;

        a = a * a + Block128::ONE;
    }

    let fixed: Vec<_> = FIXED.into_iter().zip(shapes).collect();
    fill_fixed(&mut tb, &layout, &fixed, NUM_VARS)?;

    Ok(tb.build())
}

fn breaks() -> Vec<Break> {
    let last = shape_of(RulesColumns::LAST);
    let dense = shape_of(RulesColumns::DENSE);

    let edit = |col: usize, row: usize, value: u128| Edit {
        table: 0,
        col,
        row,
        value,
    };

    vec![
        Break {
            name: "kept",
            edits: vec![edit(
                RulesColumns::E16,
                3,
                u128::from(word(2, 3) as u16 ^ 0x0101),
            )],
        },
        Break {
            name: "rule",
            edits: vec![edit(RulesColumns::B, 6, 5)],
        },
        Break {
            name: "next_row",
            edits: vec![edit(RulesColumns::A, 9, 0x77)],
        },
        Break {
            name: "sum",
            edits: vec![edit(RulesColumns::E8, 3, u128::from(word(1, 3) as u8 ^ 1))],
        },
        Break {
            name: "boundary",
            edits: vec![edit(RulesColumns::Q, Q_ROW, u128::from(Q7 ^ 1))],
        },
        Break {
            name: "public_input",
            edits: vec![edit(RulesColumns::R, R_ROW, u128::from(R11 ^ 1))],
        },
        Break {
            name: "fixed",
            edits: vec![edit(
                RulesColumns::DENSE,
                2,
                fixed_value(&dense, 2, NUM_VARS) ^ 1,
            )],
        },
        Break {
            name: "indicator",
            edits: vec![edit(
                RulesColumns::LAST,
                5,
                fixed_value(&last, 5, NUM_VARS) ^ 1,
            )],
        },
    ]
}

fn shape_of(col: usize) -> FixedShape<F> {
    FIXED
        .iter()
        .zip(shapes())
        .find_map(|(&c, shape)| (c == col).then_some(shape))
        .unwrap()
}

fn mix_scales() -> [Block128; FIXED.len()] {
    let mut power = Block128::ONE;

    core::array::from_fn(|_| {
        power *= Block128(K);

        power
    })
}
