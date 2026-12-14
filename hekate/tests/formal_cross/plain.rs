// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, TraceBuilder};
use hekate_math::Block32;
use hekate_program::circuit::Circuit;
use hekate_program::{FixedShape, ProgramWitness, define_columns};
use hekate_verifier::prepared::Heights;

use crate::record::{Break, Case, Edit, F, fill_fixed, word};

const NUM_VARS: usize = 3;

define_columns! {
    PlainColumns {
        A: B32,
        LAST: Bit,
    }
}

pub fn case() -> errors::Result<Case> {
    let mut cx = Circuit::<F>::new("FormalPlain", 1 << NUM_VARS)?;

    let cols = cx.schema(&PlainColumns::build_layout());

    let col = |i: usize| cols.at(i);

    cx.fix(col(PlainColumns::LAST), FixedShape::LastRow);

    {
        let cs = cx.cs();

        let a = col(PlainColumns::A).index();

        cs.assert_zero_when(
            cs.col(col(PlainColumns::LAST).index()),
            cs.next(a) + cs.col(a),
        );
    }

    Ok(Case {
        name: "plain",
        program: cx.compile()?,
        heights: Heights {
            main_rows: 1 << NUM_VARS,
            chiplet_rows: Vec::new(),
        },
        public: Vec::new(),
        witness: ProgramWitness::new(trace()?),
        breaks: vec![Break {
            name: "rule",
            edits: vec![Edit {
                table: 0,
                col: PlainColumns::A,
                row: 3,
                value: 5,
            }],
        }],
    })
}

fn trace() -> errors::Result<ColumnTrace> {
    let layout = PlainColumns::build_layout();
    let mut tb = TraceBuilder::new(&layout, NUM_VARS)?;

    for row in 0..1 << NUM_VARS {
        tb.set_b32(PlainColumns::A, row, Block32(word(1, 0) as u32))?;
    }

    fill_fixed(
        &mut tb,
        &layout,
        &[(PlainColumns::LAST, FixedShape::LastRow)],
        NUM_VARS,
    )?;

    Ok(tb.build())
}
