// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, TraceBuilder};
use hekate_keccak::{CpuKeccakColumns, KeccakChiplet, KeccakWitness, generate_keccak_trace};
use hekate_math::{Bit, Block64, TowerField};
use hekate_program::ProgramWitness;
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, Col};
use hekate_verifier::prepared::Heights;

use crate::record::{Break, Case, Edit, F};

const NUM_VARS: usize = 5;
const ROWS: usize = 1 << NUM_VARS;
const OUTPUT_ROW: usize = KeccakChiplet::BLOCK_ROWS - 1;
const BROKEN_ROW: usize = 1;

pub fn case() -> errors::Result<Case> {
    let mut cx = Circuit::<F>::new("FormalKeccak", ROWS)?;

    let cpu = cx.schema(&CpuKeccakColumns::build_layout());
    let selector = cpu.at(CpuKeccakColumns::SELECTOR);
    let lanes: Vec<Col> = (0..25)
        .map(|lane| cpu.at(CpuKeccakColumns::LANES + lane))
        .collect();

    cx.call(&KeccakChiplet::service(), &lanes, selector)?;
    cx.fix(
        selector,
        KeccakChiplet::host_selector_shape(KeccakChiplet::BLOCK_ROWS, 1),
    );

    for row in [0, OUTPUT_ROW] {
        for &lane in &lanes {
            cx.publish(lane, row);
        }
    }

    cx.attach(ChipletDef::from_air(&KeccakChiplet::new(ROWS, 1))?);

    let input = [0u64; 25];
    let mut output = input;
    keccak::Keccak::new().with_f1600(|f| f(&mut output));

    let public = input
        .iter()
        .chain(&output)
        .map(|&word| F::from(Block64(word)))
        .collect();

    let chiplet = generate_keccak_trace(&[input.map(Block64)], ROWS)?;

    Ok(Case {
        name: "keccak",
        program: cx.compile()?,
        heights: Heights {
            main_rows: ROWS,
            chiplet_rows: vec![ROWS],
        },
        public,
        witness: ProgramWitness::new(host_trace(&output)?).with_chiplets(vec![chiplet]),
        breaks: breaks(input),
    })
}

fn host_trace(output: &[u64; 25]) -> errors::Result<ColumnTrace> {
    let mut tb = TraceBuilder::new(&CpuKeccakColumns::build_layout(), NUM_VARS)?;

    for (lane, &word) in output.iter().enumerate() {
        tb.set_b64(CpuKeccakColumns::LANES + lane, OUTPUT_ROW, Block64(word))?;
    }

    for row in [0, OUTPUT_ROW] {
        tb.set_bit(CpuKeccakColumns::SELECTOR, row, Bit::ONE)?;
    }

    Ok(tb.build())
}

fn breaks(input: [u64; 25]) -> Vec<Break> {
    let state = KeccakChiplet::ROUND_CONSTANTS[..BROKEN_ROW]
        .iter()
        .fold(input, |state, &rc| KeccakWitness::keccak_f_round(state, rc));

    vec![Break {
        name: "round",
        edits: vec![Edit {
            table: 1,
            col: 0,
            row: BROKEN_ROW,
            value: u128::from(state[0] ^ (1 << 63)),
        }],
    }]
}
