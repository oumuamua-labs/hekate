// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Statement the `verify` fuzz target holds proofs to, shaped to reach
//! the chiplet loop, both bus kinds, the fixed tree and the outer argument.

use hekate_core::config::Config;
use hekate_core::errors;
use hekate_core::proofs::InnerProof;
use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder};
use hekate_crypto::DefaultHasher;
use hekate_crypto::merkle::MerkleArity;
use hekate_crypto::transcript::Transcript;
use hekate_math::{Bit, Block32, Block256, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram};
use hekate_program::define_columns;
use hekate_program::permutation::{BusKind, Service, ServiceSlot};
use hekate_program::{FixedShape, ProgramInstance, ProgramWitness};
use hekate_verifier::prepared::{Heights, PreparedProgram, VerifierScratch};
use hekate_verifier::rejection::Rejection;
use hekate_verifier::{HekateVerifier, Verified};

pub type F = Block256;
pub type H = DefaultHasher;

pub const LABEL: &[u8] = b"hekate_fuzz";

const ROWS: usize = (INPUTS.len() * STEPS).next_power_of_two();
const NUM_VARS: usize = ROWS.trailing_zeros() as usize;

/// Rows of one call; its middle rows square without emitting.
const STEPS: usize = 4;

/// Inputs of the three calls, arbitrary words.
const INPUTS: [Block32; 3] = [
    Block32(0x1234_5679),
    Block32(0x9ABC_DEF1),
    Block32(0x0F1E_2D3C),
];

define_columns! {
    HostColumns {
        VAL: B32,
        SEL: Bit,
    }
}

define_columns! {
    SquarerColumns {
        VAL: B32,
        S_EMIT: Bit,
        S_STEP: Bit,
    }
}

pub struct Case {
    pub name: &'static str,
    pub program: CircuitProgram<F>,
    pub instance: ProgramInstance<F>,
    pub config: Config,

    prepared: PreparedProgram<F>,
}

impl Case {
    pub fn verify(&self, proof: &InnerProof<F>) -> Result<Verified, Rejection> {
        HekateVerifier::<F, H>::verify_prepared(
            self.prepared.program_id(),
            &self.prepared,
            &self.instance,
            proof,
            &mut Transcript::new(LABEL),
            &mut VerifierScratch::new(),
        )
    }
}

pub fn cases() -> errors::Result<Vec<Case>> {
    let small = Config {
        num_queries: 4,
        fold_arity_log: 2,
        early_stop_vars: 1,
        ..Config::dev()
    };

    let configs = [
        (
            "zero_knowledge",
            Config {
                zero_knowledge: true,
                ..small.clone()
            },
        ),
        (
            "base",
            Config {
                fold_arity_log: 1,
                ..small.clone()
            },
        ),
        (
            "fixed_tree",
            Config {
                fixed_tree: true,
                merkle_arity: MerkleArity::Four,
                ..small
            },
        ),
    ];

    let heights = [Heights {
        main_rows: ROWS,
        chiplet_rows: vec![ROWS],
    }];

    configs
        .into_iter()
        .map(|(name, config)| {
            let program = host()?;
            let prepared = match config.fixed_tree {
                true => PreparedProgram::keyed::<_, H>(&program, &config, &heights)?,
                false => PreparedProgram::new(&program, &config)?,
            };

            Ok(Case {
                name,
                program,
                instance: ProgramInstance::new(ROWS, public()),
                config,
                prepared,
            })
        })
        .collect()
}

pub fn witness() -> errors::Result<ProgramWitness<F>> {
    Ok(ProgramWitness::new(host_trace()?).with_chiplets(vec![squarer_trace()?]))
}

/// Builds the host. Committing its value as B32 bits read whole puts
/// GF(2) units, and plane bindings under ZK, on the verify path.
fn host() -> errors::Result<CircuitProgram<F>> {
    let mut cx = Circuit::<F>::new("FuzzHost", ROWS)?;

    let bits = cx.expand_bits(1, ColumnType::B32);
    let value = cx.reuse_pass_through(&bits).at(0);
    let sel = cx.column(ColumnType::Bit);

    cx.fix(sel, cadence(emit_step));

    let cs = cx.cs();

    cs.assert_zero_when(cs.one() + cs.col(sel.index()), cs.col(value.index()));

    cx.call(&square(), &[value], sel)?;
    cx.call(&echo(), &[value], sel)?;

    for (row, _) in emits() {
        cx.publish(value, row);
    }

    cx.attach(squarer()?);

    cx.compile()
}

fn squarer() -> errors::Result<ChipletDef<F>> {
    let mut cx = Circuit::<F>::new("FuzzSquarer", ROWS)?;

    let cols = cx.schema(&SquarerColumns::build_layout());
    let value = cols.at(SquarerColumns::VAL);
    let emit = cols.at(SquarerColumns::S_EMIT);
    let step = cols.at(SquarerColumns::S_STEP);

    cx.fix(emit, cadence(emit_step));
    cx.fix(step, cadence(square_step));

    let cs = cx.cs();

    let v = cs.col(value.index());
    let s = cs.col(step.index());
    let idle = (cs.one() + s) * (cs.one() + cs.col(emit.index()));

    cs.assert_zero_when(s, cs.next(value.index()) + v * v);
    cs.assert_zero_when(idle, v);

    for service in [square(), echo()] {
        cx.bus(
            service.bus_id,
            service.respond(&[value.index()], emit.index())?,
        );
    }

    ChipletDef::from_air(&cx.compile()?)
}

fn square() -> Service {
    Service {
        bus_id: "fuzz_square",
        kind: BusKind::Permutation,
        slots: vec![
            ServiceSlot::Value(b"kappa_square_value"),
            ServiceSlot::EmitRank,
        ],
    }
}

/// Lookup service on the values the rank-clocked bus carries, redundant
/// as a statement and there to reach the verifier's Lookup branches.
fn echo() -> Service {
    Service {
        bus_id: "fuzz_echo",
        kind: BusKind::Lookup,
        slots: vec![ServiceSlot::Value(b"kappa_echo_value")],
    }
}

fn cadence(on: fn(usize) -> bool) -> FixedShape<F> {
    FixedShape::Cadence {
        stride: STEPS,
        count: INPUTS.len(),
        origin: 0,
        values: (0..STEPS)
            .map(|step| match on(step) {
                true => F::ONE,
                false => F::ZERO,
            })
            .collect(),
    }
}

fn emit_step(step: usize) -> bool {
    step == 0 || step == STEPS - 1
}

fn square_step(step: usize) -> bool {
    step + 1 < STEPS
}

fn emits() -> impl Iterator<Item = (usize, Block32)> {
    INPUTS.iter().enumerate().flat_map(|(call, &x)| {
        squarings(x)
            .into_iter()
            .enumerate()
            .filter(|&(step, _)| emit_step(step))
            .map(move |(step, value)| (call * STEPS + step, value))
    })
}

fn public() -> Vec<F> {
    emits().map(|(_, value)| F::from(value)).collect()
}

fn host_trace() -> errors::Result<ColumnTrace> {
    let mut tb = TraceBuilder::new(&HostColumns::build_layout(), NUM_VARS)?;

    for (row, value) in emits() {
        tb.set_b32(HostColumns::VAL, row, value)?;
        tb.set_bit(HostColumns::SEL, row, Bit::ONE)?;
    }

    Ok(tb.build())
}

fn squarer_trace() -> errors::Result<ColumnTrace> {
    let mut tb = TraceBuilder::new(&SquarerColumns::build_layout(), NUM_VARS)?;

    for (call, &x) in INPUTS.iter().enumerate() {
        for (step, value) in squarings(x).into_iter().enumerate() {
            let row = call * STEPS + step;

            tb.set_b32(SquarerColumns::VAL, row, value)?;

            if emit_step(step) {
                tb.set_bit(SquarerColumns::S_EMIT, row, Bit::ONE)?;
            }

            if square_step(step) {
                tb.set_bit(SquarerColumns::S_STEP, row, Bit::ONE)?;
            }
        }
    }

    Ok(tb.build())
}

fn squarings(x: Block32) -> [Block32; STEPS] {
    let mut chain = [x; STEPS];
    for step in 1..STEPS {
        chain[step] = chain[step - 1] * chain[step - 1];
    }

    chain
}
