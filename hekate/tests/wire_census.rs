// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Every field element a proof publishes carries a
//! hiding mechanism, and the padded ones are exactly
//! the scalars the verifier's pad accounting covers.

use hekate::core::config::Config;
use hekate::core::poly::univariate::UnivariatePoly;
use hekate::core::proofs::{
    FoldEvalProof, InnerProof, LogUpAux, OuterOpening, OuterProof, ProductLevel, SumcheckProof,
    TreeOpening,
};
use hekate::core::trace::{ColumnTrace, ColumnType, TraceColumn};
use hekate::crypto::DefaultHasher;
use hekate::crypto::transcript::Transcript;
use hekate::math::{Bit, Block32, Block64, Block256, TowerField};
use hekate_core::trace::{IntoTraceColumn, TraceBuilder};
use hekate_gadgets::{CpuMemColumns, MemoryEvent, RamChiplet, generate_ram_trace};
use hekate_keccak::{CpuKeccakColumns, KeccakChiplet, KeccakWitness, generate_keccak_trace};
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram, Col};
use hekate_program::digest::program_id;
use hekate_program::expander::RingSwitchPlan;
use hekate_program::fold_pool::FoldPool;
use hekate_program::outer::{OuterStatement, TableParts, TableShape, table_plan};
use hekate_program::{FixedShape, Program, ProgramInstance, ProgramWitness};
use hekate_prover_sys::prove;
use hekate_verifier::HekateVerifier;

type F = Block256;
type H = DefaultHasher;

const NUM_VARS: usize = 5;

#[derive(Default)]
struct Census {
    padded: usize,
    running_claim: usize,
    level_claim: usize,
    fold: usize,
    master_evals: usize,
    mask_masters: usize,
    outer: usize,
    challenge_point: usize,
    opened_bytes: usize,
}

fn step_air(num_rows: usize) -> CircuitProgram<F> {
    let mut cx = Circuit::<F>::new("Step", num_rows).unwrap();

    let val_col = cx.column(ColumnType::B32);
    let q = cx.column(ColumnType::Bit);

    let cs = cx.cs();

    let val = cs.col(val_col.index());
    cs.constrain(cs.col(q.index()) * (cs.next(val_col.index()) + val));

    cx.fix(q, FixedShape::LastRow);

    cx.compile().unwrap()
}

fn ram_air(num_rows: usize, num_events: usize) -> CircuitProgram<F> {
    let mut cx = Circuit::<F>::new("RamCensus", num_rows).unwrap();
    let cpu = cx.schema(&CpuMemColumns::build_layout());

    cx.fix(
        cpu.at(CpuMemColumns::SELECTOR),
        FixedShape::Cadence {
            stride: 1,
            count: num_events,
            origin: 0,
            values: vec![F::ONE],
        },
    );

    cx.bus(RamChiplet::BUS_ID, RamChiplet::cpu_linking_spec());

    let cs = cx.cs();
    cs.assert_boolean(cs.col(CpuMemColumns::IS_WRITE));

    cx.attach(ChipletDef::from_air(&RamChiplet::new(num_rows, num_events)).unwrap());

    cx.compile().unwrap()
}

fn keccak_cpu_program(num_rows: usize, chiplet_rows: usize) -> CircuitProgram<F> {
    let mut cx = Circuit::<F>::new("KeccakCensus", num_rows).unwrap();
    let cpu = cx.schema(&CpuKeccakColumns::build_layout());

    let selector = cpu.at(CpuKeccakColumns::SELECTOR);

    let call_values: Vec<Col> = (0..25)
        .map(|lane| cpu.at(CpuKeccakColumns::LANES + lane))
        .collect();

    cx.call(&KeccakChiplet::service(), &call_values, selector)
        .unwrap();

    cx.fix(selector, KeccakChiplet::host_selector_shape(2, 1));

    cx.attach(ChipletDef::from_air(&KeccakChiplet::new(chiplet_rows, 1)).unwrap());

    cx.compile().unwrap()
}

fn config() -> Config {
    Config {
        num_queries: 4,
        min_security_bits: 0,
        zero_knowledge: true,
        fold_arity_log: 1,
        early_stop_vars: 1,
        ..Config::default()
    }
}

fn sumcheck(proof: &SumcheckProof<F>, census: &mut Census) -> usize {
    let SumcheckProof {
        skip,
        round_polys,
        claimed_evaluation: _,
    } = proof;

    census.padded += skip.len();

    for UnivariatePoly { evals } in round_polys {
        census.padded += evals.len();
    }

    census.running_claim += 1;

    round_polys.len()
}

fn opening(opening: &OuterOpening<F>) -> usize {
    let OuterOpening {
        columns: _,
        values,
        multiproof: _,
    } = opening;

    values.len()
}

fn eval_batch(proof: &FoldEvalProof<F>, census: &mut Census) {
    let FoldEvalProof {
        sumcheck_proof,
        masters,
        mask_masters,
        fold_rounds,
        round_roots: _,
        final_layer,
        openings,
    } = proof;

    sumcheck(sumcheck_proof, census);

    for TreeOpening {
        leaves,
        multiproof: _,
    } in openings
    {
        census.opened_bytes += leaves.len();
    }

    census.fold += fold_rounds.len() + final_layer.len();
    census.master_evals += masters.len();
    census.mask_masters += mask_masters.len();
}

fn point_evaluation(
    (point, claims): &(Vec<F>, Vec<F>),
    zerocheck_rounds: usize,
    census: &mut Census,
) {
    assert_eq!(point.len(), zerocheck_rounds);

    census.challenge_point += point.len();
    census.padded += claims.len();
}

fn logup(aux: &LogUpAux<F>, census: &mut Census) {
    let LogUpAux {
        h_evals,
        claimed_sums,
    } = aux;

    census.padded += h_evals.len() + claimed_sums.len();
}

fn outer(proof: &OuterProof<F>, census: &mut Census) {
    let OuterProof {
        claims_root: _,
        products,
        aux_root: _,
        data_interleaved,
        mask_interleaved,
        linear,
        quadratic,
        pad_opening,
        claims_opening,
        aux_opening,
    } = proof;

    for ProductLevel {
        sums,
        sumcheck:
            SumcheckProof {
                skip,
                round_polys,
                claimed_evaluation: _,
            },
    } in products
    {
        census.padded += sums.len() + skip.len();

        for UnivariatePoly { evals } in round_polys {
            census.padded += evals.len();
        }

        census.level_claim += 1;
    }

    census.outer +=
        data_interleaved.len() + mask_interleaved.len() + linear.len() + quadratic.len();
    census.outer += opening(pad_opening) + opening(claims_opening) + opening(aux_opening);
}

/// No `..` in any wire pattern: a new field element on the
/// wire must stop this compiling until it is classified.
fn census(proof: &InnerProof<F>) -> Census {
    let InnerProof {
        trace_root: _,
        h_root: _,
        zerocheck_proof,
        main_logup_aux,
        main_point_evaluation,
        eval_proof,
        chiplet_rows: _,
        chiplet_zerocheck_proofs,
        chiplet_logup_aux,
        chiplet_point_evaluations,
        pad_root: _,
        outer: outer_proof,
    } = proof;

    let mut census = Census::default();

    let rounds = sumcheck(zerocheck_proof, &mut census);

    point_evaluation(main_point_evaluation, rounds, &mut census);
    logup(main_logup_aux, &mut census);
    eval_batch(eval_proof, &mut census);

    for (proof, evaluation) in chiplet_zerocheck_proofs
        .iter()
        .zip(chiplet_point_evaluations)
    {
        let rounds = sumcheck(proof, &mut census);
        point_evaluation(evaluation, rounds, &mut census);
    }

    for aux in chiplet_logup_aux {
        logup(aux, &mut census);
    }

    if let Some(proof) = outer_proof {
        outer(proof, &mut census);
    }

    census
}

fn pad_budget<P: Program<F> + Sync>(program: &P, chiplet_num_vars: &[usize]) -> usize {
    let defs = program.chiplet_defs().unwrap();
    let statement =
        OuterStatement::for_tables(program, NUM_VARS, &defs, chiplet_num_vars, &config()).unwrap();

    statement.masked_scalars
}

fn level_budget<P: Program<F>>(program: &P) -> usize {
    let parts = TableParts::of(program);
    let main = TableShape::from_air(program, &parts.statics()).unwrap();

    let chiplets: usize = program
        .chiplet_defs()
        .unwrap()
        .iter()
        .map(|def| {
            TableShape::from_air(def, &def.statics())
                .unwrap()
                .product_levels
        })
        .sum();

    main.product_levels + chiplets
}

fn pool_polys<P: Program<F>>(program: &P, chiplet_num_vars: &[usize]) -> usize {
    let config = config();
    let defs = program.chiplet_defs().unwrap();

    let mut plans = Vec::with_capacity(defs.len() + 1);
    for def in &defs {
        let statics = def.statics();
        let shape = TableShape::from_air(def, &statics).unwrap();

        plans.push(table_plan(def, &statics, &shape, &config).unwrap());
    }

    let parts = TableParts::of(program);
    let statics = parts.statics();
    let shape = TableShape::from_air(program, &statics).unwrap();

    plans.push(table_plan(program, &statics, &shape, &config).unwrap());

    let heights: Vec<(&RingSwitchPlan, usize)> = plans
        .iter()
        .zip(chiplet_num_vars.iter().chain([&NUM_VARS]))
        .map(|(plan, &num_vars)| (plan, num_vars))
        .collect();

    FoldPool::new(&heights, &config)
        .unwrap()
        .layout()
        .polys()
        .len()
}

#[test]
fn every_scalar_of_bus_free_proof_is_accounted() {
    let num_rows = 1 << NUM_VARS;

    let mut q = vec![Bit::ONE; num_rows];
    q[num_rows - 1] = Bit::ZERO;

    let mut trace = ColumnTrace::new(NUM_VARS).unwrap();
    trace
        .add_column(vec![Block32::from(10u32); num_rows].into_trace_column())
        .unwrap();
    trace.add_column(TraceColumn::Bit(q)).unwrap();

    let instance = ProgramInstance::new(num_rows, vec![]);
    let witness = ProgramWitness::new(trace);
    let air = step_air(num_rows);

    let proof = prove(
        b"Census_Step",
        &air,
        &instance,
        &witness,
        &config(),
        [0x71u8; 32],
        None,
    )
    .unwrap();

    let mut vt = Transcript::<H>::new(b"Census_Step");
    assert_eq!(
        HekateVerifier::<F, H>::verify(
            &program_id(&air).unwrap(),
            &air,
            &instance,
            &proof,
            &mut vt,
            &config()
        ),
        Ok(())
    );

    let counted = census(&proof);

    assert_eq!(counted.padded, pad_budget(&air, &[]));
    assert_eq!(counted.running_claim, 2);
    assert_eq!(counted.level_claim, level_budget(&air));
    assert_eq!(
        counted.master_evals + counted.mask_masters,
        pool_polys(&air, &[])
    );
    assert_eq!(counted.mask_masters, 2);
    assert!(counted.padded > 0);
    assert!(counted.fold > 0);
    assert!(counted.outer > 0);
    assert!(counted.challenge_point > 0);
    assert!(counted.opened_bytes > 0);
}

#[test]
fn every_scalar_of_bus_proof_is_accounted() {
    let num_rows = 1 << NUM_VARS;
    let events = vec![
        MemoryEvent::write(0x1000, 0, 42),
        MemoryEvent::write(0x2000, 1, 99),
        MemoryEvent::read(0x1000, 2, 42),
        MemoryEvent::read(0x2000, 3, 99),
    ];

    let mut tb = TraceBuilder::new(&CpuMemColumns::build_layout(), NUM_VARS).unwrap();
    for (i, event) in events.iter().enumerate() {
        let addr = event.addr_bytes();
        let val = event.val_bytes();

        for j in 0..4 {
            tb.set_b32(CpuMemColumns::ADDR_B0 + j, i, Block32::from(addr[j] as u32))
                .unwrap();
            tb.set_b32(CpuMemColumns::VAL_B0 + j, i, Block32::from(val[j] as u32))
                .unwrap();
        }

        let is_write = match event.is_write {
            true => Bit::ONE,
            false => Bit::ZERO,
        };

        tb.set_bit(CpuMemColumns::IS_WRITE, i, is_write).unwrap();
        tb.set_bit(CpuMemColumns::SELECTOR, i, Bit::ONE).unwrap();
    }

    let air = ram_air(num_rows, events.len());
    let instance = ProgramInstance::new(num_rows, vec![]);
    let witness = ProgramWitness::new(tb.build())
        .with_chiplets(vec![generate_ram_trace(&events, num_rows).unwrap()]);

    let proof = prove(
        b"Census_Ram",
        &air,
        &instance,
        &witness,
        &config(),
        [0x72u8; 32],
        None,
    )
    .unwrap();

    let mut vt = Transcript::<H>::new(b"Census_Ram");
    assert_eq!(
        HekateVerifier::<F, H>::verify(
            &program_id(&air).unwrap(),
            &air,
            &instance,
            &proof,
            &mut vt,
            &config()
        ),
        Ok(())
    );

    let counted = census(&proof);
    let budget = pad_budget(&air, &[NUM_VARS]);

    assert_eq!(counted.padded, budget);
    assert_eq!(counted.running_claim, 3);
    assert_eq!(counted.level_claim, level_budget(&air));
    assert!(counted.padded > 0);
    assert!(counted.fold > 0);
    assert_eq!(
        counted.master_evals + counted.mask_masters,
        pool_polys(&air, &[NUM_VARS])
    );
    assert_eq!(counted.mask_masters, 2);
    assert!(counted.outer > 0);
    assert!(counted.challenge_point > 0);
    assert!(counted.opened_bytes > 0);

    let mut ghost_sum = proof.clone();
    ghost_sum.main_logup_aux.claimed_sums.push(F::ONE);

    let mut ghost_eval = proof.clone();
    ghost_eval.main_logup_aux.h_evals.push(F::ONE);

    assert_ne!(census(&ghost_sum).padded, budget);
    assert_ne!(census(&ghost_eval).padded, budget);
}

#[test]
fn every_scalar_of_virtually_packed_proof_is_accounted() {
    const CHIPLET_VARS: usize = 5;

    let chiplet_rows = 1 << CHIPLET_VARS;
    let num_rows = 1 << NUM_VARS;

    let state: [u64; 25] = core::array::from_fn(|i| 0x0706_0504_0302_0100u64 ^ (i as u64 + 1));
    let permuted = KeccakChiplet::ROUND_CONSTANTS
        .iter()
        .fold(state, |acc, &rc| KeccakWitness::keccak_f_round(acc, rc));

    let mut tb = TraceBuilder::new(&CpuKeccakColumns::build_layout(), NUM_VARS).unwrap();
    for (i, (input, output)) in state.iter().zip(&permuted).enumerate() {
        tb.set_b64(CpuKeccakColumns::LANES + i, 0, Block64::from(*input))
            .unwrap();
        tb.set_b64(CpuKeccakColumns::LANES + i, 1, Block64::from(*output))
            .unwrap();
    }

    tb.set_bit(CpuKeccakColumns::SELECTOR, 0, Bit::ONE).unwrap();
    tb.set_bit(CpuKeccakColumns::SELECTOR, 1, Bit::ONE).unwrap();

    let calls = [core::array::from_fn::<Block64, 25, _>(|i| {
        Block64::from(state[i])
    })];
    let chiplet = generate_keccak_trace(&calls, chiplet_rows).unwrap();

    let air = keccak_cpu_program(num_rows, chiplet_rows);
    let instance = ProgramInstance::new(num_rows, vec![]);
    let witness = ProgramWitness::new(tb.build()).with_chiplets(vec![chiplet]);

    let proof = prove(
        b"Census_Keccak",
        &air,
        &instance,
        &witness,
        &config(),
        [0x73u8; 32],
        None,
    )
    .unwrap();

    let mut vt = Transcript::<H>::new(b"Census_Keccak");
    assert_eq!(
        HekateVerifier::<F, H>::verify(
            &program_id(&air).unwrap(),
            &air,
            &instance,
            &proof,
            &mut vt,
            &config()
        ),
        Ok(())
    );

    let counted = census(&proof);

    assert_eq!(counted.padded, pad_budget(&air, &[CHIPLET_VARS]));
    assert_eq!(counted.running_claim, 3);
    assert_eq!(counted.level_claim, level_budget(&air));
    assert!(counted.level_claim > 0);
    assert!(counted.padded > 0);
    assert!(counted.fold > 0);
    assert_eq!(
        counted.master_evals + counted.mask_masters,
        pool_polys(&air, &[CHIPLET_VARS])
    );
    assert_eq!(counted.mask_masters, 2);
    assert!(counted.outer > 0);
    assert!(counted.challenge_point > 0);
    assert!(counted.opened_bytes > 0);
}
