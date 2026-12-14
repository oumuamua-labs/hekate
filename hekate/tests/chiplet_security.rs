// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Adversarial security tests for the independent chiplet pipeline.
//!
//! Exercises forgery vectors specific to chiplet isolation,
//! transcript binding, and evaluation argument integrity.

use hekate::core::config::{Config, MAX_TABLE_VARS};
use hekate::core::trace::{ColumnTrace, TraceColumn};
use hekate::crypto::transcript::Transcript;
use hekate::crypto::{DefaultHasher, Digest, Hasher};
use hekate::math::{Block256, TowerField};
use hekate_core::errors::Error;
use hekate_core::trace::IntoTraceColumn;
use hekate_gadgets::{CpuFetchColumns, Instruction, RomChiplet, generate_rom_trace};
use hekate_math::{Bit, Block32};
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram};
use hekate_program::digest::program_id;
use hekate_program::{FixedShape, ProgramInstance, ProgramWitness};
use hekate_prover_sys::prove;
use hekate_testkit::verdict::verify;
use hekate_verifier::HekateVerifier;
use hekate_verifier::rejection::{
    FoldStage, OuterStage, PoolStage, Rejection, Table, ZerocheckStage,
};

type F = Block256;
type H = DefaultHasher;

// ==========================================================
// Minimal independent-chiplet AIR for security tests.
// CPU has 6 columns (CpuFetchColumns).
// ROM is an independent chiplet via chiplet_defs().
// ==========================================================

fn chiplet_test_air(num_rows: usize) -> CircuitProgram<F> {
    let mut cx = Circuit::<F>::new("ChipletTest", num_rows).unwrap();
    let cpu = cx.schema(&CpuFetchColumns::build_layout());

    cx.fix(
        cpu.at(CpuFetchColumns::SELECTOR),
        FixedShape::Cadence {
            stride: 1,
            count: num_rows,
            origin: 0,
            values: vec![F::ONE],
        },
    );

    cx.bus(RomChiplet::BUS_ID, RomChiplet::cpu_linking_spec());

    cx.attach(ChipletDef::from_air(&RomChiplet::new(num_rows, num_rows)).unwrap());

    cx.compile().unwrap()
}

// ==========================================================
// Helpers
// ==========================================================

fn build_test_system(
    num_vars: usize,
) -> (
    CircuitProgram<F>,
    ProgramInstance<F>,
    ProgramWitness<F, ColumnTrace>,
    Config,
) {
    let num_rows = 1 << num_vars;

    let instructions: Vec<Instruction> = (0..num_rows)
        .map(|i| Instruction::new(i as u32, 1, [0, 0, 0]))
        .collect();

    // CPU trace
    let mut cpu_trace = ColumnTrace::new(num_vars).unwrap();
    let mut pc_cols: Vec<Vec<Block32>> = (0..4).map(|_| Vec::with_capacity(num_rows)).collect();
    let mut op_col = Vec::with_capacity(num_rows);
    let mut arg_cols: Vec<Vec<Block32>> = (0..3).map(|_| Vec::with_capacity(num_rows)).collect();
    let mut sel_col = Vec::with_capacity(num_rows);

    for instr in &instructions {
        let bytes = instr.pc_bytes();
        for b in 0..4 {
            pc_cols[b].push(Block32::from(bytes[b] as u32));
        }

        op_col.push(Block32::from(instr.opcode as u32));

        let args = instr.args();
        for a in 0..3 {
            arg_cols[a].push(Block32::from(args[a] as u32));
        }

        sel_col.push(Bit::ONE);
    }

    for col in pc_cols {
        cpu_trace.add_column(col.into_trace_column()).unwrap();
    }

    cpu_trace.add_column(op_col.into_trace_column()).unwrap();

    for col in arg_cols {
        cpu_trace.add_column(col.into_trace_column()).unwrap();
    }

    cpu_trace.add_column(TraceColumn::Bit(sel_col)).unwrap();

    // ROM chiplet trace
    let rom_trace = generate_rom_trace(&instructions, num_rows).unwrap();

    let air = chiplet_test_air(num_rows);
    let instance = ProgramInstance::new(num_rows, vec![]);
    let witness = ProgramWitness::new(cpu_trace).with_chiplets(vec![rom_trace]);

    let config = Config {
        num_queries: 4,
        min_security_bits: 0,
        zero_knowledge: true,
        fold_arity_log: 1,
        early_stop_vars: 1,
        ..Config::default()
    };

    (air, instance, witness, config)
}

fn prove_and_verify(
    air: &CircuitProgram<F>,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F, ColumnTrace>,
    config: &Config,
) -> (hekate_core::proofs::InnerProof<F>, Result<(), Rejection>) {
    let seed = [0xBBu8; 32];
    let proof = prove(
        b"ChipletSecurity",
        air,
        instance,
        witness,
        config,
        seed,
        None,
    )
    .expect("proving failed");

    let mut vt = Transcript::<H>::new(b"ChipletSecurity");
    let pinned_id = program_id(air).unwrap();

    let baseline =
        HekateVerifier::<F, H>::verify(&pinned_id, air, instance, &proof, &mut vt, config)
            .map(|_| ());

    (proof, baseline)
}

// ==========================================================
// EXPLOIT: Extra chiplet heights in proof
//
// A malicious prover adds extra chiplet_rows
// that don't correspond to any chiplet_defs().
// The verifier must reject this immediately.
// ==========================================================

#[test]
fn extra_chiplet_rows_rejected() {
    let (air, instance, witness, config) = build_test_system(6);
    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);
    assert_eq!(baseline, Ok(()));

    // ATTACK:
    // Duplicate the first chiplet height
    let extra_rows = proof.chiplet_rows[0];
    proof.chiplet_rows.push(extra_rows);

    let mut vt = Transcript::<H>::new(b"ChipletSecurity");
    let pinned_id = program_id(&air).unwrap();

    let result =
        HekateVerifier::<F, H>::verify(&pinned_id, &air, &instance, &proof, &mut vt, &config);

    assert_eq!(
        result,
        Err(Rejection::Malformed(Error::Protocol {
            protocol: "verifier",
            message: "chiplet height count mismatch",
        }))
    );
}

// ==========================================================
// EXPLOIT: Missing chiplet heights in proof
//
// A malicious prover strips chiplet_rows
// to bypass chiplet ZeroCheck verification.
// ==========================================================

#[test]
fn missing_chiplet_rows_rejected() {
    let (air, instance, witness, config) = build_test_system(6);
    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);
    assert_eq!(baseline, Ok(()));

    // ATTACK:
    // Remove all chiplet heights
    proof.chiplet_rows.clear();

    let mut vt = Transcript::<H>::new(b"ChipletSecurity");
    let pinned_id = program_id(&air).unwrap();

    let result =
        HekateVerifier::<F, H>::verify(&pinned_id, &air, &instance, &proof, &mut vt, &config);

    assert_eq!(
        result,
        Err(Rejection::Malformed(Error::Protocol {
            protocol: "verifier",
            message: "chiplet height count mismatch",
        }))
    );
}

// ==========================================================
// EXPLOIT: Corrupted chiplet evaluation values
//
// A malicious prover modifies the root over
// every table's claimed evaluation values.
// ==========================================================

#[test]
fn chiplet_claims_root_corruption_rejected() {
    let (air, instance, witness, config) = build_test_system(6);
    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);
    assert_eq!(baseline, Ok(()));

    // ATTACK:
    // Corrupt the root over every table's claimed evaluations.
    proof.outer.as_mut().unwrap().claims_root[0] ^= 1;

    let outcome = verify(&air, &instance, &config, &proof, b"ChipletSecurity");

    assert_eq!(outcome, Err(Rejection::PoolEval(PoolStage::Sumcheck)));
}

// ==========================================================
// EXPLOIT: Swap the pool root
//
// A malicious prover replaces the pool's Merkle
// root with an all-zero root. This desynchronizes the
// Fiat-Shamir transcript (because the root is absorbed
// into the transcript before challenges are drawn).
// ==========================================================

#[test]
fn pool_root_swap_rejected() {
    let (air, instance, witness, config) = build_test_system(6);
    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);
    assert_eq!(baseline, Ok(()));

    // ATTACK:
    // Replace the pool root with zeros
    proof.trace_root = vec![0u8; <<DefaultHasher as Hasher>::Digest as Digest>::BYTES];

    let outcome = verify(&air, &instance, &config, &proof, b"ChipletSecurity");

    assert_eq!(
        outcome,
        Err(Rejection::Zerocheck {
            table: Table::Chiplet(0),
            stage: ZerocheckStage::Sumcheck,
        })
    );
}

// ==========================================================
// EXPLOIT: Stray chiplet claimed values
//
// A malicious prover ships an entry in the
// chiplet's combined evaluation vector, which zero
// knowledge keeps empty. The
// verifier must reject with an error, not panic.
// ==========================================================

#[test]
fn chiplet_stray_eval_values_rejected() {
    let (air, instance, witness, config) = build_test_system(6);
    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);
    assert_eq!(baseline, Ok(()));

    // ATTACK:
    // Ship chiplet's combined trace values as
    // 1 entry; under zero knowledge they travel
    // in the claims oracle and the vector is empty.
    proof.chiplet_point_evaluations[0].1.push(F::ONE);

    let mut vt = Transcript::<H>::new(b"ChipletSecurity");
    let pinned_id = program_id(&air).unwrap();

    let result =
        HekateVerifier::<F, H>::verify(&pinned_id, &air, &instance, &proof, &mut vt, &config);

    assert_eq!(
        result,
        Err(Rejection::Malformed(Error::Protocol {
            protocol: "verifier",
            message: "zero-knowledge proof carries evals outside the claims oracle",
        }))
    );
}

// ==========================================================
// EXPLOIT: Truncated chiplet claimed values, raw mode
//
// A malicious prover drops the last entry of
// the chiplet's combined evaluation vector. The
// verifier must reject with an error, not panic.
// ==========================================================

#[test]
fn chiplet_short_eval_values_rejected_in_raw_mode() {
    let (air, instance, witness, config) = build_test_system(6);

    let config = Config {
        zero_knowledge: false,
        ..config
    };

    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);
    assert_eq!(baseline, Ok(()));

    // ATTACK:
    // Drop the last of the chiplet's combined trace values.
    proof.chiplet_point_evaluations[0].1.pop();

    let outcome = verify(&air, &instance, &config, &proof, b"ChipletSecurity");

    assert_eq!(
        outcome,
        Err(Rejection::Malformed(Error::Protocol {
            protocol: "verifier",
            message: "combined trace values length mismatch with physical trace",
        }))
    );
}

// ==========================================================
// EXPLOIT: Forge chiplet LogUp claimed_sum
//
// A malicious prover modifies the chiplet's LogUp
// claimed_sum so the paired (main, chiplet) endpoints
// no longer cancel.
// ==========================================================

#[test]
fn chiplet_logup_sum_mismatch() {
    let (air, instance, witness, config) = build_test_system(6);
    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);
    assert_eq!(baseline, Ok(()));

    assert_eq!(proof.chiplet_logup_aux.len(), 1);
    assert!(!proof.chiplet_logup_aux[0].claimed_sums.is_empty());

    // ATTACK:
    // Corrupt the chiplet's claimed_sum
    // so the bus no longer cancels.
    proof.chiplet_logup_aux[0].claimed_sums[0] += F::ONE;

    let outcome = verify(&air, &instance, &config, &proof, b"ChipletSecurity");

    assert_eq!(
        outcome,
        Err(Rejection::Zerocheck {
            table: Table::Chiplet(0),
            stage: ZerocheckStage::Sumcheck,
        })
    );
}

// ==========================================================
// EXPLOIT: Unmatched main-trace bus_id
//
// A program declares a main-trace bus endpoint
// ("phantom_bus") that no chiplet or gadget supplies.
// ==========================================================

/// AIR with an extra phantom bus_id that
/// no chiplet provides.
fn phantom_bus_air(num_rows: usize) -> CircuitProgram<F> {
    let mut cx = Circuit::<F>::new("PhantomBus", num_rows).unwrap();
    let cpu = cx.schema(&CpuFetchColumns::build_layout());

    cx.fix(
        cpu.at(CpuFetchColumns::SELECTOR),
        FixedShape::Cadence {
            stride: 1,
            count: num_rows,
            origin: 0,
            values: vec![F::ONE],
        },
    );

    cx.bus(RomChiplet::BUS_ID, RomChiplet::cpu_linking_spec());

    // Phantom bus:
    // no chiplet supplies this.
    cx.bus("phantom_bus", RomChiplet::cpu_linking_spec());

    cx.attach(ChipletDef::from_air(&RomChiplet::new(num_rows, num_rows)).unwrap());

    cx.compile().unwrap()
}

#[test]
fn unmatched_main_bus_rejected() {
    let (air, instance, witness, config) = build_test_system(6);
    let (_, baseline) = prove_and_verify(&air, &instance, &witness, &config);

    assert_eq!(baseline, Ok(()));

    let phantom_air = phantom_bus_air(instance.num_rows());

    for zero_knowledge in [false, true] {
        let config = Config {
            zero_knowledge,
            ..config.clone()
        };

        let proof = prove(
            b"ChipletSecurity",
            &phantom_air,
            &instance,
            &witness,
            &config,
            [0xBBu8; 32],
            None,
        )
        .expect("phantom prove");

        // The verifier must reject: "phantom_bus" has no chiplet/gadget counterpart
        let outcome = verify(&phantom_air, &instance, &config, &proof, b"ChipletSecurity");

        let expected = match zero_knowledge {
            false => Rejection::BusSum,
            true => Rejection::Outer(OuterStage::Linear),
        };

        assert_eq!(outcome, Err(expected), "zero_knowledge={zero_knowledge}");
    }
}

// =====================================================
// Chiplet sumcheck round-poly degree is strict
// =====================================================

#[test]
fn chiplet_sumcheck_degree_inflation_rejected() {
    let (air, instance, witness, config) = build_test_system(6);
    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);

    assert_eq!(baseline, Ok(()));

    let pad = proof.chiplet_zerocheck_proofs[0].round_polys[0].evals[0];
    proof.chiplet_zerocheck_proofs[0].round_polys[0]
        .evals
        .push(pad);

    let mut vt = Transcript::<H>::new(b"ChipletSecurity");
    let pinned_id = program_id(&air).unwrap();

    let result =
        HekateVerifier::<F, H>::verify(&pinned_id, &air, &instance, &proof, &mut vt, &config);

    assert_eq!(
        result,
        Err(Rejection::Zerocheck {
            table: Table::Chiplet(0),
            stage: ZerocheckStage::Degree,
        })
    );
}

// =====================================================
// chiplet_rows[i]
// must be non-zero power of two.
// =====================================================

#[test]
fn chiplet_rows_non_power_of_two_rejected() {
    let (air, instance, witness, config) = build_test_system(6);
    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);

    assert_eq!(baseline, Ok(()));

    proof.chiplet_rows[0] = 5;

    let mut vt = Transcript::<H>::new(b"ChipletSecurity");
    let pinned_id = program_id(&air).unwrap();

    let result =
        HekateVerifier::<F, H>::verify(&pinned_id, &air, &instance, &proof, &mut vt, &config);

    assert_eq!(
        result,
        Err(Rejection::Malformed(Error::Protocol {
            protocol: "verifier",
            message: "chiplet_rows[c] must be a non-zero power of two",
        }))
    );
}

#[test]
fn chiplet_rows_zero_rejected() {
    let (air, instance, witness, config) = build_test_system(6);
    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);

    assert_eq!(baseline, Ok(()));

    proof.chiplet_rows[0] = 0;

    let mut vt = Transcript::<H>::new(b"ChipletSecurity");
    let pinned_id = program_id(&air).unwrap();

    let result =
        HekateVerifier::<F, H>::verify(&pinned_id, &air, &instance, &proof, &mut vt, &config);

    assert_eq!(
        result,
        Err(Rejection::Malformed(Error::Protocol {
            protocol: "verifier",
            message: "chiplet_rows[c] must be a non-zero power of two",
        }))
    );
}

// ==========================================================
// EXPLOIT: Tamper one table's part of a pool leaf
//
// A pool leaf hashes every table's part. One flipped
// byte in the first or the last member's part, of the
// trace tree or the `h` tree, must fail the Merkle check.
// ==========================================================

#[test]
fn tampered_leaf_part_rejected_at_merkle_check() {
    let (air, instance, witness, config) = build_test_system(6);
    let (proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);

    assert_eq!(baseline, Ok(()));

    let pinned_id = program_id(&air).unwrap();

    for h_tree in [false, true] {
        for chiplet_part in [true, false] {
            let mut forged = proof.clone();

            let leaves = &mut forged.eval_proof.openings[usize::from(h_tree)].leaves;
            let byte = match chiplet_part {
                true => 0,
                false => leaves.len() - 1,
            };

            leaves[byte] ^= 1;

            let mut vt = Transcript::<H>::new(b"ChipletSecurity");
            let result = HekateVerifier::<F, H>::verify(
                &pinned_id, &air, &instance, &forged, &mut vt, &config,
            );

            assert_eq!(
                result,
                Err(Rejection::Fold(FoldStage::Multiproof)),
                "h_tree {h_tree}, chiplet_part {chiplet_part}"
            );
        }
    }
}

#[test]
fn chiplet_rows_above_height_bound_rejected() {
    let (air, instance, witness, config) = build_test_system(6);
    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);

    assert_eq!(baseline, Ok(()));

    proof.chiplet_rows[0] = 1 << (MAX_TABLE_VARS + 1);

    let mut vt = Transcript::<H>::new(b"ChipletSecurity");
    let pinned_id = program_id(&air).unwrap();

    let result =
        HekateVerifier::<F, H>::verify(&pinned_id, &air, &instance, &proof, &mut vt, &config);

    assert_eq!(
        result,
        Err(Rejection::Malformed(Error::Protocol {
            protocol: "verifier",
            message: "chiplet_rows[c] exceeds the table height bound",
        }))
    );
}

#[test]
fn main_rows_above_height_bound_rejected() {
    let (air, instance, witness, config) = build_test_system(6);
    let (proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);

    assert_eq!(baseline, Ok(()));

    let tall = ProgramInstance::new(1 << (MAX_TABLE_VARS + 1), vec![]);

    let mut vt = Transcript::<H>::new(b"ChipletSecurity");
    let pinned_id = program_id(&air).unwrap();

    let result = HekateVerifier::<F, H>::verify(&pinned_id, &air, &tall, &proof, &mut vt, &config);

    assert_eq!(
        result,
        Err(Rejection::Malformed(Error::Protocol {
            protocol: "verifier",
            message: "num_rows exceeds the table height bound",
        }))
    );
}

#[test]
fn height_spread_rejected_at_chiplet_zerocheck() {
    let (air, instance, witness, config) = build_test_system(6);
    let (mut proof, baseline) = prove_and_verify(&air, &instance, &witness, &config);

    assert_eq!(baseline, Ok(()));

    proof.chiplet_rows[0] = 1 << 8;

    let mut vt = Transcript::<H>::new(b"ChipletSecurity");
    let pinned_id = program_id(&air).unwrap();

    let result =
        HekateVerifier::<F, H>::verify(&pinned_id, &air, &instance, &proof, &mut vt, &config);

    assert_eq!(
        result,
        Err(Rejection::Zerocheck {
            table: Table::Chiplet(0),
            stage: ZerocheckStage::Rounds,
        })
    );
}
