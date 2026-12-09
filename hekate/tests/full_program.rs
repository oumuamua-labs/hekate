// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use hekate::core::config::{CodeRate, Config};
use hekate::core::trace::{ColumnTrace, ColumnType, TraceColumn};
use hekate::crypto::DefaultHasher;
use hekate::crypto::transcript::Transcript;
use hekate::math::{Block256, TowerField};
use hekate_core::errors::Error;
use hekate_core::trace::{IntoTraceColumn, Trace};
use hekate_math::{Bit, Block32};
use hekate_program::circuit::{Circuit, CircuitProgram};
use hekate_program::digest::program_id;
use hekate_program::{FixedShape, ProgramInstance, ProgramWitness};
use hekate_prover_sys::prove;
use hekate_testkit::verdict::verify;
use hekate_verifier::HekateVerifier;
use hekate_verifier::prepared::{PreparedProgram, VerifierScratch};
use hekate_verifier::rejection::{Rejection, Table, ZerocheckStage};
use proptest::prelude::*;
use rand::{TryRngCore, rngs::OsRng};

type F = Block256;
type H = DefaultHasher;

const MAIN_SUMCHECK: Rejection = Rejection::Zerocheck {
    table: Table::Main,
    stage: ZerocheckStage::Sumcheck,
};

fn test_config() -> Config {
    Config {
        // Integration tests must be fast.
        // We keep security checks disabled here.
        num_queries: 8,
        min_security_bits: 0,
        ..Config::default()
    }
}

fn fib_program(num_rows: usize) -> CircuitProgram<F> {
    let mut cx = Circuit::<F>::new("Fib", num_rows).unwrap();

    let words = cx.columns(2, ColumnType::B32);
    let q = cx.column(ColumnType::Bit);

    let cs = cx.cs();

    let [a, b] = [cs.col(words.at(0).index()), cs.col(words.at(1).index())];
    let q_cell = cs.col(q.index());
    let [na, nb] = [cs.next(words.at(0).index()), cs.next(words.at(1).index())];

    cs.constrain(q_cell * (na + b));
    cs.constrain(q_cell * (nb + a + b));

    cx.fix(q, FixedShape::LastRow);
    cx.boundary(words.at(0), 0, F::ZERO);
    cx.boundary(words.at(1), 0, F::ONE);
    cx.publish(words.at(1), num_rows - 1);

    cx.compile().unwrap()
}

fn generate_fib_trace(num_vars: usize) -> ColumnTrace {
    let num_rows = 1 << num_vars;

    let mut a_col: Vec<Block32> = Vec::with_capacity(num_rows);
    let mut b_col: Vec<Block32> = Vec::with_capacity(num_rows);
    let mut sel_col: Vec<Bit> = Vec::with_capacity(num_rows);

    let mut a = Block32::ZERO;
    let mut b = Block32::ONE;

    for i in 0..num_rows {
        a_col.push(a);
        b_col.push(b);

        sel_col.push(if i == num_rows - 1 {
            Bit::ZERO
        } else {
            Bit::ONE
        });

        let tmp = a + b;
        a = b;
        b = tmp;
    }

    let mut trace = ColumnTrace::new(num_vars).unwrap();
    trace.add_column(a_col.into_trace_column()).unwrap();
    trace.add_column(b_col.into_trace_column()).unwrap();
    trace.add_column(TraceColumn::Bit(sel_col)).unwrap();

    trace
}

#[test]
fn air_fib_e2e() {
    // init_tracing();

    let num_vars = 8;
    let num_rows = 1 << num_vars;
    let seed = [0xAAu8; 32];

    let trace = generate_fib_trace(num_vars);
    let expected_pub = trace.get_element(1, num_rows - 1).unwrap().to_tower();
    let instance = ProgramInstance::new(num_rows, vec![expected_pub]);
    let witness = ProgramWitness::new(trace);

    let air = fib_program(num_rows);

    let config = test_config();

    let proof = prove(
        b"FibAir_E2E",
        &air,
        &instance,
        &witness,
        &config,
        seed,
        None,
    )
    .unwrap();

    let mut verifier_transcript = Transcript::<H>::new(b"FibAir_E2E");
    HekateVerifier::<F, H>::verify(
        &program_id(&air).unwrap(),
        &air,
        &instance,
        &proof,
        &mut verifier_transcript,
        &config,
    )
    .unwrap();
}

#[test]
fn transcript_binding_security_trace_root_changes_challenges() {
    // Security test: if the trace commitment root changes,
    // the prover/verifier transcript challenges MUST change.

    let num_vars = 5;
    let num_rows = 1 << num_vars;
    let seed = [0xAAu8; 32];

    let trace = generate_fib_trace(num_vars);
    let expected_pub = trace.get_element(1, num_rows - 1).unwrap().to_tower();
    let instance = ProgramInstance::new(num_rows, vec![expected_pub]);
    let witness = ProgramWitness::new(trace);

    let air = fib_program(num_rows);

    let config_a = Config {
        num_queries: 8,
        min_security_bits: 0,
        fold_arity_log: 1,
        early_stop_vars: 1,
        zero_knowledge: true,
        ..Config::default()
    };

    let config_b = Config {
        num_queries: 8,
        min_security_bits: 0,
        fold_arity_log: 1,
        early_stop_vars: 1,
        zero_knowledge: false,
        ..Config::default()
    };

    let proof_a = prove(
        b"BindingTest",
        &air,
        &instance,
        &witness,
        &config_a,
        seed,
        None,
    )
    .unwrap();

    let proof_b = prove(
        b"BindingTest",
        &air,
        &instance,
        &witness,
        &config_b,
        seed,
        None,
    )
    .unwrap();

    assert_ne!(
        proof_a.trace_root, proof_b.trace_root,
        "Sanity: different configs must yield different trace roots"
    );

    let honest = verify(&air, &instance, &config_a, &proof_a, b"BindingTest");
    assert_eq!(honest, Ok(()));

    let mut swapped = proof_a.clone();
    swapped.trace_root = proof_b.trace_root.clone();

    let outcome = verify(&air, &instance, &config_a, &swapped, b"BindingTest");

    assert_eq!(outcome, Err(MAIN_SUMCHECK));
}

#[test]
fn zk_air_happy_path() {
    // Scenario:
    // End-to-end Program proving
    // with blinding enabled.

    let num_vars = 8;
    let num_rows = 1 << num_vars;

    let trace = generate_fib_trace(num_vars);
    let expected_pub = trace.get_element(1, num_rows - 1).unwrap().to_tower();
    let instance = ProgramInstance::new(num_rows, vec![expected_pub]);
    let witness = ProgramWitness::new(trace);

    let air = fib_program(num_rows);

    let mut config = test_config();
    config.zero_knowledge = true;

    let mut blinding_seed = [0u8; 32];
    OsRng.try_fill_bytes(&mut blinding_seed).unwrap();

    let proof = prove(
        b"FibAir_ZK",
        &air,
        &instance,
        &witness,
        &config,
        blinding_seed,
        None,
    )
    .unwrap();

    let mut verifier_transcript = Transcript::<H>::new(b"FibAir_ZK");
    HekateVerifier::<F, H>::verify(
        &program_id(&air).unwrap(),
        &air,
        &instance,
        &proof,
        &mut verifier_transcript,
        &config,
    )
    .unwrap();
}

#[test]
fn prepared_verify_matches_verify_across_reuse() {
    let mut config = test_config();
    config.zero_knowledge = true;

    let mut scratch = VerifierScratch::<F>::new();

    for num_vars in [8, 10] {
        let num_rows = 1 << num_vars;
        let air = fib_program(num_rows);
        let id = program_id(&air).unwrap();
        let prepared = PreparedProgram::new(&air, &config).unwrap();

        assert_eq!(prepared.program_id(), &id);

        let trace = generate_fib_trace(num_vars);
        let expected_pub = trace.get_element(1, num_rows - 1).unwrap().to_tower();

        let honest = ProgramInstance::new(num_rows, vec![expected_pub]);
        let forged = ProgramInstance::new(num_rows, vec![expected_pub + F::ONE]);

        let proof = prove(
            b"FibAir_Prepared",
            &air,
            &honest,
            &ProgramWitness::new(trace),
            &config,
            [0x5A; 32],
            None,
        )
        .unwrap();

        let outcomes = [
            (&honest, Ok(())),
            (&forged, Err(MAIN_SUMCHECK)),
            (&honest, Ok(())),
        ];

        for (instance, expected) in outcomes {
            let fresh = HekateVerifier::<F, H>::verify(
                &id,
                &air,
                instance,
                &proof,
                &mut Transcript::<H>::new(b"FibAir_Prepared"),
                &config,
            )
            .map(|_| ());

            let reused = HekateVerifier::<F, H>::verify_prepared(
                &id,
                &prepared,
                instance,
                &proof,
                &mut Transcript::<H>::new(b"FibAir_Prepared"),
                &mut scratch,
            )
            .map(|_| ());

            assert_eq!(fresh, expected, "2^{num_vars}");
            assert_eq!(reused, expected, "2^{num_vars}");
        }
    }
}

#[test]
fn prepared_program_rejects_another_programs_id() {
    let config = test_config();
    let num_vars = 8;
    let num_rows = 1 << num_vars;

    let air = fib_program(num_rows);
    let other = fib_program(2 * num_rows);
    let other_id = program_id(&other).unwrap();

    let prepared = PreparedProgram::new(&air, &config).unwrap();

    assert_ne!(prepared.program_id(), &other_id);

    let trace = generate_fib_trace(num_vars);
    let expected_pub = trace.get_element(1, num_rows - 1).unwrap().to_tower();

    let instance = ProgramInstance::new(num_rows, vec![expected_pub]);

    let proof = prove(
        b"FibAir_OtherId",
        &air,
        &instance,
        &ProgramWitness::new(trace),
        &config,
        [0x3C; 32],
        None,
    )
    .unwrap();

    let outcome = HekateVerifier::<F, H>::verify_prepared(
        &other_id,
        &prepared,
        &instance,
        &proof,
        &mut Transcript::<H>::new(b"FibAir_OtherId"),
        &mut VerifierScratch::new(),
    );

    assert!(matches!(
        outcome,
        Err(Rejection::Program(Error::ProgramIdMismatch { .. }))
    ));
}

#[test]
fn verify_batch_rejects_exactly_forged_position() {
    let mut config = test_config();
    config.zero_knowledge = true;

    let num_vars = 8;
    let num_rows = 1 << num_vars;

    let air = fib_program(num_rows);
    let id = program_id(&air).unwrap();
    let prepared = PreparedProgram::new(&air, &config).unwrap();

    let trace = generate_fib_trace(num_vars);
    let expected_pub = trace.get_element(1, num_rows - 1).unwrap().to_tower();

    let honest = ProgramInstance::new(num_rows, vec![expected_pub]);
    let forged = ProgramInstance::new(num_rows, vec![expected_pub + F::ONE]);

    let proof = prove(
        b"FibAir_Batch",
        &air,
        &honest,
        &ProgramWitness::new(trace),
        &config,
        [0x77; 32],
        None,
    )
    .unwrap();

    for bad in 0..4 {
        let batch: Vec<_> = (0..4)
            .map(|i| match i == bad {
                true => (&forged, &proof),
                false => (&honest, &proof),
            })
            .collect();

        let results = HekateVerifier::<F, H>::verify_batch(&id, &prepared, b"FibAir_Batch", &batch);

        for (i, result) in results.iter().enumerate() {
            let expected = match i == bad {
                true => Err(MAIN_SUMCHECK),
                false => Ok(()),
            };

            assert_eq!(
                result.clone().map(|_| ()),
                expected,
                "forged at {bad}, item {i}"
            );
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn fuzz_air_completeness(
        num_vars in 4usize..=10,
        blinding_seed in any::<[u8; 32]>(),
        zero_knowledge in any::<bool>(),
    ) {
        let num_rows = 1usize << num_vars;

        let trace = generate_fib_trace(num_vars);
        let expected_pub = trace.get_element(1, num_rows - 1).unwrap().to_tower();
        let instance = ProgramInstance::new(num_rows, vec![expected_pub]);
        let witness = ProgramWitness::new(trace);

        let air = fib_program(num_rows);

        let config = Config {
            zero_knowledge,
            num_queries: 2,
            fold_arity_log: 1,
            early_stop_vars: 1,
            min_security_bits: 0,
            ..Config::default()
        };

        let proof = prove(
            b"FibAir_Fuzz",
            &air,
            &instance,
            &witness,
            &config,
            blinding_seed,
            None,
        )
        .unwrap();

        let mut verifier_transcript = Transcript::<H>::new(b"FibAir_Fuzz");
        let outcome = HekateVerifier::<F, H>::verify(
            &program_id(&air).unwrap(),
            &air,
            &instance,
            &proof,
            &mut verifier_transcript,
            &config,
        );

        prop_assert!(
            outcome.is_ok(),
            "Program verification failed for num_vars={}: {:?}",
            num_vars,
            outcome
        );
    }
}

#[test]
fn quarter_rate_proof_verifies_at_derived_count() {
    let num_vars = 12;
    let num_rows = 1 << num_vars;

    let trace = generate_fib_trace(num_vars);
    let expected_pub = trace.get_element(1, num_rows - 1).unwrap().to_tower();
    let instance = ProgramInstance::new(num_rows, vec![expected_pub]);
    let air = fib_program(num_rows);

    let quarter = Config::prod_at(CodeRate::Quarter);

    assert_eq!(quarter.num_queries, 130);

    let proof = prove(
        b"FibAir_Quarter",
        &air,
        &instance,
        &ProgramWitness::new(trace),
        &quarter,
        [0x4B; 32],
        None,
    )
    .unwrap();

    let verify = |config: &Config| {
        HekateVerifier::<F, H>::verify(
            &program_id(&air).unwrap(),
            &air,
            &instance,
            &proof,
            &mut Transcript::<H>::new(b"FibAir_Quarter"),
            config,
        )
        .map(|_| ())
    };

    assert_eq!(verify(&quarter), Ok(()));

    let half_rate = Config {
        code_rate: CodeRate::Half,
        min_security_bits: 0,
        ..quarter
    };

    for drifted in [Config::prod(), half_rate] {
        assert_eq!(verify(&drifted), Err(MAIN_SUMCHECK));
    }
}
