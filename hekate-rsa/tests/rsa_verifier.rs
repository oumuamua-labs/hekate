// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

#[path = "common/rsa_keys.rs"]
mod rsa_keys;

use hekate_core::config::Config;
use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder};
use hekate_gadgets::chiplets::modmul::{ModmulCall, ModmulParams};
use hekate_math::{Bit, Block32, Block256, TowerField};
use hekate_program::circuit::{Circuit, CircuitProgram, Col, ColRange};
use hekate_program::{Air, FixedShape, ProgramInstance, ProgramWitness};
use hekate_rsa::verifier::{self, RSA_2048, RSA_3072, RSA_4096};
use hekate_rsa::{DIGEST_WORDS, RsaInput, RsaParams, RsaVerifier, encode_sha256};
use hekate_scribble::{MutationKind, ScribbleConfig, assert_all_caught_all_targets};
use hekate_sdk::preflight::TableId;
use hekate_sha2::sha256_words;
use hekate_testkit::cell::xor_b32;
use hekate_testkit::fault::Fault;
use hekate_testkit::verdict::{assert_rejected, assert_verifies};

use rsa_keys::{
    N_2048, N_2048_B, N_2048_E3, N_3072, N_4096, S_2048, S_2048_B, S_2048_E3, S_3072, S_4096,
};

type F = Block256;

struct Statement {
    program: CircuitProgram<F>,
    verifier: RsaVerifier,
    modulus: ColRange,
    digest: ColRange,
    active: Col,
    rows: usize,
}

fn statement(params: RsaParams, exponent: u64, signatures: usize) -> Statement {
    let verifier = RsaVerifier::new(params, exponent, signatures).unwrap();
    let rows = signatures.next_power_of_two().max(2);

    let mut cx = Circuit::<F>::new("RsaHost", rows).unwrap();

    let modulus = cx.columns(params.modmul.words, ColumnType::B32);
    let digest = cx.columns(DIGEST_WORDS, ColumnType::B32);
    let active = cx.column(ColumnType::Bit);

    cx.fix(
        active,
        FixedShape::Cadence {
            stride: 1,
            count: signatures,
            origin: 0,
            values: vec![F::ONE],
        },
    );

    let values: Vec<Col> = modulus.iter().chain(digest.iter()).collect();

    cx.call(&verifier::service(&params), &values, active)
        .unwrap();

    for row in 0..signatures {
        for &col in &values {
            cx.publish(col, row);
        }
    }

    let cs = cx.cs();
    let idle = cs.one() + cs.col(active.index());

    for &col in &values {
        cs.assert_zero_when(idle, cs.col(col.index()));
    }

    cx.attach_namespaced("rsa", verifier.defs().unwrap(), &[params.bus_id])
        .unwrap();

    Statement {
        program: cx.compile().unwrap(),
        verifier,
        modulus,
        digest,
        active,
        rows,
    }
}

fn message() -> Vec<u8> {
    (0..200u8).collect()
}

fn rsa2048(digest: &[u32; DIGEST_WORDS]) -> RsaInput<'_> {
    RsaInput {
        modulus: &N_2048,
        signature: &S_2048,
        digest,
    }
}

fn instance(st: &Statement, inputs: &[RsaInput<'_>]) -> ProgramInstance<F> {
    let public = inputs
        .iter()
        .flat_map(|input| input.modulus.iter().chain(input.digest))
        .map(|&word| F::from(u128::from(word)))
        .collect();

    ProgramInstance::new(st.rows, public)
}

fn host_trace(st: &Statement, inputs: &[RsaInput<'_>]) -> ColumnTrace {
    let num_vars = st.rows.trailing_zeros() as usize;
    let mut tb = TraceBuilder::new(st.program.column_layout(), num_vars).unwrap();

    for (row, input) in inputs.iter().enumerate() {
        let cols = st.modulus.iter().chain(st.digest.iter());
        let words = input.modulus.iter().chain(input.digest);

        for (col, &word) in cols.zip(words) {
            tb.set_b32(col.index(), row, Block32::from(word)).unwrap();
        }

        tb.set_bit(st.active.index(), row, Bit::ONE).unwrap();
    }

    tb.build()
}

fn witness(st: &Statement, host: &[RsaInput<'_>], tables: &[RsaInput<'_>]) -> ProgramWitness<F> {
    let traces = st.verifier.trace(tables).unwrap();

    ProgramWitness::new(host_trace(st, host)).with_chiplets(traces)
}

fn pow(params: &ModmulParams, modulus: &[u32], base: &[u32], exponent: u64) -> Vec<u32> {
    let product = |x: &[u32], y: &[u32]| {
        ModmulCall::new(params, x, y, modulus)
            .unwrap()
            .result()
            .to_vec()
    };

    let mut acc = base.to_vec();
    for bit in (0..u64::BITS - 1 - exponent.leading_zeros()).rev() {
        acc = product(&acc, &acc);

        if (exponent >> bit) & 1 == 1 {
            acc = product(&acc, base);
        }
    }

    acc
}

fn assert_proves(params: RsaParams, exponent: u64, inputs: &[RsaInput<'_>]) {
    let st = statement(params, exponent, inputs.len());
    let witness = witness(&st, inputs, inputs);

    assert_verifies(
        &st.program,
        (&instance(&st, inputs), &witness),
        &Config::dev(),
    );
}

fn assert_encoding_rejected(honest: &[RsaInput<'_>], forged: &[RsaInput<'_>]) {
    let st = statement(RSA_2048, 65537, honest.len());

    let fault = Fault {
        constraint_labels: &[(TableId::Chiplet(0), "pkcs1_encoding")],
        ..Fault::NONE
    };

    assert_rejected(
        &st.program,
        (&instance(&st, honest), &witness(&st, honest, honest)),
        (&instance(&st, forged), &witness(&st, forged, forged)),
        fault,
        &Config::dev(),
    );
}

#[test]
fn signatures_reproduce_encoding() {
    let digest = sha256_words(&message());
    let keys: [(RsaParams, u64, &[u32], &[u32]); 4] = [
        (RSA_2048, 65537, &N_2048, &S_2048),
        (RSA_2048, 3, &N_2048_E3, &S_2048_E3),
        (RSA_3072, 65537, &N_3072, &S_3072),
        (RSA_4096, 65537, &N_4096, &S_4096),
    ];

    for (params, exponent, modulus, signature) in keys {
        let mut em = vec![0u32; params.modmul.words];
        encode_sha256(&digest, &mut em).unwrap();

        assert_eq!(pow(&params.modmul, modulus, signature, exponent), em);
    }
}

#[test]
fn encoding_padding_matches_signature() {
    let mut em = [0u32; RSA_2048.modmul.words];
    let mut padding = [0u32; RSA_2048.modmul.words];

    encode_sha256(&sha256_words(&message()), &mut em).unwrap();
    encode_sha256(&[0; DIGEST_WORDS], &mut padding).unwrap();

    assert_eq!(em[RSA_2048.modmul.words - 1], 0x0001_ffff);
    assert_eq!(em[DIGEST_WORDS..], padding[DIGEST_WORDS..]);
}

#[test]
fn rsa2048_proof_verifies() {
    let digest = sha256_words(&message());
    assert_proves(RSA_2048, 65537, &[rsa2048(&digest)]);
}

#[test]
fn rsa2048_e3_proof_verifies() {
    let digest = sha256_words(&message());
    let input = RsaInput {
        modulus: &N_2048_E3,
        signature: &S_2048_E3,
        digest: &digest,
    };

    assert_proves(RSA_2048, 3, &[input]);
}

#[test]
fn rsa3072_proof_verifies() {
    let digest = sha256_words(&message());
    let input = RsaInput {
        modulus: &N_3072,
        signature: &S_3072,
        digest: &digest,
    };

    assert_proves(RSA_3072, 65537, &[input]);
}

#[test]
fn rsa4096_proof_verifies() {
    let digest = sha256_words(&message());
    let input = RsaInput {
        modulus: &N_4096,
        signature: &S_4096,
        digest: &digest,
    };

    assert_proves(RSA_4096, 65537, &[input]);
}

#[test]
fn two_signatures_verify() {
    let digest = sha256_words(&message());
    let reversed: Vec<u8> = message().into_iter().rev().collect();
    let second = sha256_words(&reversed);

    let inputs = [
        rsa2048(&digest),
        RsaInput {
            modulus: &N_2048_B,
            signature: &S_2048_B,
            digest: &second,
        },
    ];

    assert_proves(RSA_2048, 65537, &inputs);
}

#[test]
fn forged_signature_rejected() {
    let digest = sha256_words(&message());

    let mut signature = S_2048;
    signature[0] ^= 1;

    let honest = rsa2048(&digest);
    let forged = RsaInput {
        signature: &signature,
        ..honest
    };

    assert_encoding_rejected(&[honest], &[forged]);
}

#[test]
fn altered_message_rejected() {
    let digest = sha256_words(&message());

    let mut message = message();
    message[7] ^= 1;

    let altered = sha256_words(&message);

    assert_encoding_rejected(&[rsa2048(&digest)], &[rsa2048(&altered)]);
}

#[test]
fn forged_host_digest_rejected() {
    let digest = sha256_words(&message());

    let mut altered = digest;
    altered[0] ^= 1;

    let honest = [rsa2048(&digest)];
    let host = [rsa2048(&altered)];

    let st = statement(RSA_2048, 65537, honest.len());

    let fault = Fault {
        buses: &[RSA_2048.bus_id],
        ..Fault::NONE
    };

    assert_rejected(
        &st.program,
        (&instance(&st, &honest), &witness(&st, &honest, &honest)),
        (&instance(&st, &host), &witness(&st, &host, &honest)),
        fault,
        &Config::dev(),
    );
}

#[test]
fn forged_modulus_inverse_rejected() {
    let digest = sha256_words(&message());
    let inputs = [rsa2048(&digest)];

    let st = statement(RSA_2048, 65537, inputs.len());

    let mut traces = st.verifier.trace(&inputs).unwrap();
    let inverse = traces[0].columns.len() - 1;

    xor_b32(&mut traces[0], inverse, 0, 1);

    let forged = ProgramWitness::new(host_trace(&st, &inputs)).with_chiplets(traces);

    let fault = Fault {
        constraint_labels: &[(TableId::Chiplet(0), "modulus_nonzero")],
        ..Fault::NONE
    };

    assert_rejected(
        &st.program,
        (&instance(&st, &inputs), &witness(&st, &inputs, &inputs)),
        (&instance(&st, &inputs), &forged),
        fault,
        &Config::dev(),
    );
}

#[test]
fn invalid_parameters_rejected() {
    // 1 lies below 3 and the rest are even
    for exponent in [1, 2, 4, 65536] {
        assert!(RsaVerifier::new(RSA_2048, exponent, 1).is_err());
    }

    assert!(RsaVerifier::new(RSA_2048, 65537, 0).is_err());
}

#[test]
fn scribble_flip_selector_caught() {
    let digest = sha256_words(&message());
    let inputs = [rsa2048(&digest)];

    let st = statement(RSA_2048, 65537, inputs.len());

    assert_all_caught_all_targets(
        &st.program,
        &instance(&st, &inputs),
        &witness(&st, &inputs, &inputs),
        ScribbleConfig::default()
            .cases(48)
            .mutations([MutationKind::FlipSelector]),
    );
}

#[test]
fn scribble_caught() {
    let digest = sha256_words(&message());
    let inputs = [rsa2048(&digest)];

    let st = statement(RSA_2048, 65537, inputs.len());

    assert_all_caught_all_targets(
        &st.program,
        &instance(&st, &inputs),
        &witness(&st, &inputs, &inputs),
        ScribbleConfig::default().cases(48),
    );
}
