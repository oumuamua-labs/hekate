// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

#[path = "common/mod.rs"]
mod common;

#[path = "../../hekate-rsa/tests/common/rsa_keys.rs"]
mod rsa_keys;

use std::time::Instant;

use clap::{Parser, ValueEnum};
use hekate::crypto::DefaultHasher;
use hekate::crypto::transcript::Transcript;
use hekate::math::{Bit, Block32, Block256, TowerField};
use hekate_core::errors::{self, Error};
use hekate_core::trace::{ColumnType, TraceBuilder};
use hekate_program::circuit::{Circuit, CircuitProgram, Col};
use hekate_program::define_columns;
use hekate_program::{Air, FixedShape, ProgramInstance, ProgramWitness};
use hekate_prover_sys::prove;
use hekate_rsa::verifier::{self, RSA_2048, RSA_3072, RSA_4096};
use hekate_rsa::{RsaInput, RsaParams, RsaVerifier};
use hekate_sdk::preflight::preflight;
use hekate_sha2::{IV, STATE_WORDS, Sha256Call, Sha256Chiplet, Sha256Request, pad_message};
use rand::{TryRngCore, rngs::OsRng};
use zeroize::Zeroizing;

type F = Block256;
type H = DefaultHasher;

const SHA_ROWS: usize = 512;
const CPU_ROWS: usize = 512;

define_columns! {
    HostColumns {
        SHA_ACTIVE: Bit,
        SHA_CHAIN: Bit,
        VERIFY: Bit,
    }
}

#[derive(Clone, Copy, ValueEnum)]
enum Key {
    Rsa2048,
    Rsa2048E3,
    Rsa3072,
    Rsa4096,
}

#[derive(Parser)]
struct Args {
    #[command(flatten)]
    run: common::RunArgs,

    /// SHA-256 rounds one trace row computes.
    #[arg(long, default_value_t = 2)]
    rounds_per_row: usize,

    /// RSA key, with e = 3 for rsa2048-e3 and 65537 for the rest.
    #[arg(long, value_enum, default_value = "rsa2048")]
    key: Key,
}

struct Statement {
    program: CircuitProgram<F>,
    sha: Sha256Chiplet<F>,
    rsa: RsaVerifier,
    sha_block: Sha256Request,
    num_blocks: usize,
}

impl Statement {
    fn new(
        params: RsaParams,
        exponent: u64,
        num_blocks: usize,
        rounds_per_row: usize,
    ) -> errors::Result<Self> {
        let sha = Sha256Chiplet::<F>::new(SHA_ROWS, num_blocks, rounds_per_row)?;
        let rsa = RsaVerifier::new(params, exponent, 1)?;
        let verify_row = num_blocks - 1;

        let mut cx = Circuit::<F>::new("RsaPkcs1", CPU_ROWS)?;

        let cols = cx.schema(&HostColumns::build_layout());
        let modulus = cx.columns(params.modmul.words, ColumnType::B32);

        let sha_block =
            Sha256Request::declare(&mut cx, HostColumns::NUM_COLUMNS + params.modmul.words);

        let sha_active = cols.at(HostColumns::SHA_ACTIVE);
        let sha_chain = cols.at(HostColumns::SHA_CHAIN);
        let verify = cols.at(HostColumns::VERIFY);

        let prefix = |count: usize| FixedShape::Cadence {
            stride: 1,
            count,
            origin: 0,
            values: vec![F::ONE],
        };

        cx.fix(sha_active, prefix(num_blocks));
        cx.fix(sha_chain, prefix(num_blocks - 1));
        cx.fix(verify, FixedShape::Sparse(vec![(verify_row, F::ONE)]));

        sha_block.connect(&mut cx, sha_active)?;

        let request: Vec<Col> = modulus.iter().chain(sha_block.h_out_words.iter()).collect();

        cx.call(&verifier::service(&params), &request, verify)?;

        for (i, &iv) in IV.iter().enumerate() {
            cx.boundary(sha_block.h_in_words.at(i), 0, F::from(u128::from(iv)));
        }

        for col in modulus.iter() {
            cx.publish(col, verify_row);
        }

        let cs = cx.cs();
        let chain = cs.col(sha_chain.index());

        for i in 0..STATE_WORDS {
            let h_out = cs.col(sha_block.h_out_words.at(i).index());
            cs.assert_zero_when(chain, cs.next(sha_block.h_in_words.at(i).index()) + h_out);
        }

        let idle = cs.one() + cs.col(verify.index());

        for col in modulus.iter() {
            cs.assert_zero_when(idle, cs.col(col.index()));
        }

        cx.attach(sha.def()?);
        cx.attach_namespaced("rsa", rsa.defs()?, &[params.bus_id])?;

        Ok(Self {
            program: cx.compile()?,
            sha,
            rsa,
            sha_block,
            num_blocks,
        })
    }

    fn instance(&self, modulus: &[u32]) -> ProgramInstance<F> {
        let public = modulus
            .iter()
            .map(|&word| F::from(u128::from(word)))
            .collect();

        ProgramInstance::new(CPU_ROWS, public)
    }

    fn witness(
        &self,
        message: &[u8],
        modulus: &[u32],
        signature: &[u32],
    ) -> errors::Result<ProgramWitness<F>> {
        let blocks = pad_message(message);

        if blocks.len() != self.num_blocks {
            return Err(Error::Protocol {
                protocol: "rsa_pkcs1",
                message: "message does not pad to the declared block count",
            });
        }

        let mut calls = Zeroizing::new(Vec::with_capacity(self.num_blocks));
        let mut h = Zeroizing::new(IV);

        for block in blocks.iter() {
            let call = Sha256Call {
                h_in: *h,
                block: *block,
            };

            *h = call.h_out();

            calls.push(call);
        }

        let verify_row = self.num_blocks - 1;
        let num_vars = CPU_ROWS.trailing_zeros() as usize;

        let mut tb = TraceBuilder::new_secret(self.program.column_layout(), num_vars)?;

        for (row, call) in calls.iter().enumerate() {
            self.sha_block.write(&mut tb, row, call)?;
            tb.set_bit(HostColumns::SHA_ACTIVE, row, Bit::ONE)?;

            if row < verify_row {
                tb.set_bit(HostColumns::SHA_CHAIN, row, Bit::ONE)?;
            }
        }

        for (j, &word) in modulus.iter().enumerate() {
            tb.set_b32(
                HostColumns::NUM_COLUMNS + j,
                verify_row,
                Block32::from(word),
            )?;
        }

        tb.set_bit(HostColumns::VERIFY, verify_row, Bit::ONE)?;

        let input = RsaInput {
            modulus,
            signature,
            digest: &h,
        };

        let mut chiplets = vec![self.sha.trace(&calls)?];
        chiplets.extend(self.rsa.trace(&[input])?);

        Ok(ProgramWitness::new(tb.build()).with_chiplets(chiplets))
    }
}

fn main() {
    let args = Args::parse();

    let (params, exponent, modulus, signature): (RsaParams, u64, &[u32], &[u32]) = match args.key {
        Key::Rsa2048 => (RSA_2048, 65537, &rsa_keys::N_2048, &rsa_keys::S_2048),
        Key::Rsa2048E3 => (RSA_2048, 3, &rsa_keys::N_2048_E3, &rsa_keys::S_2048_E3),
        Key::Rsa3072 => (RSA_3072, 65537, &rsa_keys::N_3072, &rsa_keys::S_3072),
        Key::Rsa4096 => (RSA_4096, 65537, &rsa_keys::N_4096, &rsa_keys::S_4096),
    };

    let label = format!("RSA-{} PKCS#1 v1.5 + SHA-256", 32 * params.modmul.words);

    common::init(&label);

    let config = args.run.config();

    let mut blinding_seed = Zeroizing::new([0u8; 32]);
    OsRng.try_fill_bytes(&mut *blinding_seed).unwrap();

    let message: Zeroizing<Vec<u8>> = Zeroizing::new((0..200u8).collect());
    let num_blocks = pad_message(&message).len();
    let rounds_per_row = args.rounds_per_row;

    let statement = common::phase("Statement build", || {
        Statement::new(params, exponent, num_blocks, rounds_per_row).expect("statement build")
    });

    let program = &statement.program;

    println!(
        "Message: {} bytes ({} SHA-256 blocks, {} rounds per row)",
        message.len(),
        num_blocks,
        rounds_per_row
    );
    println!("Public exponent: {exponent}");
    println!("Zero-knowledge: {}", config.zero_knowledge);
    println!(
        "Host table: 2^{} x {} columns, {} public inputs",
        CPU_ROWS.trailing_zeros(),
        program.num_columns(),
        params.modmul.words
    );

    let witness = common::phase("Trace Generation", || {
        statement
            .witness(&message, modulus, signature)
            .expect("witness")
    });

    let instance = statement.instance(modulus);

    let report = common::phase("Preflight", || {
        preflight(program, &instance, &witness).expect("preflight")
    });

    assert!(
        report.is_clean(),
        "preflight dirty: {} constraint, {} boundary violations",
        report.constraint_violations.len(),
        report.boundary_violations.len()
    );

    let prove_start = Instant::now();
    let proof = common::phase("Proving", || {
        prove(
            b"RsaPkcs1",
            program,
            &instance,
            &witness,
            &config,
            *blinding_seed,
            None,
        )
        .expect("Prover failed")
    });

    println!(
        "{label}: {:.0} ms prove",
        prove_start.elapsed().as_secs_f64() * 1e3
    );

    common::proof_breakdown(&proof);

    let mut verifier_transcript = Transcript::<H>::new(b"RsaPkcs1");

    let pinned_id = args.run.audited_id::<F, _>(program);
    let outcome = common::phase_with_mem("Verifying", || {
        common::verify(
            &pinned_id,
            program,
            &instance,
            &witness,
            &proof,
            &mut verifier_transcript,
            &config,
        )
    });

    common::result(outcome);
}
