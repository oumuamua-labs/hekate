// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

#[path = "common/mod.rs"]
mod common;

use std::time::Instant;

use clap::Parser;
use hekate::crypto::DefaultHasher;
use hekate::crypto::transcript::Transcript;
use hekate::math::{Bit, Block256, TowerField};
use hekate_core::errors;
use hekate_core::trace::TraceBuilder;
use hekate_gadgets::chiplets::modmul::request::ModmulRequest;
use hekate_gadgets::chiplets::modmul::{ModmulCall, ModmulChiplet, PALLAS_P, PALLAS_P_MODULUS};
use hekate_program::circuit::{Circuit, CircuitProgram};
use hekate_program::define_columns;
use hekate_program::{Air, FixedShape, ProgramInstance, ProgramWitness};
use hekate_prover_sys::prove;
use hekate_sdk::preflight::preflight;
use rand::{Rng, TryRngCore, rngs::OsRng};
use zeroize::Zeroizing;

type F = Block256;
type H = DefaultHasher;

const LABEL: &str = "Pallas base-field multiplication";

define_columns! {
    HostColumns {
        ACTIVE: Bit,
    }
}

#[derive(Parser)]
struct Args {
    #[command(flatten)]
    run: common::RunArgs,

    /// Products to prove, each over fresh random operands.
    #[arg(long, default_value_t = 8192)]
    calls: usize,
}

struct Statement {
    program: CircuitProgram<F>,
    chiplet: ModmulChiplet,
    request: ModmulRequest,
    rows: usize,
}

impl Statement {
    fn new(calls: usize) -> errors::Result<Self> {
        let rows = calls.next_power_of_two().max(2);
        let chiplet = ModmulChiplet::new(PALLAS_P, calls)?;

        let mut cx = Circuit::<F>::new("ModmulPallas", rows)?;

        let cols = cx.schema(&HostColumns::build_layout());
        let request = ModmulRequest::declare(&mut cx, &PALLAS_P, HostColumns::NUM_COLUMNS);
        let active = cols.at(HostColumns::ACTIVE);

        cx.fix(
            active,
            FixedShape::Cadence {
                stride: 1,
                count: calls,
                origin: 0,
                values: vec![F::ONE],
            },
        );

        request.connect(&mut cx, active)?;

        cx.attach(chiplet.def()?);

        Ok(Self {
            program: cx.compile()?,
            chiplet,
            request,
            rows,
        })
    }

    fn witness(&self, calls: &[ModmulCall]) -> errors::Result<ProgramWitness<F>> {
        let num_vars = self.rows.trailing_zeros() as usize;

        let mut tb = TraceBuilder::new_secret(self.program.column_layout(), num_vars)?;

        for (row, call) in calls.iter().enumerate() {
            self.request.write(&mut tb, row, call)?;
            tb.set_bit(HostColumns::ACTIVE, row, Bit::ONE)?;
        }

        let chiplets = vec![self.chiplet.trace(calls)?];

        Ok(ProgramWitness::new(tb.build()).with_chiplets(chiplets))
    }
}

fn main() {
    let args = Args::parse();

    common::init(LABEL);

    let config = args.run.config();

    let mut blinding_seed = Zeroizing::new([0u8; 32]);
    OsRng.try_fill_bytes(&mut *blinding_seed).unwrap();

    let calls = common::phase("Operands", || products(args.calls).expect("operands"));

    let statement = common::phase("Statement build", || {
        Statement::new(args.calls).expect("statement build")
    });

    let program = &statement.program;

    println!(
        "Products: {} modulo the Pallas base prime, secret operands",
        args.calls
    );
    println!("Zero-knowledge: {}", config.zero_knowledge);
    println!(
        "Host table: 2^{} x {} columns",
        statement.rows.trailing_zeros(),
        program.num_columns()
    );

    let witness = common::phase("Trace Generation", || {
        statement.witness(&calls).expect("witness")
    });

    let instance = ProgramInstance::new(statement.rows, Vec::new());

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
            b"ModmulPallas",
            program,
            &instance,
            &witness,
            &config,
            *blinding_seed,
            None,
        )
        .expect("Prover failed")
    });

    let prove_us = prove_start.elapsed().as_secs_f64() * 1e6;

    println!(
        "{LABEL}: {:.0} ms prove, {:.1} µs per product",
        prove_us / 1e3,
        prove_us / args.calls as f64
    );

    common::proof_breakdown(&proof);

    let mut verifier_transcript = Transcript::<H>::new(b"ModmulPallas");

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

fn products(count: usize) -> errors::Result<Vec<ModmulCall>> {
    let mut rng = OsRng.unwrap_err();
    let mut x = Zeroizing::new([0u32; PALLAS_P.words]);
    let mut y = Zeroizing::new([0u32; PALLAS_P.words]);

    (0..count)
        .map(|_| {
            rng.fill(&mut x[..]);
            rng.fill(&mut y[..]);

            ModmulCall::new(&PALLAS_P, &x[..], &y[..], &PALLAS_P_MODULUS)
        })
        .collect()
}
