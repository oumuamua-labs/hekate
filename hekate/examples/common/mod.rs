// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use hekate_core::config::{CodeRate, Config};
use hekate_core::proofs::InnerProof;
use hekate_core::trace::{Trace, TraceCompatibleField};
use hekate_crypto::merkle::MerkleArity;
use hekate_crypto::transcript::Transcript;
use hekate_crypto::{Digest, Hasher};
use hekate_math::{BinaryFieldExtras, HardwareField, PackableField, TowerField};
use hekate_program::digest::{ProgramId, program_id, program_id_hex};
use hekate_program::{Program, ProgramInstance, ProgramWitness};
use hekate_verifier::prepared::{Heights, PreparedProgram, VerifierScratch};
use hekate_verifier::rejection::Rejection;
use hekate_verifier::{HekateVerifier, Verified};
use std::time::Instant;
use tracing_subscriber::EnvFilter;
use tracing_subscriber::fmt::format::FmtSpan;

#[cfg(feature = "dhat-heap")]
#[global_allocator]
static ALLOC: dhat::Alloc = dhat::Alloc;

#[derive(clap::Parser)]
pub struct RunArgs {
    /// Code rate of the pool commitment: 1/2, 1/4 or 1/8.
    #[arg(long, default_value = "1/2", value_parser = parse_rate)]
    rate: CodeRate,

    /// Prove in the clear instead of in zero knowledge.
    #[arg(long)]
    no_zk: bool,

    /// Commit pins and rank clocks in the fixed tree, in the clear.
    #[arg(long, requires = "no_zk")]
    fixed_tree: bool,

    /// Children per Merkle node: 2, or 4 in the clear.
    #[arg(long, default_value = "2", value_parser = parse_arity, requires_if("4", "no_zk"))]
    merkle_arity: MerkleArity,

    /// The audited program_id a deployment pins, in lowercase hex.
    /// Unset, the run derives its own and the verifier's drift check cannot fire.
    #[arg(long, value_parser = parse_id)]
    program_id: Option<ProgramId>,
}

impl RunArgs {
    /// The `Config` this run proves and verifies under.
    pub fn config(&self) -> Config {
        Config {
            zero_knowledge: !self.no_zk,
            merkle_arity: self.merkle_arity,
            fixed_tree: self.fixed_tree,
            ..Config::prod_at(self.rate)
        }
    }

    /// The `program_id` the verifier pins this run to.
    pub fn audited_id<F: TowerField, P: Program<F>>(&self, program: &P) -> ProgramId {
        match self.program_id {
            Some(pinned) => pinned,
            None => {
                println!(
                    "program_id: {}",
                    program_id_hex(program).expect("program_id_hex")
                );

                program_id(program).expect("program_id")
            }
        }
    }
}

pub fn init(name: &str) {
    let _ = tracing_subscriber::fmt()
        .with_env_filter(
            EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new("debug")),
        )
        .with_span_events(FmtSpan::CLOSE)
        .try_init();

    hekate_prover_sys::init_tracing();

    println!("==================================================");
    println!("Hekate: {}", name);
}

pub fn phase<T>(label: &str, f: impl FnOnce() -> T) -> T {
    println!("\n-> {}...\n", label);

    let start = Instant::now();
    let result = f();

    println!("\n-> {} done in {:.2?}\n", label, start.elapsed());

    result
}

/// Times a labelled phase; under `dhat-heap` also
/// reports its isolated heap footprint. The dhat
/// profiler is a per-run singleton, wrap exactly one phase.
pub fn phase_with_mem<T>(label: &str, f: impl FnOnce() -> T) -> T {
    #[cfg(feature = "dhat-heap")]
    {
        let _profiler = dhat::Profiler::builder().testing().build();
        let start = dhat::HeapStats::get();

        println!("\n-> {}...\n", label);

        let t = Instant::now();
        let result = f();
        let elapsed = t.elapsed();

        let end = dhat::HeapStats::get();

        println!("\n-> {} done in {:.2?}\n", label, elapsed);

        report_phase_mem(label, &start, &end);

        result
    }

    #[cfg(not(feature = "dhat-heap"))]
    {
        phase(label, f)
    }
}

#[cfg(feature = "dhat-heap")]
fn report_phase_mem(label: &str, start: &dhat::HeapStats, end: &dhat::HeapStats) {
    println!("--------------------------------------------------");
    println!("  {} MEMORY (dhat, this phase only)", label);
    println!("--------------------------------------------------");
    println!(
        "  Peak live heap:   {:>10.2} KB",
        end.max_bytes as f64 / 1024.0
    );
    println!(
        "  Total allocated:  {:>10.2} KB",
        (end.total_bytes - start.total_bytes) as f64 / 1024.0
    );
    println!(
        "  Alloc count:      {:>10}",
        end.total_blocks - start.total_blocks
    );
    println!(
        "  Live at end:      {:>10.2} KB",
        end.curr_bytes as f64 / 1024.0
    );
    println!("--------------------------------------------------");
}

pub fn proof_breakdown<F: TowerField>(proof: &InnerProof<F>) {
    println!("--------------------------------------------------");
    print!("{}", hekate_sdk::proof_sizes(proof));
    println!("--------------------------------------------------");
}

pub fn result(outcome: Result<Verified, Rejection>) {
    println!("==================================================");

    match outcome {
        Ok(_) => println!("SUCCESS"),
        Err(rejection) => {
            println!("FAILURE: {rejection}");
            std::process::exit(1);
        }
    }
}

/// Verifies `proof` under `config`; under the fixed tree against
/// the key of the heights `witness` holds, derived in this call.
pub fn verify<F, H, P>(
    program_id: &ProgramId,
    program: &P,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F>,
    proof: &InnerProof<F>,
    transcript: &mut Transcript<H>,
    config: &Config,
) -> Result<Verified, Rejection>
where
    F: HardwareField + PackableField + TraceCompatibleField + BinaryFieldExtras + From<u128>,
    H: Hasher,
    P: Program<F> + Sync,
{
    match config.fixed_tree {
        false => {
            HekateVerifier::<F, H>::verify(program_id, program, instance, proof, transcript, config)
        }
        true => {
            let shape = Heights {
                main_rows: instance.num_rows(),
                chiplet_rows: witness
                    .chiplet_traces
                    .iter()
                    .map(|trace| 1 << trace.num_vars())
                    .collect(),
            };

            let prepared = PreparedProgram::keyed::<P, H>(program, config, &[shape])
                .map_err(Rejection::Program)?;

            HekateVerifier::<F, H>::verify_prepared(
                program_id,
                &prepared,
                instance,
                proof,
                transcript,
                &mut VerifierScratch::new(),
            )
        }
    }
}

fn parse_rate(s: &str) -> Result<CodeRate, String> {
    match s {
        "1/2" => Ok(CodeRate::Half),
        "1/4" => Ok(CodeRate::Quarter),
        "1/8" => Ok(CodeRate::Eighth),
        _ => Err(format!("expected 1/2, 1/4 or 1/8, got {s}")),
    }
}

fn parse_id(s: &str) -> Result<ProgramId, String> {
    decode_id(s).ok_or_else(|| format!("expected {} lowercase hex chars", 2 * ProgramId::BYTES))
}

fn decode_id(s: &str) -> Option<ProgramId> {
    let hex = s.trim().as_bytes();
    if hex.len() != 2 * ProgramId::BYTES {
        return None;
    }

    let mut out = ProgramId::ZERO;
    for (byte, pair) in out.as_mut().iter_mut().zip(hex.as_chunks::<2>().0) {
        let text = core::str::from_utf8(pair).ok()?;
        *byte = u8::from_str_radix(text, 16).ok()?;
    }

    Some(out)
}

fn parse_arity(s: &str) -> Result<MerkleArity, String> {
    match s {
        "2" => Ok(MerkleArity::Two),
        "4" => Ok(MerkleArity::Four),
        _ => Err(format!("expected 2 or 4, got {s}")),
    }
}
