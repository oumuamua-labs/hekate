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

/// Auto-detects chiplet and LogUp bus sections.
pub fn proof_breakdown<F>(proof: &InnerProof<F>)
where
    F: TowerField + serde::Serialize,
{
    let bin_cfg = bincode::config::standard();

    let total_bytes =
        bincode::serde::encode_to_vec(proof, bin_cfg).expect("Proof serialization failed");
    let total_sz = total_bytes.len();

    let wire_sz = hekate_sdk::serialize_proof_bytes(proof).len();

    println!(
        "   Total Proof size: {:.2} KB ({} bytes)\n",
        wire_sz as f64 / 1024.0,
        wire_sz
    );

    // Main components
    let trace_root_sz = enc_size(&proof.trace_root, bin_cfg);
    let h_root_sz = enc_size(&proof.h_root, bin_cfg);
    let zcheck_sz = enc_size(&proof.zerocheck_proof, bin_cfg);
    let main_pt_sz = enc_size(&proof.main_point_evaluation, bin_cfg);

    // Eval batch argument breakdown
    let eval = &proof.eval_proof;
    let eval_sc_sz = enc_size(&eval.sumcheck_proof, bin_cfg);
    let eval_master_sz = enc_size(&eval.masters, bin_cfg);
    let mask_master_sz = enc_size(&eval.mask_masters, bin_cfg);
    let fold_rounds_sz = enc_size(&eval.fold_rounds, bin_cfg);
    let round_roots_sz = enc_size(&eval.round_roots, bin_cfg);
    let final_layer_sz = enc_size(&eval.final_layer, bin_cfg);
    let paths_sz: usize = eval
        .openings
        .iter()
        .map(|opening| enc_size(&opening.multiproof, bin_cfg))
        .sum();
    let leaves_sz: usize = eval
        .openings
        .iter()
        .map(|opening| enc_size(&opening.leaves, bin_cfg))
        .sum();

    println!("--------------------------------------------------");
    println!("  PROOF COMPONENT BREAKDOWN (bincode)");
    println!("--------------------------------------------------");
    println!("  Trace Root:             {:>8} bytes", trace_root_sz);
    println!("  H Root:                 {:>8} bytes", h_root_sz);
    println!("  Main AIR ZeroCheck:     {:>8} bytes", zcheck_sz);
    println!("  Main Point Evaluation:  {:>8} bytes", main_pt_sz);
    println!("  Eval Batch Argument:");
    println!("    Eval Sumcheck:        {:>8} bytes", eval_sc_sz);
    println!("    Masters:              {:>8} bytes", eval_master_sz);
    println!("    Mask Masters:         {:>8} bytes", mask_master_sz);
    println!("    Fold Rounds:          {:>8} bytes", fold_rounds_sz);
    println!("    Round Roots:          {:>8} bytes", round_roots_sz);
    println!("    Final Layer:          {:>8} bytes", final_layer_sz);
    println!("    Opening Paths:        {:>8} bytes", paths_sz);
    println!("    Opened Leaves:        {:>8} bytes", leaves_sz);

    if !proof.chiplet_rows.is_empty() {
        let n = proof.chiplet_rows.len();
        let chip_rows_sz = enc_size(&proof.chiplet_rows, bin_cfg);
        let chip_zc_sz = enc_size(&proof.chiplet_zerocheck_proofs, bin_cfg);
        let chip_pt_sz = enc_size(&proof.chiplet_point_evaluations, bin_cfg);

        println!("  Chiplets ({}):", n);
        println!("    Heights:              {:>8} bytes", chip_rows_sz);
        println!("    ZeroChecks:           {:>8} bytes", chip_zc_sz);
        println!("    Point Evaluations:    {:>8} bytes", chip_pt_sz);
    }

    let main_h_limbs = proof.main_logup_aux.h_evals.len();
    let chip_h_limbs: usize = proof
        .chiplet_logup_aux
        .iter()
        .map(|a| a.h_evals.len())
        .sum();

    if main_h_limbs + chip_h_limbs > 0 {
        let main_logup_sz = enc_size(&proof.main_logup_aux, bin_cfg);
        let chip_logup_sz = enc_size(&proof.chiplet_logup_aux, bin_cfg);

        println!("  LogUp Bus Aux ({} h limbs):", main_h_limbs + chip_h_limbs);
        println!("    Main:                 {:>8} bytes", main_logup_sz);
        println!("    Chiplets:             {:>8} bytes", chip_logup_sz);
    }

    let pad_root_sz = enc_size(&proof.pad_root, bin_cfg);

    if proof.pad_root.is_some() {
        println!("  PAD Root:               {:>8} bytes", pad_root_sz);
    }

    let outer_sz = outer_breakdown(proof, bin_cfg);

    let itemized = trace_root_sz
        + h_root_sz
        + zcheck_sz
        + enc_size(&proof.main_logup_aux, bin_cfg)
        + main_pt_sz
        + enc_size(&proof.eval_proof, bin_cfg)
        + enc_size(&proof.chiplet_rows, bin_cfg)
        + enc_size(&proof.chiplet_zerocheck_proofs, bin_cfg)
        + enc_size(&proof.chiplet_logup_aux, bin_cfg)
        + enc_size(&proof.chiplet_point_evaluations, bin_cfg)
        + pad_root_sz
        + outer_sz;

    println!("--------------------------------------------------");
    println!(
        "  Bincode total:          {:>8.2} KB",
        total_sz as f64 / 1024.0
    );
    println!(
        "  Unattributed:           {:>8} bytes",
        total_sz as i64 - itemized as i64
    );
}

/// Prints the zk-Ligero segment, returns
/// the bincode size of `InnerProof::outer`.
fn outer_breakdown<F>(proof: &InnerProof<F>, cfg: bincode::config::Configuration) -> usize
where
    F: TowerField + serde::Serialize,
{
    let segment_sz = enc_size(&proof.outer, cfg);

    let Some(outer) = proof.outer.as_ref() else {
        return segment_sz;
    };

    let claims_root_sz = enc_size(&outer.claims_root, cfg);
    let products_sz = enc_size(&outer.products, cfg);
    let aux_root_sz = enc_size(&outer.aux_root, cfg);
    let int_sz = enc_size(&outer.data_interleaved, cfg);
    let mask_int_sz = enc_size(&outer.mask_interleaved, cfg);
    let lin_sz = enc_size(&outer.linear, cfg);
    let quad_sz = enc_size(&outer.quadratic, cfg);

    let columns_sz = enc_size(&outer.pad_opening.columns, cfg)
        + enc_size(&outer.claims_opening.columns, cfg)
        + enc_size(&outer.aux_opening.columns, cfg);

    let pad_values_sz = enc_size(&outer.pad_opening.values, cfg);
    let pad_path_sz = enc_size(&outer.pad_opening.multiproof, cfg);
    let claims_values_sz = enc_size(&outer.claims_opening.values, cfg);
    let claims_path_sz = enc_size(&outer.claims_opening.multiproof, cfg);
    let aux_values_sz = enc_size(&outer.aux_opening.values, cfg);
    let aux_path_sz = enc_size(&outer.aux_opening.multiproof, cfg);

    println!("  Outer Argument (zk-Ligero):");
    println!("    Claims Root:          {:>8} bytes", claims_root_sz);
    println!("    Product Levels:       {:>8} bytes", products_sz);
    println!("    AUX Root:             {:>8} bytes", aux_root_sz);
    println!("    Interleaved Response: {:>8} bytes", int_sz);
    println!("    Mask Interleaved:     {:>8} bytes", mask_int_sz);
    println!("    Linear Response:      {:>8} bytes", lin_sz);
    println!("    Quadratic Response:   {:>8} bytes", quad_sz);
    println!("    Query Columns:        {:>8} bytes", columns_sz);
    println!("    PAD Opened Values:    {:>8} bytes", pad_values_sz);
    println!("    PAD Merkle Path:      {:>8} bytes", pad_path_sz);
    println!("    Claims Opened Values: {:>8} bytes", claims_values_sz);
    println!("    Claims Merkle Path:   {:>8} bytes", claims_path_sz);
    println!("    AUX Opened Values:    {:>8} bytes", aux_values_sz);
    println!("    AUX Merkle Path:      {:>8} bytes", aux_path_sz);
    println!("    Segment total:        {:>8} bytes", segment_sz);

    segment_sz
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

fn enc_size<T: serde::Serialize>(val: &T, cfg: bincode::config::Configuration) -> usize {
    bincode::serde::encode_to_vec(val, cfg).unwrap().len()
}
