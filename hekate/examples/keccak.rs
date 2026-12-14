// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

#[path = "common/mod.rs"]
mod common;

use clap::Parser;
use hekate::core::trace::ColumnTrace;
use hekate::crypto::DefaultHasher;
use hekate::crypto::transcript::Transcript;
use hekate::math::{Block256, TowerField};
use hekate_core::errors;
use hekate_core::trace::{ColumnType, TraceBuilder};
use hekate_keccak::{CpuKeccakColumns, KeccakChiplet, KeccakColumns, generate_keccak_trace};
use hekate_math::{Bit, Block64};
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram, Col};
use hekate_program::{FixedShape, ProgramInstance, ProgramWitness};
use hekate_prover_sys::prove;
use rand::{TryRngCore, rngs::OsRng};
use zeroize::Zeroizing;

type F = Block256;
type H = DefaultHasher;

const RATE_LANES: usize = 17;
const CARRY: usize = CpuKeccakColumns::NUM_COLUMNS;

#[derive(Parser)]
struct Args {
    #[command(flatten)]
    run: common::RunArgs,

    /// Trace rows as a power of two.
    #[arg(long, default_value_t = 20)]
    num_vars: usize,

    /// Host constraints carrying capacity lanes between permutations.
    #[arg(long)]
    chain: bool,
}

// =================================================================
// 1. KECCAK PROGRAM DEFINITION
// =================================================================
//
// Mounted trace: CPU columns + Keccak columns in one
// trace, in `CpuKeccakColumns` order, the circuit
// handles match the trace generator's schema. The
// digest is the first 4 lanes of the final state,
// read where the cadence forces the last output emit.

fn build_program(num_rows: usize, chain: bool) -> errors::Result<CircuitProgram<F>> {
    let num_blocks = num_rows / KeccakChiplet::BLOCK_ROWS;

    let mut cx = Circuit::<F>::new("KeccakInline", num_rows)?;

    let cpu = cx.schema(&CpuKeccakColumns::build_layout());

    let selector = cpu.at(CpuKeccakColumns::SELECTOR);

    let call_values: Vec<Col> = (0..25)
        .map(|lane| cpu.at(CpuKeccakColumns::LANES + lane))
        .collect();

    cx.call(&KeccakChiplet::service(), &call_values, selector)?;

    cx.fix(
        selector,
        KeccakChiplet::host_selector_shape(KeccakChiplet::BLOCK_ROWS, num_blocks),
    );

    let carry = chain.then(|| cx.column(ColumnType::Bit));
    if let Some(carry) = carry {
        let stride = KeccakChiplet::BLOCK_ROWS;
        cx.fix(
            carry,
            FixedShape::Cadence {
                stride,
                count: num_blocks,
                origin: 0,
                values: (0..stride)
                    .map(|offset| match offset == stride - 1 {
                        true => F::ONE,
                        false => F::ZERO,
                    })
                    .collect(),
            },
        );
    }

    cx.mount(ChipletDef::from_air(&KeccakChiplet::new(
        num_rows, num_blocks,
    ))?);

    if let Some(carry) = carry {
        let capacity = &call_values[RATE_LANES..];
        for &lane in capacity {
            cx.boundary(lane, 0, F::ZERO);
        }

        let cs = cx.cs();
        let gate = cs.col(carry.index());

        for lane in capacity {
            cs.assert_zero_when(gate, cs.next(lane.index()) + cs.col(lane.index()));
        }
    }

    let last_output_row = KeccakChiplet::BLOCK_ROWS * num_blocks - 1;
    for i in 0..4 {
        cx.publish(cpu.at(CpuKeccakColumns::LANES + i), last_output_row);
    }

    cx.compile()
}

// =================================================================
// 2. TRACE GENERATION
// =================================================================

/// Sponge:
/// absorb message, produce (input, output) pairs per permutation.
fn sponge_calls(message: &[u8]) -> Zeroizing<Vec<([Block64; 25], [Block64; 25])>> {
    let rate_bytes = 136;

    let mut padded = Zeroizing::new(Vec::with_capacity(message.len() + 2 * rate_bytes));
    padded.extend_from_slice(message);
    padded.push(0x01);

    while (padded.len() % rate_bytes) != (rate_bytes - 1) {
        padded.push(0x00);
    }

    padded.push(0x80);

    let mut calls = Zeroizing::new(Vec::with_capacity(padded.len() / rate_bytes));
    let mut state = [0u64; 25];

    for block in padded.chunks_exact(rate_bytes) {
        for i in 0..17 {
            let mut bytes = [0u8; 8];
            bytes.copy_from_slice(&block[i * 8..(i + 1) * 8]);
            state[i] ^= u64::from_le_bytes(bytes);
        }

        let mut input = [Block64::ZERO; 25];
        for i in 0..25 {
            input[i] = Block64::from(state[i]);
        }

        keccak::Keccak::new().with_f1600(|f| f(&mut state));

        let mut output = [Block64::ZERO; 25];
        for i in 0..25 {
            output[i] = Block64::from(state[i]);
        }

        calls.push((input, output));
    }

    calls
}

/// Build combined trace:
/// CPU columns + Keccak columns.
fn generate_combined_trace(
    calls: &[([Block64; 25], [Block64; 25])],
    inputs: &[[Block64; 25]],
    num_rows: usize,
    chain: bool,
) -> errors::Result<ColumnTrace> {
    let num_vars = num_rows.trailing_zeros() as usize;

    // CPU trace (26 physical columns, 27 chained)
    let mut layout = CpuKeccakColumns::build_layout();
    if chain {
        layout.push(ColumnType::Bit);
    }

    let mut tb = TraceBuilder::new_secret(&layout, num_vars)?;
    let mut row = 0;

    for (input, output) in calls {
        assert!(row + 25 <= num_rows, "CPU trace overflow");

        // Input row
        for (i, &val) in input.iter().enumerate() {
            tb.set_b64(i, row, val)?;
        }

        tb.set_bit(CpuKeccakColumns::SELECTOR, row, Bit::ONE)?;

        row += 24;

        // Output row
        for (i, &val) in output.iter().enumerate() {
            tb.set_b64(i, row, val)?;
        }

        tb.set_bit(CpuKeccakColumns::SELECTOR, row, Bit::ONE)?;

        if chain {
            tb.set_bit(CARRY, row, Bit::ONE)?;
        }

        row += 1;
    }

    // Carry on last output row reads capacity of row after it
    if let (true, Some((_, output))) = (chain, calls.last()) {
        for (i, &val) in output.iter().enumerate().skip(RATE_LANES) {
            tb.set_b64(i, row, val)?;
        }
    }

    let mut trace = tb.build();

    let keccak_trace = generate_keccak_trace(inputs, num_rows)?;

    for col in keccak_trace.into_columns() {
        trace.add_column(col)?;
    }

    Ok(trace)
}

// =================================================================
// 3. MAIN
// =================================================================

fn main() {
    let args = Args::parse();

    common::init("Keccak-f[1600]");

    // Setup parameters
    let num_vars = args.num_vars;
    let num_rows = 1 << num_vars;
    let cpu_columns = CpuKeccakColumns::NUM_COLUMNS + usize::from(args.chain);

    let config = args.run.config();

    let mut blinding_seed = Zeroizing::new([0u8; 32]);
    OsRng.try_fill_bytes(&mut *blinding_seed).unwrap();

    println!(
        "Rows: 2^{} ({} permutations)",
        num_vars,
        num_rows / KeccakChiplet::BLOCK_ROWS
    );
    println!(
        "Physical: {} CPU + {} Keccak = {} columns",
        cpu_columns,
        KeccakChiplet::physical_layout().len(),
        cpu_columns + KeccakChiplet::physical_layout().len()
    );
    println!(
        "Virtual: {} CPU + {} Keccak = {} columns",
        cpu_columns,
        KeccakColumns::NUM_COLUMNS,
        cpu_columns + KeccakColumns::NUM_COLUMNS
    );

    let (trace, air, digest) = common::phase("Trace Generation", || {
        let max_blocks = num_rows / KeccakChiplet::BLOCK_ROWS;
        let message_len = max_blocks * 136 - 136;

        println!("   Max Blocks: {}", max_blocks);
        println!("   Message Len: {} bytes", message_len);

        let mut message = Zeroizing::new(vec![0u8; message_len]);
        OsRng.try_fill_bytes(&mut message).unwrap();

        let calls = sponge_calls(&message);
        let inputs: Zeroizing<Vec<[Block64; 25]>> =
            Zeroizing::new(calls.iter().map(|(inp, _)| *inp).collect());

        let final_state = calls.last().expect("at least one block").1;
        let digest: [Block64; 4] = [
            final_state[0],
            final_state[1],
            final_state[2],
            final_state[3],
        ];

        let trace = generate_combined_trace(&calls, &inputs, num_rows, args.chain).unwrap();
        let air = build_program(num_rows, args.chain).unwrap();

        (trace, air, digest)
    });

    print!("Keccak-256 digest (via `keccak` crate's f1600): 0x");
    for lane in &digest {
        for byte in lane.0.to_le_bytes() {
            print!("{:02x}", byte);
        }
    }
    println!();

    let public_inputs: Vec<F> = digest.iter().map(|&lane| F::from(lane)).collect();

    let instance = ProgramInstance::new(num_rows, public_inputs);
    let witness = ProgramWitness::new(trace);

    let proof = common::phase("Proving", || {
        prove(
            b"Keccak_E2E",
            &air,
            &instance,
            &witness,
            &config,
            *blinding_seed,
            None,
        )
        .expect("Prover failed")
    });

    common::proof_breakdown(&proof);

    let mut verifier_transcript = Transcript::<H>::new(b"Keccak_E2E");

    let pinned_id = args.run.audited_id(&air);
    let outcome = common::phase_with_mem("Verifying", || {
        common::verify(
            &pinned_id,
            &air,
            &instance,
            &witness,
            &proof,
            &mut verifier_transcript,
            &config,
        )
    });

    common::result(outcome);
}
