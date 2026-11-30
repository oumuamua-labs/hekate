// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Eval-claim hiding on the verifier side:
//! the pad cursor that mirrors the prover's masking order,
//! and the zk-Ligero segment over the assembled statement.

use alloc::vec::Vec;
use hekate_core::config::Config;
use hekate_core::errors;
use hekate_core::ligero::{
    Opening, verify_interleaved, verify_linear, verify_opening, verify_quadratic,
    weights_at_columns,
};
use hekate_core::proofs::{InnerProof, OuterOpening};
use hekate_core::protocol;
use hekate_core::trace::TraceCompatibleField;
use hekate_crypto::Hasher;
use hekate_crypto::transcript::Transcript;
use hekate_math::Flat;
use hekate_program::outer::{
    EvalRecord, OuterLayout, OuterStatement, TableRecord, linear_tensor_vars, linear_weights,
    statement_rows,
};
use tracing::{instrument, trace_span, warn};

use crate::prepared::VerifierScratch;
use crate::rejection::{OuterStage, Rejection};
use crate::root;

/// Next unconsumed pad index;
/// advanced in the prover's masking order.
#[derive(Clone, Copy, Debug, Default)]
pub struct PadCursor(pub u32);

impl PadCursor {
    pub fn take(&mut self, count: usize) -> u32 {
        let first = self.0;
        self.0 += count as u32;

        first
    }
}

/// The zk-Ligero segment: geometry from the statement, FS challenges
/// after `aux_root`, the three oracles opened at the same columns,
/// and the three Ligero tests over the assembled rows.
#[instrument(skip_all, level = "trace", name = "verify_outer")]
#[allow(clippy::too_many_arguments)]
pub fn verify_outer<F, H>(
    proof: &InnerProof<F>,
    pad_root: Option<&H::Digest>,
    claims_root: Option<&H::Digest>,
    transcript: &mut Transcript<H>,
    config: &Config,
    statement: OuterStatement,
    records: &[TableRecord<'_, F>],
    eval: &EvalRecord<F>,
    cursor: PadCursor,
    scratch: &mut VerifierScratch<F>,
) -> Result<(), Rejection>
where
    F: TraceCompatibleField,
    H: Hasher,
{
    if cursor.0 as usize != statement.masked_scalars {
        return Err(Rejection::Outer(OuterStage::PadCount));
    }

    let (pad_root, claims_root, outer) = match (pad_root, claims_root, proof.outer.as_ref()) {
        (Some(pad_root), Some(claims_root), Some(outer)) => (pad_root, claims_root, outer),
        _ => {
            return Err(Rejection::Malformed(errors::Error::Protocol {
                protocol: "outer",
                message: "eval-claim hiding needs pad_root, claims_root and the outer segment",
            }));
        }
    };

    let aux_root = root::<H>(&outer.aux_root)?;

    let geom = config.outer_geom(
        statement.masked_scalars,
        statement.claims,
        statement.mul_wires,
        F::BITS,
    )?;

    let layout = OuterLayout::new(&geom, &statement)?;

    let encoder = scratch.encoder(&geom)?;

    transcript.append_message(b"aux_root", &outer.aux_root);

    let to_flat = |v: &[F]| -> Vec<Flat<F>> { v.iter().map(|x| x.to_hardware()).collect() };

    let r_data: Vec<F> = (0..layout.data_blind())
        .map(|_| transcript.challenge_field::<F>(b"outer_r_data"))
        .collect::<Result<_, _>>()?;

    transcript.append_field_list(b"outer_w_data", &outer.data_interleaved);

    let masks = layout.masks();

    let r_mask: Vec<F> = (0..masks.len())
        .map(|_| transcript.challenge_field::<F>(b"outer_r_mask"))
        .collect::<Result<_, _>>()?;

    transcript.append_field_list(b"outer_w_mask", &outer.mask_interleaved);

    let rows = statement_rows(records, eval, &statement)?;
    let lin_vars = linear_tensor_vars(rows);

    let r_lin: Vec<F> = trace_span!("r_lin", rows, lin_vars).in_scope(|| {
        (0..lin_vars)
            .map(|_| transcript.challenge_field::<F>(b"outer_r_lin"))
            .collect::<Result<_, _>>()
    })?;

    transcript.append_field_list(b"outer_q", &outer.linear);

    let triples = layout.hadamard_triples();
    let r_quad: Vec<F> = (0..triples.len())
        .map(|_| transcript.challenge_field::<F>(b"outer_r_quad"))
        .collect::<Result<_, _>>()?;

    transcript.append_field_list(b"outer_p0", &outer.quadratic);

    let columns = protocol::challenge_outer_queries(transcript, geom.queries, geom.domain_len)?;

    let aux_rows = layout.total_rows() - layout.aux_first();

    let opened = |opening: &OuterOpening<F>| -> bool {
        opening.columns.len() == columns.len()
            && opening
                .columns
                .iter()
                .zip(&columns)
                .all(|(&col, &want)| col as usize == want)
    };

    if !opened(&outer.pad_opening) || !opened(&outer.claims_opening) || !opened(&outer.aux_opening)
    {
        warn!("outer openings do not cover the queried columns");
        return Err(Rejection::Outer(OuterStage::Coverage));
    }

    let openings = || {
        trace_span!("openings").in_scope(|| {
            let pad =
                || verify_opening::<F, H>(pad_root, &geom, layout.pad_rows, &outer.pad_opening);
            let claims = || {
                verify_opening::<F, H>(claims_root, &geom, layout.claim_rows, &outer.claims_opening)
            };
            let aux = || verify_opening::<F, H>(&aux_root, &geom, aux_rows, &outer.aux_opening);

            let (pad, (claims, aux)) = join(pad, || join(claims, aux));

            pad && claims && aux
        })
    };

    let tests = || -> Result<(), Rejection> {
        let pad_opening = Opening::from_wire(&outer.pad_opening, layout.pad_rows)?;
        let claims_opening = Opening::from_wire(&outer.claims_opening, layout.claim_rows)?;
        let aux_opening = Opening::from_wire(&outer.aux_opening, aux_rows)?;

        let stacked = Opening::stack(&[&pad_opening, &claims_opening, &aux_opening])?;
        let data_rows: Vec<usize> = (0..layout.data_blind()).collect();

        let interleaved = || {
            let holds = trace_span!("interleaved").in_scope(|| {
                verify_interleaved(
                    encoder,
                    &to_flat(&outer.data_interleaved),
                    geom.code_len,
                    &to_flat(&r_data),
                    &data_rows,
                    layout.data_blind(),
                    &stacked,
                ) && verify_interleaved(
                    encoder,
                    &to_flat(&outer.mask_interleaved),
                    2 * geom.code_len,
                    &to_flat(&r_mask),
                    &masks,
                    layout.mask_blind(),
                    &stacked,
                )
            });

            test_outcome(
                holds,
                OuterStage::Interleaved,
                "outer interleaved test failed",
            )
        };

        let linear = || -> Result<(), Rejection> {
            let batch = trace_span!("linear_weights")
                .in_scope(|| linear_weights(&layout, &statement, records, eval, &r_lin))?;
            let encoded = trace_span!("encode_weights", rows = batch.rows.len())
                .in_scope(|| weights_at_columns(encoder, &batch.weights, &columns))?;

            let holds = trace_span!("linear").in_scope(|| {
                verify_linear(
                    encoder,
                    &to_flat(&outer.linear),
                    &encoded,
                    &batch.rows,
                    layout.linear_mask(),
                    batch.target,
                    &stacked,
                )
            });

            test_outcome(holds, OuterStage::Linear, "outer linear test failed")
        };

        let quadratic = || {
            let holds = trace_span!("quadratic").in_scope(|| {
                verify_quadratic(
                    encoder,
                    &to_flat(&outer.quadratic),
                    &triples,
                    &to_flat(&r_quad),
                    layout.quadratic_mask(),
                    layout.message_len,
                    &stacked,
                )
            });

            test_outcome(holds, OuterStage::Quadratic, "outer quadratic test failed")
        };

        let (interleaved, (linear, quadratic)) = join(interleaved, || join(linear, quadratic));

        interleaved.and(linear).and(quadratic)
    };

    let (openings_hold, tests) = join(openings, tests);

    if !openings_hold {
        warn!("outer opening rejected");
        return Err(Rejection::Outer(OuterStage::Opening));
    }

    tests
}

/// Both closures always run: on the pool with
/// `parallel`, one after the other without it.
fn join<A, B, RA, RB>(a: A, b: B) -> (RA, RB)
where
    A: FnOnce() -> RA + Send,
    B: FnOnce() -> RB + Send,
    RA: Send,
    RB: Send,
{
    #[cfg(feature = "parallel")]
    let pair = rayon::join(a, b);

    #[cfg(not(feature = "parallel"))]
    let pair = (a(), b());

    pair
}

fn test_outcome(holds: bool, stage: OuterStage, failure: &str) -> Result<(), Rejection> {
    match holds {
        true => Ok(()),
        false => {
            warn!("{failure}");
            Err(Rejection::Outer(stage))
        }
    }
}
