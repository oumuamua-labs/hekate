// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use super::{verifier_err, verifier_opts, wire_err};
use alloc::vec::Vec;
use core::fmt;
use flatbuffers::FlatBufferBuilder;
use hekate_core::errors::Result;
use hekate_core::poly::UnivariatePoly;
use hekate_core::proofs::{
    FoldEvalProof, InnerProof, LogUpAux, OuterOpening, OuterProof, ProductLevel, SumcheckProof,
    TreeOpening,
};
use hekate_crypto::merkle::Multiproof;
use hekate_math::TowerField;

use crate::generated::proof as fb;

const WIRE_PROOF_VERSION: u32 = 10;

#[derive(Clone, Debug, Default)]
struct OpeningSizes {
    columns: usize,
    values: usize,
    paths: usize,
}

/// Bytes `serialize_proof_bytes` writes for each part of proof, with
/// tables grouping parts, root offset and final padding as framing.
#[derive(Clone, Debug, Default)]
pub struct ProofSizes {
    trace_root: usize,
    h_root: usize,
    zerocheck: usize,
    main_logup_aux: usize,
    main_point_evaluation: usize,
    eval_sumcheck: usize,
    masters: usize,
    mask_masters: usize,
    fold_rounds: usize,
    round_roots: usize,
    final_layer: usize,
    opened_leaves: usize,
    opening_paths: usize,
    chiplet_rows: usize,
    chiplet_zerochecks: usize,
    chiplet_logup_aux: usize,
    chiplet_point_evaluations: usize,
    pad_root: usize,
    claims_root: usize,
    products: usize,
    aux_root: usize,
    data_interleaved: usize,
    mask_interleaved: usize,
    linear: usize,
    quadratic: usize,
    pad_opening: OpeningSizes,
    claims_opening: OpeningSizes,
    aux_opening: OpeningSizes,
    framing: usize,
}

impl ProofSizes {
    /// Returns each part's label and bytes,
    /// in proof field order, framing last.
    pub fn parts(&self) -> [(&'static str, usize); 35] {
        [
            ("Trace Root", self.trace_root),
            ("H Root", self.h_root),
            ("Main ZeroCheck", self.zerocheck),
            ("Main logUp Aux", self.main_logup_aux),
            ("Main Point Evaluation", self.main_point_evaluation),
            ("Eval Sumcheck", self.eval_sumcheck),
            ("Eval Masters", self.masters),
            ("Eval Mask Masters", self.mask_masters),
            ("Eval Fold Rounds", self.fold_rounds),
            ("Eval Round Roots", self.round_roots),
            ("Eval Final Layer", self.final_layer),
            ("Eval Opened Leaves", self.opened_leaves),
            ("Eval Opening Paths", self.opening_paths),
            ("Chiplet Heights", self.chiplet_rows),
            ("Chiplet ZeroChecks", self.chiplet_zerochecks),
            ("Chiplet logUp Aux", self.chiplet_logup_aux),
            ("Chiplet Point Evaluations", self.chiplet_point_evaluations),
            ("PAD Root", self.pad_root),
            ("Outer Claims Root", self.claims_root),
            ("Outer Product Levels", self.products),
            ("Outer AUX Root", self.aux_root),
            ("Outer Data Interleaved", self.data_interleaved),
            ("Outer Mask Interleaved", self.mask_interleaved),
            ("Outer Linear", self.linear),
            ("Outer Quadratic", self.quadratic),
            ("Outer PAD Columns", self.pad_opening.columns),
            ("Outer PAD Values", self.pad_opening.values),
            ("Outer PAD Paths", self.pad_opening.paths),
            ("Outer Claims Columns", self.claims_opening.columns),
            ("Outer Claims Values", self.claims_opening.values),
            ("Outer Claims Paths", self.claims_opening.paths),
            ("Outer AUX Columns", self.aux_opening.columns),
            ("Outer AUX Values", self.aux_opening.values),
            ("Outer AUX Paths", self.aux_opening.paths),
            ("Framing", self.framing),
        ]
    }

    pub fn total(&self) -> usize {
        self.parts().iter().map(|&(_, bytes)| bytes).sum()
    }
}

impl fmt::Display for ProofSizes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let total = self.total();

        writeln!(
            f,
            "Total Proof size: {:.2} KB ({total} bytes)",
            total as f64 / 1024.0
        )?;

        for (label, bytes) in self.parts().into_iter().filter(|&(_, bytes)| bytes > 0) {
            writeln!(f, "  {label:<26}{bytes:>10}")?;
        }

        Ok(())
    }
}

pub fn serialize_proof_bytes<F: TowerField>(proof: &InnerProof<F>) -> Vec<u8> {
    serialize_proof(proof, &mut ProofSizes::default())
        .finished_data()
        .to_vec()
}

/// Returns the bytes each part of `proof` takes on the wire,
/// counted while encoding it as `serialize_proof_bytes` does.
pub fn proof_sizes<F: TowerField>(proof: &InnerProof<F>) -> ProofSizes {
    let mut sizes = ProofSizes::default();
    serialize_proof(proof, &mut sizes);

    sizes
}

pub fn deserialize_proof<F: TowerField>(bytes: &[u8]) -> Result<InnerProof<F>> {
    let opts = verifier_opts(bytes.len());
    let fb_proof = flatbuffers::root_with_opts::<fb::Proof>(&opts, bytes)
        .map_err(|err| verifier_err(err, "invalid proof FlatBuffer"))?;

    if fb_proof.version() != WIRE_PROOF_VERSION {
        return Err(wire_err("proof wire format version mismatch"));
    }

    let trace_root =
        deserialize_bytes(fb_proof.trace_root()).ok_or(wire_err("missing trace_root"))?;
    let h_root = deserialize_bytes(fb_proof.h_root());

    let zerocheck_proof = fb_proof
        .zerocheck_proof()
        .map(|p| deserialize_sumcheck::<F>(p))
        .transpose()?
        .ok_or(wire_err("missing zerocheck_proof"))?;

    let main_logup_aux = fb_proof
        .main_logup_aux()
        .map(|a| deserialize_logup_aux::<F>(a))
        .transpose()?
        .ok_or(wire_err("missing main_logup_aux"))?;

    let main_point_evaluation = fb_proof
        .main_point_evaluation()
        .map(|p| deserialize_point_evaluation::<F>(p))
        .transpose()?
        .ok_or(wire_err("missing main_point_evaluation"))?;

    let eval_proof = fb_proof
        .eval_proof()
        .map(|p| deserialize_fold_eval::<F>(p))
        .transpose()?
        .ok_or(wire_err("missing eval_proof"))?;

    let chiplet_rows = match fb_proof.chiplet_rows() {
        Some(v) => v
            .iter()
            .map(|r| usize::try_from(r).map_err(|_| wire_err("chiplet_rows exceeds usize")))
            .collect::<Result<Vec<_>>>()?,
        None => Vec::new(),
    };

    let chiplet_zerocheck_proofs = match fb_proof.chiplet_zerocheck_proofs() {
        Some(v) => {
            let mut proofs = Vec::with_capacity(v.len());
            for i in 0..v.len() {
                proofs.push(deserialize_sumcheck::<F>(v.get(i))?);
            }

            proofs
        }
        None => Vec::new(),
    };

    let chiplet_logup_aux = match fb_proof.chiplet_logup_aux() {
        Some(v) => {
            let mut auxs = Vec::with_capacity(v.len());
            for i in 0..v.len() {
                auxs.push(deserialize_logup_aux::<F>(v.get(i))?);
            }

            auxs
        }
        None => Vec::new(),
    };

    let chiplet_point_evaluations = match fb_proof.chiplet_point_evaluations() {
        Some(v) => {
            let mut evaluations = Vec::with_capacity(v.len());
            for i in 0..v.len() {
                evaluations.push(deserialize_point_evaluation::<F>(v.get(i))?);
            }

            evaluations
        }
        None => Vec::new(),
    };

    let pad_root = deserialize_bytes(fb_proof.pad_root());

    let outer = fb_proof
        .outer()
        .map(|o| deserialize_outer::<F>(o))
        .transpose()?;

    Ok(InnerProof {
        trace_root,
        h_root,
        zerocheck_proof,
        main_logup_aux,
        main_point_evaluation,
        eval_proof,
        chiplet_rows,
        chiplet_zerocheck_proofs,
        chiplet_logup_aux,
        chiplet_point_evaluations,
        pad_root,
        outer,
    })
}

fn serialize_proof<F: TowerField>(
    proof: &InnerProof<F>,
    sizes: &mut ProofSizes,
) -> FlatBufferBuilder<'static> {
    let mut fbb = FlatBufferBuilder::with_capacity(512 * 1024);

    let trace_root = metered(&mut fbb, &mut sizes.trace_root, |fbb| {
        fbb.create_vector(&proof.trace_root)
    });

    let h_root = metered(&mut fbb, &mut sizes.h_root, |fbb| {
        proof.h_root.as_ref().map(|r| fbb.create_vector(r))
    });

    let zc = metered(&mut fbb, &mut sizes.zerocheck, |fbb| {
        serialize_sumcheck(fbb, &proof.zerocheck_proof)
    });

    let mla = metered(&mut fbb, &mut sizes.main_logup_aux, |fbb| {
        serialize_logup_aux(fbb, &proof.main_logup_aux)
    });

    let mpe = metered(&mut fbb, &mut sizes.main_point_evaluation, |fbb| {
        serialize_point_evaluation(fbb, &proof.main_point_evaluation)
    });

    let ep = serialize_fold_eval(&mut fbb, &proof.eval_proof, sizes);

    let cr = metered(&mut fbb, &mut sizes.chiplet_rows, |fbb| {
        fbb.create_vector_from_iter(proof.chiplet_rows.iter().map(|&r| r as u64))
    });

    let czc = metered(&mut fbb, &mut sizes.chiplet_zerochecks, |fbb| {
        let offsets: Vec<_> = proof
            .chiplet_zerocheck_proofs
            .iter()
            .map(|p| serialize_sumcheck(fbb, p))
            .collect();

        fbb.create_vector(&offsets)
    });

    let cla = metered(&mut fbb, &mut sizes.chiplet_logup_aux, |fbb| {
        let offsets: Vec<_> = proof
            .chiplet_logup_aux
            .iter()
            .map(|a| serialize_logup_aux(fbb, a))
            .collect();

        fbb.create_vector(&offsets)
    });

    let cpe = metered(&mut fbb, &mut sizes.chiplet_point_evaluations, |fbb| {
        let offsets: Vec<_> = proof
            .chiplet_point_evaluations
            .iter()
            .map(|p| serialize_point_evaluation(fbb, p))
            .collect();

        fbb.create_vector(&offsets)
    });

    let pad_root = metered(&mut fbb, &mut sizes.pad_root, |fbb| {
        proof.pad_root.as_ref().map(|r| fbb.create_vector(r))
    });

    let outer = proof
        .outer
        .as_ref()
        .map(|o| serialize_outer(&mut fbb, o, sizes));

    metered(&mut fbb, &mut sizes.framing, |fbb| {
        let root = fb::Proof::create(
            fbb,
            &fb::ProofArgs {
                version: WIRE_PROOF_VERSION,
                trace_root: Some(trace_root),
                h_root,
                zerocheck_proof: Some(zc),
                main_logup_aux: Some(mla),
                main_point_evaluation: Some(mpe),
                eval_proof: Some(ep),
                chiplet_rows: Some(cr),
                chiplet_zerocheck_proofs: Some(czc),
                chiplet_logup_aux: Some(cla),
                chiplet_point_evaluations: Some(cpe),
                pad_root,
                outer,
            },
        );

        fbb.finish(root, None);
    });

    fbb
}

fn serialize_outer_opening<'a, F: TowerField>(
    fbb: &mut FlatBufferBuilder<'a>,
    opening: &OuterOpening<F>,
    sizes: &mut OpeningSizes,
    framing: &mut usize,
) -> flatbuffers::WIPOffset<fb::OuterOpening<'a>> {
    let columns = metered(fbb, &mut sizes.columns, |fbb| {
        fbb.create_vector(&opening.columns)
    });

    let values = metered(fbb, &mut sizes.values, |fbb| {
        serialize_field_vec(fbb, &opening.values)
    });

    let multiproof = metered(fbb, &mut sizes.paths, |fbb| {
        serialize_multiproof(fbb, &opening.multiproof)
    });

    metered(fbb, framing, |fbb| {
        fb::OuterOpening::create(
            fbb,
            &fb::OuterOpeningArgs {
                columns: Some(columns),
                values: Some(values),
                multiproof: Some(multiproof),
            },
        )
    })
}

fn serialize_multiproof<'a>(
    fbb: &mut FlatBufferBuilder<'a>,
    multiproof: &Multiproof,
) -> flatbuffers::WIPOffset<fb::Multiproof<'a>> {
    let siblings = fbb.create_vector(&multiproof.siblings);
    let unreached = fbb.create_vector(&multiproof.unreached);

    fb::Multiproof::create(
        fbb,
        &fb::MultiproofArgs {
            siblings: Some(siblings),
            unreached: Some(unreached),
        },
    )
}

fn serialize_product_level<'a, F: TowerField>(
    fbb: &mut FlatBufferBuilder<'a>,
    level: &ProductLevel<F>,
) -> flatbuffers::WIPOffset<fb::ProductLevel<'a>> {
    let sums = serialize_field_vec(fbb, &level.sums);
    let sumcheck = serialize_sumcheck(fbb, &level.sumcheck);

    fb::ProductLevel::create(
        fbb,
        &fb::ProductLevelArgs {
            sums: Some(sums),
            sumcheck: Some(sumcheck),
        },
    )
}

fn serialize_outer<'a, F: TowerField>(
    fbb: &mut FlatBufferBuilder<'a>,
    outer: &OuterProof<F>,
    sizes: &mut ProofSizes,
) -> flatbuffers::WIPOffset<fb::OuterProof<'a>> {
    let claims_root = metered(fbb, &mut sizes.claims_root, |fbb| {
        fbb.create_vector(&outer.claims_root)
    });

    let products = metered(fbb, &mut sizes.products, |fbb| {
        let offsets: Vec<_> = outer
            .products
            .iter()
            .map(|level| serialize_product_level(fbb, level))
            .collect();

        fbb.create_vector(&offsets)
    });

    let aux_root = metered(fbb, &mut sizes.aux_root, |fbb| {
        fbb.create_vector(&outer.aux_root)
    });

    let data_interleaved = metered(fbb, &mut sizes.data_interleaved, |fbb| {
        serialize_field_vec(fbb, &outer.data_interleaved)
    });

    let mask_interleaved = metered(fbb, &mut sizes.mask_interleaved, |fbb| {
        serialize_field_vec(fbb, &outer.mask_interleaved)
    });

    let linear = metered(fbb, &mut sizes.linear, |fbb| {
        serialize_field_vec(fbb, &outer.linear)
    });

    let quadratic = metered(fbb, &mut sizes.quadratic, |fbb| {
        serialize_field_vec(fbb, &outer.quadratic)
    });

    let pad_opening = serialize_outer_opening(
        fbb,
        &outer.pad_opening,
        &mut sizes.pad_opening,
        &mut sizes.framing,
    );

    let claims_opening = serialize_outer_opening(
        fbb,
        &outer.claims_opening,
        &mut sizes.claims_opening,
        &mut sizes.framing,
    );

    let aux_opening = serialize_outer_opening(
        fbb,
        &outer.aux_opening,
        &mut sizes.aux_opening,
        &mut sizes.framing,
    );

    metered(fbb, &mut sizes.framing, |fbb| {
        fb::OuterProof::create(
            fbb,
            &fb::OuterProofArgs {
                claims_root: Some(claims_root),
                products: Some(products),
                aux_root: Some(aux_root),
                data_interleaved: Some(data_interleaved),
                mask_interleaved: Some(mask_interleaved),
                linear: Some(linear),
                quadratic: Some(quadratic),
                pad_opening: Some(pad_opening),
                claims_opening: Some(claims_opening),
                aux_opening: Some(aux_opening),
            },
        )
    })
}

fn deserialize_field_vec<F: TowerField>(
    v: Option<flatbuffers::Vector<'_, fb::Block256>>,
) -> Result<Vec<F>> {
    match v {
        Some(v) => {
            let mut out = Vec::with_capacity(v.len());
            for i in 0..v.len() {
                out.push(field_from_block::<F>(*v.get(i))?);
            }

            Ok(out)
        }
        None => Ok(Vec::new()),
    }
}

fn deserialize_bytes(data: Option<flatbuffers::Vector<'_, u8>>) -> Option<Vec<u8>> {
    data.map(|data| data.bytes().to_vec())
}

fn deserialize_outer_opening<F: TowerField>(fb: fb::OuterOpening<'_>) -> Result<OuterOpening<F>> {
    let columns = match fb.columns() {
        Some(v) => v.iter().collect(),
        None => Vec::new(),
    };

    Ok(OuterOpening {
        columns,
        values: deserialize_field_vec::<F>(fb.values())?,
        multiproof: deserialize_multiproof(fb.multiproof())?,
    })
}

fn deserialize_multiproof(fb: Option<fb::Multiproof<'_>>) -> Result<Multiproof> {
    let fb = fb.ok_or(wire_err("missing multiproof"))?;

    Ok(Multiproof {
        siblings: deserialize_bytes(fb.siblings()).unwrap_or_default(),
        unreached: deserialize_bytes(fb.unreached()).unwrap_or_default(),
    })
}

fn deserialize_product_level<F: TowerField>(fb: fb::ProductLevel<'_>) -> Result<ProductLevel<F>> {
    let sumcheck = fb
        .sumcheck()
        .map(|p| deserialize_sumcheck::<F>(p))
        .transpose()?
        .ok_or(wire_err("missing product level sumcheck"))?;

    Ok(ProductLevel {
        sums: deserialize_field_vec::<F>(fb.sums())?,
        sumcheck,
    })
}

fn deserialize_outer<F: TowerField>(fb: fb::OuterProof<'_>) -> Result<OuterProof<F>> {
    let claims_root =
        deserialize_bytes(fb.claims_root()).ok_or(wire_err("missing outer claims_root"))?;

    let products = match fb.products() {
        Some(v) => {
            let mut levels = Vec::with_capacity(v.len());
            for i in 0..v.len() {
                levels.push(deserialize_product_level::<F>(v.get(i))?);
            }

            levels
        }
        None => Vec::new(),
    };

    let aux_root = deserialize_bytes(fb.aux_root()).ok_or(wire_err("missing outer aux_root"))?;

    let pad_opening = fb
        .pad_opening()
        .map(|o| deserialize_outer_opening::<F>(o))
        .transpose()?
        .ok_or(wire_err("missing outer pad_opening"))?;

    let claims_opening = fb
        .claims_opening()
        .map(|o| deserialize_outer_opening::<F>(o))
        .transpose()?
        .ok_or(wire_err("missing outer claims_opening"))?;

    let aux_opening = fb
        .aux_opening()
        .map(|o| deserialize_outer_opening::<F>(o))
        .transpose()?
        .ok_or(wire_err("missing outer aux_opening"))?;

    Ok(OuterProof {
        claims_root,
        products,
        aux_root,
        data_interleaved: deserialize_field_vec::<F>(fb.data_interleaved())?,
        mask_interleaved: deserialize_field_vec::<F>(fb.mask_interleaved())?,
        linear: deserialize_field_vec::<F>(fb.linear())?,
        quadratic: deserialize_field_vec::<F>(fb.quadratic())?,
        pad_opening,
        claims_opening,
        aux_opening,
    })
}

fn block_from_field<F: TowerField>(f: &F) -> fb::Block256 {
    let [w0, w1, w2, w3] = super::field::field_to_words(f);

    fb::Block256::new(w0, w1, w2, w3)
}

fn field_from_block<F: TowerField>(block: fb::Block256) -> Result<F> {
    super::field::words_to_field([block.w0(), block.w1(), block.w2(), block.w3()])
}

fn serialize_univariate<'a, F: TowerField>(
    fbb: &mut FlatBufferBuilder<'a>,
    poly: &UnivariatePoly<F>,
) -> flatbuffers::WIPOffset<fb::UnivariatePoly<'a>> {
    let coefficients = serialize_field_vec(fbb, &poly.evals);

    fb::UnivariatePoly::create(
        fbb,
        &fb::UnivariatePolyArgs {
            coefficients: Some(coefficients),
        },
    )
}

fn serialize_sumcheck<'a, F: TowerField>(
    fbb: &mut FlatBufferBuilder<'a>,
    proof: &SumcheckProof<F>,
) -> flatbuffers::WIPOffset<fb::SumcheckProof<'a>> {
    let round_offsets: Vec<_> = proof
        .round_polys
        .iter()
        .map(|rp| serialize_univariate(fbb, rp))
        .collect();

    let rounds = fbb.create_vector(&round_offsets);
    let eval = block_from_field(&proof.claimed_evaluation);
    let skip = serialize_field_vec(fbb, &proof.skip);

    fb::SumcheckProof::create(
        fbb,
        &fb::SumcheckProofArgs {
            round_polys: Some(rounds),
            claimed_evaluation: Some(&eval),
            skip: Some(skip),
        },
    )
}

fn serialize_tree_opening<'a>(
    fbb: &mut FlatBufferBuilder<'a>,
    opening: &TreeOpening,
    sizes: &mut ProofSizes,
) -> flatbuffers::WIPOffset<fb::TreeOpening<'a>> {
    let leaves = metered(fbb, &mut sizes.opened_leaves, |fbb| {
        fbb.create_vector(&opening.leaves)
    });

    let multiproof = metered(fbb, &mut sizes.opening_paths, |fbb| {
        serialize_multiproof(fbb, &opening.multiproof)
    });

    metered(fbb, &mut sizes.framing, |fbb| {
        fb::TreeOpening::create(
            fbb,
            &fb::TreeOpeningArgs {
                leaves: Some(leaves),
                multiproof: Some(multiproof),
            },
        )
    })
}

fn serialize_fold_eval<'a, F: TowerField>(
    fbb: &mut FlatBufferBuilder<'a>,
    proof: &FoldEvalProof<F>,
    sizes: &mut ProofSizes,
) -> flatbuffers::WIPOffset<fb::FoldEvalProof<'a>> {
    let sc = metered(fbb, &mut sizes.eval_sumcheck, |fbb| {
        serialize_sumcheck(fbb, &proof.sumcheck_proof)
    });

    let masters = metered(fbb, &mut sizes.masters, |fbb| {
        serialize_field_vec(fbb, &proof.masters)
    });

    let mask_masters = metered(fbb, &mut sizes.mask_masters, |fbb| {
        serialize_field_vec(fbb, &proof.mask_masters)
    });

    let fold_rounds = metered(fbb, &mut sizes.fold_rounds, |fbb| {
        serialize_field_vec(fbb, &proof.fold_rounds)
    });

    let round_roots = metered(fbb, &mut sizes.round_roots, |fbb| {
        fbb.create_vector(&proof.round_roots)
    });

    let final_layer = metered(fbb, &mut sizes.final_layer, |fbb| {
        serialize_field_vec(fbb, &proof.final_layer)
    });

    let opening_offsets: Vec<_> = proof
        .openings
        .iter()
        .map(|o| serialize_tree_opening(fbb, o, sizes))
        .collect();

    metered(fbb, &mut sizes.framing, |fbb| {
        let openings = fbb.create_vector(&opening_offsets);

        fb::FoldEvalProof::create(
            fbb,
            &fb::FoldEvalProofArgs {
                sumcheck_proof: Some(sc),
                masters: Some(masters),
                mask_masters: Some(mask_masters),
                fold_rounds: Some(fold_rounds),
                round_roots: Some(round_roots),
                final_layer: Some(final_layer),
                openings: Some(openings),
            },
        )
    })
}

fn serialize_field_vec<'a, F: TowerField>(
    fbb: &mut FlatBufferBuilder<'a>,
    values: &[F],
) -> flatbuffers::WIPOffset<flatbuffers::Vector<'a, fb::Block256>> {
    fbb.create_vector_from_iter(values.iter().map(block_from_field))
}

fn serialize_point_evaluation<'a, F: TowerField>(
    fbb: &mut FlatBufferBuilder<'a>,
    (point, vals): &(Vec<F>, Vec<F>),
) -> flatbuffers::WIPOffset<fb::PointEvaluation<'a>> {
    let pt_vec = serialize_field_vec(fbb, point);
    let cv_vec = serialize_field_vec(fbb, vals);

    fb::PointEvaluation::create(
        fbb,
        &fb::PointEvaluationArgs {
            point: Some(pt_vec),
            column_values: Some(cv_vec),
        },
    )
}

fn serialize_logup_aux<'a, F: TowerField>(
    fbb: &mut FlatBufferBuilder<'a>,
    aux: &LogUpAux<F>,
) -> flatbuffers::WIPOffset<fb::LogUpAux<'a>> {
    let h_evals = serialize_field_vec(fbb, &aux.h_evals);
    let claimed_sums = serialize_field_vec(fbb, &aux.claimed_sums);

    fb::LogUpAux::create(
        fbb,
        &fb::LogUpAuxArgs {
            h_evals: Some(h_evals),
            claimed_sums: Some(claimed_sums),
        },
    )
}

fn deserialize_sumcheck<F: TowerField>(fb: fb::SumcheckProof<'_>) -> Result<SumcheckProof<F>> {
    let round_polys = match fb.round_polys() {
        Some(rps) => {
            let mut polys = Vec::with_capacity(rps.len());
            for i in 0..rps.len() {
                polys.push(deserialize_univariate::<F>(rps.get(i))?);
            }

            polys
        }
        None => Vec::new(),
    };

    let claimed_evaluation = match fb.claimed_evaluation() {
        Some(b) => field_from_block::<F>(*b)?,
        None => F::ZERO,
    };

    let skip = match fb.skip() {
        Some(values) => values
            .iter()
            .map(|b| field_from_block::<F>(*b))
            .collect::<Result<Vec<F>>>()?,
        None => Vec::new(),
    };

    Ok(SumcheckProof {
        skip,
        round_polys,
        claimed_evaluation,
    })
}

fn deserialize_univariate<F: TowerField>(fb: fb::UnivariatePoly<'_>) -> Result<UnivariatePoly<F>> {
    let coeffs = match fb.coefficients() {
        Some(v) => {
            let mut c = Vec::with_capacity(v.len());
            for i in 0..v.len() {
                c.push(field_from_block::<F>(*v.get(i))?);
            }

            c
        }
        None => Vec::new(),
    };

    Ok(UnivariatePoly::new(coeffs))
}

fn deserialize_fold_eval<F: TowerField>(fb: fb::FoldEvalProof<'_>) -> Result<FoldEvalProof<F>> {
    let sumcheck_proof = fb
        .sumcheck_proof()
        .map(|p| deserialize_sumcheck::<F>(p))
        .transpose()?
        .ok_or(wire_err("missing eval sumcheck_proof"))?;

    let openings = match fb.openings() {
        Some(v) => {
            let mut openings = Vec::with_capacity(v.len());
            for i in 0..v.len() {
                openings.push(deserialize_tree_opening(v.get(i))?);
            }

            openings
        }
        None => Vec::new(),
    };

    Ok(FoldEvalProof {
        sumcheck_proof,
        masters: deserialize_field_vec::<F>(fb.masters())?,
        mask_masters: deserialize_field_vec::<F>(fb.mask_masters())?,
        fold_rounds: deserialize_field_vec::<F>(fb.fold_rounds())?,
        round_roots: deserialize_bytes(fb.round_roots()).unwrap_or_default(),
        final_layer: deserialize_field_vec::<F>(fb.final_layer())?,
        openings,
    })
}

fn deserialize_point_evaluation<F: TowerField>(
    fb: fb::PointEvaluation<'_>,
) -> Result<(Vec<F>, Vec<F>)> {
    Ok((
        deserialize_field_vec::<F>(fb.point())?,
        deserialize_field_vec::<F>(fb.column_values())?,
    ))
}

fn deserialize_tree_opening(fb: fb::TreeOpening<'_>) -> Result<TreeOpening> {
    let leaves = match fb.leaves() {
        Some(v) => v.bytes().to_vec(),
        None => Vec::new(),
    };

    Ok(TreeOpening {
        leaves,
        multiproof: deserialize_multiproof(fb.multiproof())?,
    })
}

fn deserialize_logup_aux<F: TowerField>(fb: fb::LogUpAux<'_>) -> Result<LogUpAux<F>> {
    Ok(LogUpAux {
        h_evals: deserialize_field_vec(fb.h_evals())?,
        claimed_sums: deserialize_field_vec(fb.claimed_sums())?,
    })
}

fn metered<'a, T>(
    fbb: &mut FlatBufferBuilder<'a>,
    bytes: &mut usize,
    write: impl FnOnce(&mut FlatBufferBuilder<'a>) -> T,
) -> T {
    let start = fbb.unfinished_data().len();
    let written = write(fbb);

    *bytes += fbb.unfinished_data().len() - start;

    written
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::APPARENT_SIZE_FACTOR;
    use hekate_core::errors::Error;
    use hekate_math::Block128;

    fn proof_with_trace_root(root: &[u8]) -> Result<InnerProof<Block128>> {
        let mut fbb = FlatBufferBuilder::new();
        let trace_root = fbb.create_vector(root);

        let proof = fb::Proof::create(
            &mut fbb,
            &fb::ProofArgs {
                version: WIRE_PROOF_VERSION,
                trace_root: Some(trace_root),
                ..Default::default()
            },
        );

        fbb.finish_minimal(proof);

        deserialize_proof(fbb.finished_data())
    }

    #[test]
    fn trace_root_of_any_width_passes_the_codec() {
        for len in [32usize, 64] {
            assert!(matches!(
                proof_with_trace_root(&vec![7u8; len]),
                Err(Error::Protocol {
                    message: "missing zerocheck_proof",
                    ..
                })
            ));
        }
    }

    #[test]
    fn missing_trace_root_rejected() {
        let mut fbb = FlatBufferBuilder::new();
        let proof = fb::Proof::create(
            &mut fbb,
            &fb::ProofArgs {
                version: WIRE_PROOF_VERSION,
                ..Default::default()
            },
        );

        fbb.finish_minimal(proof);

        assert!(matches!(
            deserialize_proof::<Block128>(fbb.finished_data()),
            Err(Error::Protocol {
                message: "missing trace_root",
                ..
            })
        ));
    }

    #[test]
    fn aliased_openings_rejected_under_size_cap() {
        let mut fbb = FlatBufferBuilder::new();

        let leaves = fbb.create_vector(&vec![0u8; 128 * 1024]);
        let opening = fb::TreeOpening::create(
            &mut fbb,
            &fb::TreeOpeningArgs {
                leaves: Some(leaves),
                multiproof: None,
            },
        );

        let openings = fbb.create_vector(&vec![opening; 4 * APPARENT_SIZE_FACTOR]);
        let eval_proof = fb::FoldEvalProof::create(
            &mut fbb,
            &fb::FoldEvalProofArgs {
                openings: Some(openings),
                ..Default::default()
            },
        );

        let proof = fb::Proof::create(
            &mut fbb,
            &fb::ProofArgs {
                version: WIRE_PROOF_VERSION,
                eval_proof: Some(eval_proof),
                ..Default::default()
            },
        );

        fbb.finish_minimal(proof);

        let bytes = fbb.finished_data();

        assert!(bytes.len() < 256 * 1024);
        assert!(matches!(
            deserialize_proof::<Block128>(bytes),
            Err(Error::Protocol {
                message: "FlatBuffer exceeds the apparent size limit",
                ..
            })
        ));
    }
}
