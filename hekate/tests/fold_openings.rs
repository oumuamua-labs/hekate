// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

mod multibus;

use hekate::core::config::Config;
use hekate::crypto::merkle::{MerkleTree, Tag, hash_symbol_leaf};
use hekate::crypto::{DefaultHasher, Digest, Hasher};
use hekate::math::Block256;
use hekate_core::errors::Error;
use hekate_core::fold::{PolyKind, TreeKind};
use hekate_math::TowerField;
use hekate_program::chiplet::ChipletDef;
use hekate_program::expander::RingSwitchPlan;
use hekate_program::fixed_tree::{FixedSource, FixedTree};
use hekate_program::fold_pool::FoldPool;
use hekate_program::outer::{TableParts, TableShape, table_plan};
use hekate_program::permutation::{RankTable, TableHeight, rank_clocks};
use hekate_program::{Air, Program};
use hekate_testkit::verdict::verify;
use hekate_verifier::rejection::{FoldStage, PoolStage, Rejection};
use multibus::{LABEL, MultiBusProgram, cfg, multibus_proof, verify_multibus};

type F = Block256;

const NODE_BYTES: usize = <<DefaultHasher as Hasher>::Digest as Digest>::BYTES;

/// Five draws on an eight-node layer
/// leave three or more nodes unreached.
fn layer_gap_cfg() -> Config {
    Config {
        num_queries: 5,
        ..cfg()
    }
}

/// Builds the pool `air` proves into,
/// every table at `num_vars` variables.
fn fold_pool(air: &MultiBusProgram, num_vars: usize, config: &Config) -> FoldPool {
    let defs = air.chiplet_defs().unwrap();

    let mut plans = Vec::with_capacity(defs.len() + 1);
    for def in &defs {
        let statics = def.statics();
        let shape = TableShape::from_air(def, &statics).unwrap();

        plans.push(table_plan(def, &statics, &shape, config).unwrap());
    }

    let parts = TableParts::of(air);
    let statics = parts.statics();
    let shape = TableShape::from_air(air, &statics).unwrap();

    plans.push(table_plan(air, &statics, &shape, config).unwrap());

    let heights: Vec<(&RingSwitchPlan, usize)> =
        plans.iter().map(|plan| (plan, num_vars)).collect();

    FoldPool::new(&heights, config).unwrap()
}

/// Derives the fixed root `air`'s keyed verifier holds, every table at `num_vars` variables.
fn fixed_root(air: &MultiBusProgram, pool: &FoldPool, num_vars: usize) -> Vec<u8> {
    let main = ChipletDef::from_main_table(air).unwrap();
    let defs = air.chiplet_defs().unwrap();

    let main_rank = RankTable {
        specs: &main.permutation_checks,
        fixed: main.pins(),
        height: TableHeight::Main(num_vars),
    };

    let tables: Vec<RankTable<'_, F>> = [main_rank]
        .into_iter()
        .chain(defs.iter().map(|def| RankTable {
            specs: &def.permutation_checks,
            fixed: def.pins(),
            height: TableHeight::Chiplet(Some(num_vars)),
        }))
        .collect();

    let clocks = rank_clocks(&tables).unwrap();

    let sources: Vec<FixedSource<'_, F>> = defs
        .iter()
        .zip(&clocks[1..])
        .map(|(def, clocks)| FixedSource {
            layout: Air::<F>::column_layout(def),
            expander: Air::<F>::virtual_expander(def),
            pins: def.pins(),
            clocks,
        })
        .chain([FixedSource {
            layout: Air::<F>::column_layout(&main),
            expander: Air::<F>::virtual_expander(&main),
            pins: main.pins(),
            clocks: &clocks[0],
        }])
        .collect();

    FixedTree::<DefaultHasher>::root(pool, &sources)
        .unwrap()
        .unwrap()
        .as_ref()
        .to_vec()
}

#[test]
fn trace_opening_sibling_tamper_rejected() {
    let (air, instance, config, mut proof) = multibus_proof(cfg());

    let opening = &mut proof.eval_proof.openings[0];

    assert!(!opening.multiproof.siblings.is_empty());

    opening.multiproof.siblings[0] ^= 1;

    let outcome = verify(&air, &instance, &config, &proof, LABEL);

    assert_eq!(outcome, Err(Rejection::Fold(FoldStage::Multiproof)));
}

#[test]
fn opened_column_off_part_layout_rejected() {
    let (air, instance, config, proof) = multibus_proof(cfg());

    let mut long_h = proof.clone();
    long_h.eval_proof.openings[1].leaves.extend([0u8; 16]);

    let mut short_trace = proof;
    short_trace.eval_proof.openings[0].leaves.pop();

    for forged in [long_h, short_trace] {
        let result = verify(&air, &instance, &config, &forged, LABEL);

        assert_eq!(
            result,
            Err(Rejection::Malformed(Error::Protocol {
                protocol: "fold",
                message: "opened leaves do not match the tree's leaf width",
            }))
        );
    }
}

#[test]
fn master_count_mismatch_rejected() {
    let (air, instance, config, proof) = multibus_proof(cfg());

    let mut short = proof.clone();
    short.eval_proof.masters.pop();

    let mut long = proof.clone();
    long.eval_proof.masters.push(F::ONE);

    let mut short_mask = proof.clone();
    short_mask.eval_proof.mask_masters.pop();

    let mut long_mask = proof;
    long_mask.eval_proof.mask_masters.push(F::ONE);

    for forged in [short, long, short_mask, long_mask] {
        let result = verify(&air, &instance, &config, &forged, LABEL);

        assert_eq!(result, Err(Rejection::PoolEval(PoolStage::Masters)));
    }
}

#[test]
fn master_or_fold_vector_tamper_rejected() {
    let (air, instance, config, proof) = multibus_proof(cfg());

    for k in 0..proof.eval_proof.masters.len() {
        let mut forged = proof.clone();
        forged.eval_proof.masters[k] += F::ONE;

        let outcome = verify(&air, &instance, &config, &forged, LABEL);

        assert_eq!(
            outcome,
            Err(Rejection::Fold(FoldStage::FinalClaim)),
            "master {k}"
        );
    }

    for k in 0..proof.eval_proof.mask_masters.len() {
        let mut forged = proof.clone();
        forged.eval_proof.mask_masters[k] += F::ONE;

        let outcome = verify(&air, &instance, &config, &forged, LABEL);

        assert_eq!(
            outcome,
            Err(Rejection::Fold(FoldStage::FinalClaim)),
            "mask master {k}"
        );
    }

    let mut bumped = proof.clone();
    bumped.eval_proof.fold_rounds[0] += F::ONE;

    let outcome = verify(&air, &instance, &config, &bumped, LABEL);

    assert_eq!(outcome, Err(Rejection::Fold(FoldStage::FinalClaim)));

    let mut truncated = proof;
    truncated.eval_proof.fold_rounds.pop();

    let result = verify(&air, &instance, &config, &truncated, LABEL);

    assert_eq!(result, Err(Rejection::Fold(FoldStage::Layout)));
}

#[test]
fn unreached_layer_node_tamper_rejected() {
    let (air, instance, config, proof) = multibus_proof(layer_gap_cfg());

    let mut trace = proof.clone();
    let unreached = &mut trace.eval_proof.openings[0].multiproof.unreached;

    assert!(!unreached.is_empty());

    unreached[0] ^= 1;

    let mut h = proof;
    let unreached = &mut h.eval_proof.openings[1].multiproof.unreached;

    assert!(!unreached.is_empty());

    unreached[0] ^= 1;

    for forged in [trace, h] {
        let outcome = verify(&air, &instance, &config, &forged, LABEL);

        assert_eq!(outcome, Err(Rejection::Fold(FoldStage::Multiproof)));
    }
}

#[test]
fn unreached_section_off_derived_count_rejected() {
    let (air, instance, config, proof) = multibus_proof(layer_gap_cfg());

    assert!(!proof.eval_proof.openings[0].multiproof.unreached.is_empty());

    let mut extra = proof.clone();
    extra.eval_proof.openings[0]
        .multiproof
        .unreached
        .extend_from_slice(&[0u8; NODE_BYTES]);

    let mut short = proof;
    let unreached = &mut short.eval_proof.openings[0].multiproof.unreached;

    unreached.truncate(unreached.len() - NODE_BYTES);

    for forged in [extra, short] {
        let outcome = verify(&air, &instance, &config, &forged, LABEL);

        assert_eq!(outcome, Err(Rejection::Fold(FoldStage::Multiproof)));
    }
}

#[test]
fn eval_skip_round_rejected() {
    let (air, instance, config, mut proof) = multibus_proof(cfg());

    assert!(proof.eval_proof.sumcheck_proof.skip.is_empty());

    proof.eval_proof.sumcheck_proof.skip.push(F::ONE);

    let outcome = verify(&air, &instance, &config, &proof, LABEL);

    assert_eq!(outcome, Err(Rejection::PoolEval(PoolStage::Degree)));
}

#[test]
fn opened_paths_verify_alone() {
    for (zero_knowledge, fixed_tree) in [(false, false), (true, false), (false, true)] {
        let (air, instance, config, proof) = multibus_proof(Config {
            zero_knowledge,
            fixed_tree,
            ..cfg()
        });

        let verified = verify_multibus(&air, &instance, &config, &proof).unwrap();

        let num_vars = instance.num_rows().trailing_zeros() as usize;
        let pool = fold_pool(&air, num_vars, &config);
        let fixed = fixed_tree.then(|| fixed_root(&air, &pool, num_vars));
        let layout = pool.layout();
        let queries = verified.fold_queries();
        let eval = &proof.eval_proof;

        let commits_fixed = layout
            .trees()
            .iter()
            .any(|tree| matches!(tree.kind, TreeKind::Polys(PolyKind::Fixed)));

        assert_eq!(commits_fixed, fixed_tree);
        assert_eq!(queries.len(), layout.num_queries());
        assert_eq!(layout.trees().len(), eval.openings.len());

        for (tree, opening) in layout.trees().iter().zip(&eval.openings) {
            let (root, tag) = match tree.kind {
                TreeKind::Polys(PolyKind::Trace) => (proof.trace_root.as_slice(), Tag::PoolLeaf),
                TreeKind::Polys(PolyKind::Helper | PolyKind::Mask) => {
                    (proof.h_root.as_deref().unwrap(), Tag::PoolLeaf)
                }
                TreeKind::Polys(PolyKind::Fixed) => (fixed.as_deref().unwrap(), Tag::PoolLeaf),
                TreeKind::Round(c) => (
                    &eval.round_roots[(c - 1) * NODE_BYTES..c * NODE_BYTES],
                    Tag::RoundLeaf,
                ),
            };

            let root = <DefaultHasher as Hasher>::Digest::from_slice(root).unwrap();
            let positions = layout.opened_positions(tree.open_round, queries).unwrap();

            let leaves: Vec<_> = positions
                .iter()
                .zip(opening.leaves.chunks_exact(tree.leaf_bytes))
                .map(|(&index, leaf)| (index, hash_symbol_leaf::<DefaultHasher>([leaf], tag)))
                .collect();

            let expansion = MerkleTree::<F, DefaultHasher>::expand_batch(
                &root,
                1 << tree.depth,
                queries.len(),
                &leaves,
                &opening.multiproof,
                layout.merkle_arity(),
            )
            .unwrap();

            let opened: Vec<usize> = expansion.paths().map(|(index, _)| index).collect();

            assert_eq!(opened, positions, "{:?}", tree.kind);

            for ((index, path), &(_, leaf)) in expansion.paths().zip(&leaves) {
                assert!(
                    MerkleTree::<F, DefaultHasher>::verify(
                        &root,
                        leaf,
                        index,
                        path,
                        layout.merkle_arity()
                    ),
                    "{:?} leaf {index}",
                    tree.kind
                );
            }
        }
    }
}
