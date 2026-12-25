// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use hekate_aes::{Aes128Chiplet, Aes256Chiplet};
use hekate_core::config::Config;
use hekate_core::errors;
use hekate_core::ligero::LinearChallenges;
use hekate_crypto::DefaultHasher;
use hekate_crypto::transcript::Transcript;
use hekate_gadgets::chiplets::modmul::{
    PALLAS_P, PALLAS_Q, PRODUCT_64, PRODUCT_768, PRODUCT_7040, RSA_2048, RSA_3072, RSA_4096,
};
use hekate_gadgets::{IntArithmeticChiplet, ModmulChiplet, ModmulParams, RamChiplet, RomChiplet};
use hekate_keccak::KeccakChiplet;
use hekate_math::{Block256, Flat, HardwareField, TowerField};
use hekate_pqc::mldsa::{MlDsaChiplet, MlDsaParams};
use hekate_pqc::mlkem::{MlKemCall, MlKemChiplet, MlKemParams};
use hekate_program::chiplet::ChipletDef;
use hekate_program::expander::RingSwitchPlan;
use hekate_program::fold_pool::FoldPool;
use hekate_program::linearized::{RingGadget, chain_rows};
use hekate_program::outer::{
    BusColumnRow, ConsistencyInputs, EvalRecord, LevelRecord, LevelSums, OuterLayout,
    OuterStatement, PRODUCT_SUMCHECK_DEGREE, TableRecord, TableShape, assemble, linear_weights,
    linear_weights_of_rows, statement_rows, table_plan,
};
use hekate_program::permutation::{
    BusFraction, BusKind, Slot, bus_columns, bus_groups, h_planes, plane_basis,
};
use hekate_program::predicate::{LevelEntry, Unknown, level_rounds};
use hekate_sha2::Sha256Chiplet;

const NUM_ROWS: usize = 256;
const KEM_CALLS: [MlKemCall; 3] = [MlKemCall::KeyGen, MlKemCall::Encaps, MlKemCall::Decaps];

type F = Block256;
type Snapshot = (&'static str, errors::Result<Vec<ChipletDef<F>>>);

fn mix(seed: u128) -> Flat<F> {
    F::from(
        seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .wrapping_add(0x51ed_2701),
    )
    .to_hardware()
}

fn shipped_tables() -> Vec<Snapshot> {
    vec![
        (
            "KeccakChiplet",
            ChipletDef::from_air(&KeccakChiplet::new(NUM_ROWS, 4)).map(|d| vec![d]),
        ),
        (
            "RamChiplet",
            ChipletDef::from_air(&RamChiplet::new(NUM_ROWS, NUM_ROWS)).map(|d| vec![d]),
        ),
        (
            "RomChiplet",
            ChipletDef::from_air(&RomChiplet::new(NUM_ROWS, NUM_ROWS)).map(|d| vec![d]),
        ),
        (
            "IntArithmeticChiplet",
            ChipletDef::from_air(&IntArithmeticChiplet::new(32, NUM_ROWS, NUM_ROWS).unwrap())
                .map(|d| vec![d]),
        ),
        (
            "Aes128Chiplet",
            Aes128Chiplet::new(NUM_ROWS, NUM_ROWS, 4).unwrap().defs(),
        ),
        (
            "Aes256Chiplet",
            Aes256Chiplet::new(NUM_ROWS, NUM_ROWS, 4).unwrap().defs(),
        ),
        (
            "Sha256Chiplet",
            Sha256Chiplet::<F>::new(NUM_ROWS, 4, 4)
                .and_then(|c| c.def())
                .map(|d| vec![d]),
        ),
        ("ModmulRsa2048", modmul(RSA_2048)),
        ("ModmulRsa3072", modmul(RSA_3072)),
        ("ModmulRsa4096", modmul(RSA_4096)),
        ("ModmulPallasP", modmul(PALLAS_P)),
        ("ModmulPallasQ", modmul(PALLAS_Q)),
        ("ModmulProduct64", modmul(PRODUCT_64)),
        ("ModmulProduct768", modmul(PRODUCT_768)),
        ("ModmulProduct7040", modmul(PRODUCT_7040)),
        ("ML-DSA-44", dsa(MlDsaParams::ML_DSA_44)),
        ("ML-DSA-65", dsa(MlDsaParams::ML_DSA_65)),
        ("ML-DSA-87", dsa(MlDsaParams::ML_DSA_87)),
        ("ML-KEM-512", kem(MlKemParams::ML_KEM_512)),
        ("ML-KEM-768", kem(MlKemParams::ML_KEM_768)),
        ("ML-KEM-1024", kem(MlKemParams::ML_KEM_1024)),
    ]
}

fn dsa(params: MlDsaParams) -> errors::Result<Vec<ChipletDef<F>>> {
    MlDsaChiplet::<F>::new(params, &[32])?.defs()
}

fn kem(params: MlKemParams) -> errors::Result<Vec<ChipletDef<F>>> {
    MlKemChiplet::<F>::new(params, &KEM_CALLS)?.defs()
}

fn modmul(params: ModmulParams) -> errors::Result<Vec<ChipletDef<F>>> {
    Ok(vec![ModmulChiplet::new(params, 1)?.def()?])
}

/// Record over `def`'s AST, bus specs and fixed pins with
/// random masked values, its pads from `base` on and its
/// claims from `claims_first` on; returns the next free pad.
fn record<'d>(
    def: &'d ChipletDef<F>,
    levels: &'d [Vec<LevelEntry>],
    shape: TableShape,
    next_slots: &[Option<usize>],
    blind_units: usize,
    base: u32,
    claims_first: u32,
) -> (TableRecord<'d, F>, u32) {
    let statics = def.statics();
    let seed = base as u128;

    let half = shape.eval_claims() as u32;
    let planes = h_planes::<F>();

    let sums_pad = base + shape.h_columns() as u32;
    let mask_pad = sums_pad + shape.bus_columns as u32;

    let fraction = |k: usize| {
        let spec = &statics.specs[k].1;

        BusFraction {
            slots: spec
                .slots()
                .enumerate()
                .filter_map(|(j, slot)| match slot {
                    Slot::Column(c) => Some((c as u32, mix(seed + 1000 * k as u128 + j as u128))),
                    _ => None,
                })
                .collect(),
            constant: mix(seed + 30 + k as u128),
            selector: spec.selector.map(|s| s as u32),
            recv_selector: spec.recv_selector.map(|s| s as u32),
        }
    };

    let mut buses = Vec::new();
    let mut claimed_sums = Vec::new();
    let mut first_wire = shape.product_levels as u32;

    for (c, column) in bus_columns(statics.specs, shape.sumcheck_degree)
        .iter()
        .enumerate()
    {
        let group = column.group(statics.specs);
        let plane = |j: usize| (planes * c + j) as u32;

        claimed_sums.push((group, sums_pad + c as u32, mix(seed + 90 + c as u128)));

        let second = column.second.map(fraction);

        let wires = match &second {
            None => 1,
            Some(f) if f.selector_claimed() => 3,
            Some(_) => 2,
        };

        buses.push(BusColumnRow {
            h_pads: (0..planes).map(|j| base + plane(j)).collect(),
            h_masked: (0..planes)
                .map(|j| mix(seed + 10 + plane(j) as u128))
                .collect(),
            first: fraction(column.first),
            second,
            eq_lookup: match column.kind {
                BusKind::Permutation => Flat::from_raw(F::ONE),
                BusKind::Lookup => mix(seed + 20 + c as u128),
            },
            first_wire,
        });

        first_wire += wires;
    }

    assert_eq!(first_wire as usize, shape.mul_wires());

    let mut record = TableRecord {
        ast: statics.ast,
        products: Vec::new(),
        consistency: ConsistencyInputs {
            claims_first,
            eq_zc: mix(seed + 1),
            alpha: mix(seed + 2),
            planes: plane_basis::<F>().unwrap(),
            boundary: statics
                .boundary
                .iter()
                .enumerate()
                .map(|(i, bc)| {
                    (
                        bc.col_idx as u32,
                        mix(seed + 50 + i as u128),
                        mix(seed + 60),
                    )
                })
                .collect(),
            telescope: (0..blind_units)
                .map(|k| {
                    let b = shape.num_columns + k;

                    (b as u32, half + next_slots[b].unwrap() as u32)
                })
                .collect(),
            buses,
            val_final_form: (0..3)
                .map(|j| (Unknown::Pad(mask_pad + j), mix(seed + 70 + j as u128)))
                .collect(),
            val_final_masked: mix(seed + 5),
        },
        fixed: statics
            .fixed
            .iter()
            .map(|fc| {
                let col = fc.col_idx as u32;

                (col, mix(seed + 80 + col as u128))
            })
            .collect(),
        claimed_sums,
        bindings: Vec::new(),
        next_slots: next_slots.to_vec(),
        shape,
    };

    let mut pad = mask_pad + 3;
    for (l, entries) in levels.iter().enumerate() {
        let s = seed + 2000 + 100 * l as u128;

        let sums = (l > 0).then(|| {
            let first = pad;

            pad += 2;

            LevelSums {
                pad: first,
                masked: [mix(s + 1), mix(s + 2)],
                tau: mix(s + 3),
            }
        });

        let rounds = level_rounds(entries.len());
        let round_first = pad;

        pad += (PRODUCT_SUMCHECK_DEGREE * rounds) as u32;

        record.products.push(LevelRecord {
            entries,
            challenges: (0..rounds as u128).map(|i| mix(s + 10 + i)).collect(),
            round_first,
            claim_masked: mix(s + 4),
            sums,
        });
    }

    assert_eq!(record.products.len(), shape.product_levels);

    (record, pad)
}

/// The pool's eval record with random masked values,
/// its pads from `base` on and its gadget's wires
/// from `first_wire` on; returns the next free pad.
fn eval(subfield_units: bool, base: u32, first_wire: u32) -> (EvalRecord<F>, u32) {
    let seed = base as u128;

    let mut mask_form: Vec<(Unknown, Flat<F>)> = (0..3)
        .map(|j| (Unknown::Pad(base + j), mix(seed + 30 + j as u128)))
        .collect();

    let next_pad = base + mask_form.len() as u32;

    let gadget = subfield_units.then(|| {
        let entries = (0..4)
            .map(|claim| (claim, mix(seed + 40 + claim as u128), claim as usize % 2))
            .collect();

        let mu = (0..2u128)
            .map(|k| {
                (0..F::BITS as u128)
                    .map(|j| mix(seed + 100 + 200 * k + j))
                    .collect()
            })
            .collect();

        RingGadget::new(entries, mu, first_wire).unwrap()
    });

    if let Some(gadget) = &gadget {
        mask_form.extend(gadget.delta_form());
    }

    let record = EvalRecord {
        mask_form,
        claim_masked: mix(seed + 6),
        fin: mix(seed + 7),
        gadget,
    };

    (record, next_pad)
}

#[test]
fn reverse_pass_reproduces_assembled_weights_on_shipped_tables() {
    let config = Config::prod();
    let blind_units = config.blind_units();
    let num_vars = NUM_ROWS.trailing_zeros() as usize;
    let field_bits = size_of::<F>() * 8;

    for (label, snapshot) in shipped_tables() {
        let defs = match snapshot {
            Ok(defs) => defs,
            Err(e) => panic!("{label}: snapshot rejected: {e}"),
        };

        let shapes: Vec<TableShape> = defs
            .iter()
            .map(|def| TableShape::from_air(def, &def.statics()).unwrap())
            .collect();

        let plans: Vec<RingSwitchPlan> = defs
            .iter()
            .zip(&shapes)
            .map(|(def, shape)| table_plan(def, &def.statics(), shape, &config).unwrap())
            .collect();

        let heights: Vec<(&RingSwitchPlan, usize)> = plans.iter().map(|p| (p, num_vars)).collect();
        let pool = FoldPool::new(&heights, &config).unwrap();

        let levels: Vec<_> = defs.iter().map(|def| def.statics().levels()).collect();

        let mut records = Vec::with_capacity(defs.len());
        let mut base = 0;
        let mut claims = 0;

        let tables = defs.iter().zip(&levels).zip(&shapes).zip(pool.tables());
        for (((def, levels), shape), layout) in tables {
            let slots = layout.plan.next_slots();
            let shape = shape.at(layout);

            let (table, next) = record(def, levels, shape, slots, blind_units, base, claims);

            records.push(table);

            base = next;
            claims += shape.claims() as u32;
        }

        let subfield_units = records.iter().any(|r| r.shape.subfield_units);
        let table_wires: usize = records.iter().map(|r| r.shape.mul_wires()).sum();

        let table_rows: usize = records
            .iter()
            .map(|r| {
                let held = TableShape {
                    binding_rows: r.bindings.len(),
                    ..r.shape
                };

                held.affine_rows()
            })
            .sum();

        let (eval, next) = eval(subfield_units, base, table_wires as u32);

        let (gadget_wires, eval_rows) = match subfield_units {
            true => (F::BITS - 1, 1 + chain_rows::<F>()),
            false => (0, 1),
        };

        let groups = bus_groups(defs.iter().map(|def| def.statics().specs));

        let statement = OuterStatement {
            masked_scalars: next as usize,
            claims: claims as usize,
            mul_wires: table_wires + gadget_wires,
            affine_rows: table_rows + eval_rows + groups,
        };

        let geom = config
            .outer_geom(
                statement.masked_scalars,
                statement.claims,
                statement.mul_wires,
                field_bits,
            )
            .unwrap();

        let layout = OuterLayout::new(&geom, &statement).unwrap();

        let rows = statement_rows(&records, &eval, &statement).unwrap();
        let assembled = assemble(&records, &eval, &statement).unwrap();

        assert_eq!(assembled.affine.len(), rows, "{label}");

        let mut transcript = Transcript::<DefaultHasher>::new(b"statement-weights");
        let challenges = LinearChallenges::draw(&mut transcript, rows).unwrap();

        let got = linear_weights(&layout, &statement, &records, &eval, &challenges).unwrap();
        let want = linear_weights_of_rows(&layout, &assembled, &challenges).unwrap();

        assert_eq!(got.rows(), want.rows(), "{label}");
        assert_eq!(got.weights(), want.weights(), "{label}");
        assert_eq!(got.target(), want.target(), "{label}");
    }
}
