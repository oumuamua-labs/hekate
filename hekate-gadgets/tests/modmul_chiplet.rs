// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use hekate_core::config::Config;
use hekate_core::errors::Error;
use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder};
use hekate_gadgets::chiplets::modmul::{
    Modulus, PALLAS_P, PALLAS_P_MODULUS, PALLAS_Q, PALLAS_Q_MODULUS, PRODUCT_64, PRODUCT_768,
    PRODUCT_7040, RSA_2048, RSA_3072, RSA_4096,
};
use hekate_gadgets::{ModmulCall, ModmulChiplet, ModmulParams, ModmulRequest};
use hekate_math::{Bit, Block256, TowerField};
use hekate_program::circuit::{Circuit, CircuitProgram};
use hekate_program::expander::ExpansionEntry;
use hekate_program::{Air, FixedShape, ProgramInstance, ProgramWitness};
use hekate_scribble::{MutationKind, ScribbleConfig, assert_all_caught_all_targets};
use hekate_sdk::preflight::{TableId, preflight};
use hekate_testkit::cell::{bit_rows, set_bit, xor_b32};
use hekate_testkit::fault::Fault;
use hekate_testkit::verdict::{assert_rejected, assert_verifies};

type F = Block256;

/// `R = pow(S, 65537, N)` from CPython's `pow`, `random.seed(20260911)`.
#[rustfmt::skip]
const N: [u32; RSA_2048.words] = [
    0xcf15a761, 0x9a82b719, 0x5cb61f8e, 0x03e92daa,
    0x72d5f70d, 0xe4f190b1, 0x175e869b, 0xa99aba73,
    0xebf57857, 0x2c7e3121, 0x813898f6, 0xd18004ee,
    0x68e2a888, 0x52a46bec, 0x7d2dfaf7, 0x40b801c3,
    0x22cac669, 0x918e832a, 0xc319a980, 0x45044e00,
    0xc0979096, 0x8142e55c, 0x165ffd4f, 0x6ff16c0c,
    0x608c5982, 0x1f154fc1, 0x97d2f980, 0x8905d6f2,
    0xa732080a, 0xcd271ab5, 0xf2ba6ed7, 0x817fbeab,
    0x7c5d45a5, 0xaf691825, 0x9eb8884c, 0x8c834a46,
    0xbb70ef68, 0xb9a3fc36, 0x9b35b98d, 0x5153fd41,
    0x74c9025c, 0x0ec8abe5, 0xf747adc1, 0x6a4c422a,
    0xc0c39a56, 0xa155acde, 0xcda82707, 0xc2b9fd18,
    0x289ef76b, 0x6bacb5b8, 0xed0a08c3, 0xf29100a3,
    0x23677dd1, 0xdbbdfda2, 0x952fdfe8, 0x610904ee,
    0x06607b5e, 0x47a5802b, 0xaa5e5a73, 0xe9df4ead,
    0xe2135545, 0xa5f14445, 0x0e361d03, 0x8fd5da91,
];

#[rustfmt::skip]
const S: [u32; RSA_2048.words] = [
    0x6d45c8c3, 0x25812b9b, 0x33e57098, 0x29813ced,
    0xbc75fe20, 0x1f46bf7c, 0xad1af473, 0xf3257bad,
    0x6cb538a2, 0xe3df1fda, 0x0d1c0f05, 0x64e412c2,
    0x3f9f681e, 0x954fbd5f, 0xfd836bba, 0xef019957,
    0x6bfe120f, 0x17a3d2cc, 0xc79795c9, 0x642636c2,
    0xef2032b5, 0xf78206cf, 0x927e56f6, 0x3a0f0d1b,
    0xce6e7cd6, 0xb79a7944, 0x2b5dbfe4, 0x92f70f4b,
    0x071f4e74, 0x1cda0d2a, 0x6998aceb, 0x463e29ca,
    0x1602f718, 0x4665336d, 0x12875775, 0xb4e304dc,
    0x7dd1caa6, 0x703f79a3, 0x419b29a7, 0x284e41c9,
    0x5737eff9, 0x77490bb2, 0xba0d832b, 0x3ebc1585,
    0x2775b4f9, 0xf54618ef, 0x868d15f6, 0x99a6e0f7,
    0x16767ed3, 0x49f64bb9, 0x9265838c, 0x60b4fd35,
    0x677919ee, 0x34b43fd1, 0xd4f47315, 0xb596c45e,
    0x4c044463, 0xf78703cf, 0x1a3c6f25, 0x963f9414,
    0x49fab4e3, 0xc28b2a14, 0xf778ad20, 0x2059ef86,
];

#[rustfmt::skip]
const R: [u32; RSA_2048.words] = [
    0x3b6597f5, 0xc2c81f7b, 0xcbf46aa2, 0xa2462c14,
    0x8023ef5e, 0x36c52b92, 0xd0baedcb, 0xc2dda1d3,
    0x1e83a702, 0x657d267b, 0xc1ba9909, 0x2dff540d,
    0x3ea46713, 0x296dcfb5, 0xc67cc521, 0x0b575f8c,
    0x4f450e50, 0xf06d6ed3, 0x70219d9c, 0xf022658e,
    0x483ec1f6, 0xf52bab4b, 0x3b43099f, 0xe50b76de,
    0x76dcf70c, 0x26b57ff4, 0x879110ef, 0x534b51f0,
    0x4475526a, 0x8c64b7e5, 0x35af90e3, 0xf4f72d2f,
    0xa0fff1fb, 0x85a23410, 0xfa6e9984, 0xa0c00f9f,
    0x8343fdc6, 0x7e91a3ae, 0x2ff6a24d, 0x59477d9b,
    0x99cd3d88, 0x18c1ddf9, 0x2855ad24, 0xd3f2ef22,
    0xd973d58d, 0x541a1ea4, 0x60498be8, 0x6e5b2226,
    0x3de165bd, 0x8e43fcf7, 0x55035fc1, 0x372e0652,
    0xdc3e474a, 0x74f42f0b, 0x7928e6bf, 0x767b5182,
    0xe9c7e8ab, 0xea2da551, 0x7e8a8bbf, 0xf6d31bb3,
    0x88a5a28b, 0x53beccb1, 0x57592cea, 0x77bd87d4,
];

const SEED: u64 = 0x9e37_79b9_7f4a_7c15;

struct Statement {
    params: ModmulParams,
    program: CircuitProgram<F>,
    chiplet: ModmulChiplet,
    request: ModmulRequest,
    calls: Vec<ModmulCall>,
    host_rows: usize,
}

fn statement(params: ModmulParams, calls: Vec<ModmulCall>) -> Statement {
    let chiplet = ModmulChiplet::new(params, calls.len()).unwrap();
    let host_rows = calls.len().next_power_of_two().max(2);

    let mut cx = Circuit::<F>::new("ModmulHost", host_rows).unwrap();

    let request = ModmulRequest::declare(&mut cx, &params, 0);
    let active = cx.column(ColumnType::Bit);

    cx.fix(
        active,
        FixedShape::Cadence {
            stride: 1,
            count: calls.len(),
            origin: 0,
            values: vec![F::ONE],
        },
    );

    request.connect(&mut cx, active).unwrap();
    cx.attach(chiplet.def().unwrap());

    let program = cx.compile().unwrap();

    assert_eq!(program.column_layout(), host_layout(&params).as_slice());

    Statement {
        params,
        program,
        chiplet,
        request,
        calls,
        host_rows,
    }
}

fn host_layout(params: &ModmulParams) -> Vec<ColumnType> {
    let mut layout = ModmulRequest::layout(params);

    layout.push(ColumnType::Bit);

    layout
}

fn host_trace(st: &Statement) -> ColumnTrace {
    let active = ModmulRequest::columns(&st.params);
    let num_vars = st.host_rows.trailing_zeros() as usize;

    let mut tb = TraceBuilder::new(&host_layout(&st.params), num_vars).unwrap();

    for (row, call) in st.calls.iter().enumerate() {
        st.request.write(&mut tb, row, call).unwrap();
        tb.set_bit(active, row, Bit::ONE).unwrap();
    }

    tb.build()
}

fn witness(host: ColumnTrace, chiplet: ColumnTrace) -> ProgramWitness<F> {
    ProgramWitness::new(host).with_chiplets(vec![chiplet])
}

fn honest(st: &Statement) -> (ProgramInstance<F>, ProgramWitness<F>) {
    (
        ProgramInstance::new(st.host_rows, Vec::new()),
        witness(host_trace(st), st.chiplet.trace(&st.calls).unwrap()),
    )
}

fn random_words(state: &mut u64, count: usize) -> Vec<u32> {
    (0..count)
        .map(|_| {
            *state ^= *state << 13;
            *state ^= *state >> 7;
            *state ^= *state << 17;

            (*state >> 32) as u32
        })
        .collect()
}

fn public_modulus(params: &ModmulParams, state: &mut u64) -> Vec<u32> {
    let mut modulus = random_words(state, params.words);

    modulus[params.words - 1] |= 1 << 31;

    modulus
}

fn edges(modulus: &[u32]) -> [Vec<u32>; 4] {
    let words = modulus.len();

    let mut one = vec![0; words];
    one[0] = 1;

    let mut below = modulus.to_vec();
    let mut borrow = true;

    for word in below.iter_mut() {
        let (diff, out) = word.overflowing_sub(u32::from(borrow));

        *word = diff;
        borrow = out;
    }

    [vec![0; words], one, below, vec![u32::MAX; words]]
}

fn product_edges(words: usize) -> [Vec<u32>; 3] {
    let mut one = vec![0; words];
    one[0] = 1;

    [vec![0; words], one, vec![u32::MAX; words]]
}

fn calls(params: &ModmulParams, modulus: &[u32], random: usize) -> Vec<ModmulCall> {
    let edges = match params.modulus {
        Modulus::Unreduced => product_edges(params.words).to_vec(),
        Modulus::Fixed(_) | Modulus::Public => edges(modulus).to_vec(),
    };

    let mut state = SEED;
    let mut pairs: Vec<(Vec<u32>, Vec<u32>)> = edges
        .iter()
        .flat_map(|x| edges.iter().map(move |y| (x.clone(), y.clone())))
        .collect();

    for _ in 0..random {
        let x = random_words(&mut state, params.words);
        let y = random_words(&mut state, params.words);

        pairs.push((x, y));
    }

    pairs
        .iter()
        .map(|(x, y)| ModmulCall::new(params, x, y, modulus).unwrap())
        .collect()
}

fn pow(params: &ModmulParams, modulus: &[u32], base: &[u32], exponent: &[u32]) -> Vec<u32> {
    let mut acc = vec![0u32; params.words];
    acc[0] = 1;

    for bit in (0..32 * exponent.len()).rev() {
        acc = ModmulCall::new(params, &acc, &acc, modulus)
            .unwrap()
            .result()
            .to_vec();

        if (exponent[bit / 32] >> (bit % 32)) & 1 == 1 {
            acc = ModmulCall::new(params, &acc, base, modulus)
                .unwrap()
                .result()
                .to_vec();
        }
    }

    acc
}

fn reference_product(x: &[u32], y: &[u32]) -> Vec<u32> {
    let halves = |words: &[u32]| -> Vec<u64> {
        words
            .iter()
            .flat_map(|&word| [u64::from(word & 0xffff), u64::from(word >> 16)])
            .collect()
    };

    let (a, b) = (halves(x), halves(y));

    let mut acc = vec![0u64; a.len() + b.len()];
    for (i, &ai) in a.iter().enumerate() {
        for (j, &bj) in b.iter().enumerate() {
            acc[i + j] += ai * bj;
        }
    }

    let mut carry = 0;
    for half in acc.iter_mut() {
        let value = *half + carry;

        *half = value & 0xffff;
        carry = value >> 16;
    }

    acc.as_chunks::<2>()
        .0
        .iter()
        .map(|&[low, high]| (low | high << 16) as u32)
        .collect()
}

fn assert_proves(params: ModmulParams, modulus: &[u32], random: usize) {
    let st = statement(params, calls(&params, modulus, random));
    let (instance, witness) = honest(&st);

    assert_verifies(&st.program, (&instance, &witness), &Config::dev());
}

fn assert_scribbled(params: ModmulParams, modulus: &[u32]) {
    let st = statement(params, calls(&params, modulus, 0));
    let (instance, witness) = honest(&st);

    let selectors = ScribbleConfig::default().mutations([MutationKind::FlipSelector]);

    for config in [ScribbleConfig::default(), selectors] {
        assert_all_caught_all_targets(&st.program, &instance, &witness, config.cases(64));
    }
}

fn unrequested(params: ModmulParams, modulus: &[u32]) -> (Statement, ProgramWitness<F>, usize) {
    let random = |count: usize| {
        let mut pool = calls(&params, modulus, 4);
        let mut random = pool.split_off(pool.len() - 4);

        random.truncate(count);

        random
    };

    let rows = |calls| ModmulChiplet::new(params, calls).unwrap().num_rows();
    let requested = (1..4)
        .find(|&calls| rows(calls) == rows(calls + 1))
        .unwrap();

    let st = statement(params, random(requested));
    let served = ModmulChiplet::new(params, requested + 1).unwrap();
    let honest = st.chiplet.trace(&st.calls).unwrap();

    let mut chiplet = served.trace(&random(requested + 1)).unwrap();
    for col in fixed_physical(&st.chiplet) {
        for row in 0..st.chiplet.num_rows() {
            set_bit(&mut chiplet, col, row, Bit::ZERO);
        }

        for row in bit_rows(&honest, col) {
            set_bit(&mut chiplet, col, row, Bit::ONE);
        }
    }

    let forged = witness(host_trace(&st), chiplet);

    (st, forged, served.emit_row(requested))
}

fn fixed_physical(chiplet: &ModmulChiplet) -> Vec<usize> {
    let def = chiplet.def().unwrap();
    let entries = def.virtual_expander().unwrap().expansion_entries();
    let fixed: Vec<usize> = def.fixed_columns().iter().map(|pin| pin.col_idx).collect();

    virtual_columns(&entries, def.column_layout().len())
        .iter()
        .enumerate()
        .filter(|(_, virts)| virts.iter().all(|virt| fixed.contains(virt)))
        .map(|(col, _)| col)
        .collect()
}

fn virtual_columns(entries: &[ExpansionEntry], columns: usize) -> Vec<Vec<usize>> {
    let mut virts = vec![Vec::new(); columns];
    let mut physical = 0;
    let mut next = 0;

    for entry in entries {
        let (start, count, width) = match *entry {
            ExpansionEntry::ExpandBits { count, storage } => {
                physical += count;

                (physical - count, count, storage.byte_size() * 8)
            }
            ExpansionEntry::PassThrough { count, .. } | ExpansionEntry::ControlBits { count } => {
                physical += count;

                (physical - count, count, 1)
            }
            ExpansionEntry::ReusePassThrough {
                phy_col_start,
                count,
                ..
            } => (phy_col_start, count, 1),
            ExpansionEntry::ReuseExpandBits {
                phy_col_start,
                count,
                storage,
            } => (phy_col_start, count, storage.byte_size() * 8),
        };

        for col in &mut virts[start..start + count] {
            col.extend(next..next + width);

            next += width;
        }
    }

    virts
}

#[test]
fn rsa2048_pow_reference() {
    assert_eq!(pow(&RSA_2048, &N, &S, &[65537]), R);
}

#[test]
fn pallas_fermat() {
    for (params, modulus) in [(PALLAS_P, PALLAS_P_MODULUS), (PALLAS_Q, PALLAS_Q_MODULUS)] {
        let mut exponent = modulus;
        exponent[0] -= 1;

        let one = &edges(&modulus)[1];

        let mut state = SEED;
        for _ in 0..3 {
            let base = random_words(&mut state, params.words);

            assert_eq!(&pow(&params, &modulus, &base, &exponent), one);
        }
    }
}

#[test]
fn edge_identities() {
    let mut state = SEED;

    let rsa3072 = public_modulus(&RSA_3072, &mut state);
    let rsa4096 = public_modulus(&RSA_4096, &mut state);

    let tables: [(ModmulParams, &[u32]); 5] = [
        (PALLAS_P, &PALLAS_P_MODULUS),
        (PALLAS_Q, &PALLAS_Q_MODULUS),
        (RSA_2048, &N),
        (RSA_3072, &rsa3072),
        (RSA_4096, &rsa4096),
    ];

    for (params, modulus) in tables {
        let [zero, one, below, ones] = edges(modulus);

        let product = |x: &[u32], y: &[u32]| {
            ModmulCall::new(&params, x, y, modulus)
                .unwrap()
                .result()
                .to_vec()
        };

        assert_eq!(product(&zero, &ones), zero);
        assert_eq!(product(&one, &below), below);
        assert_eq!(product(&below, &below), one);

        let reduced = product(&ones, &one);

        assert_eq!(product(&ones, &ones), product(&reduced, &reduced));
    }
}

#[test]
fn foreign_modulus_rejected() {
    let x = vec![1u32; PALLAS_P.words];
    assert!(ModmulCall::new(&PALLAS_P, &x, &x, &PALLAS_Q_MODULUS).is_err());
}

#[test]
fn short_public_modulus_rejected() {
    let mut modulus = N;
    modulus[RSA_2048.words - 1] &= !(1 << 31);

    assert!(ModmulCall::new(&RSA_2048, &S, &S, &modulus).is_err());
}

#[test]
fn table_heights() {
    let rows = |params, calls| ModmulChiplet::new(params, calls).unwrap().num_rows();

    assert_eq!(rows(RSA_2048, 17), 512);
    assert_eq!(rows(RSA_2048, 22), 512);
    assert_eq!(rows(RSA_2048, 23), 1024);
    assert_eq!(rows(RSA_3072, 17), 1024);
    assert_eq!(rows(RSA_4096, 17), 1024);
    assert_eq!(rows(PALLAS_P, 8192), 8192);
}

#[test]
fn degree_within_budget() {
    let presets = [
        PALLAS_P,
        PALLAS_Q,
        RSA_2048,
        RSA_3072,
        RSA_4096,
        PRODUCT_64,
        PRODUCT_768,
        PRODUCT_7040,
    ];

    for params in presets {
        let chiplet = ModmulChiplet::new(params, 1).unwrap();
        let degree = chiplet.plan().degree();

        assert!(degree <= params.degree);
        assert_eq!(chiplet.program().constraint_ast().max_degree(), degree);
    }
}

#[test]
fn pallas_p_proof_verifies() {
    assert_proves(PALLAS_P, &PALLAS_P_MODULUS, 48);
}

#[test]
fn pallas_q_proof_verifies() {
    assert_proves(PALLAS_Q, &PALLAS_Q_MODULUS, 48);
}

#[test]
fn rsa2048_proof_verifies() {
    assert_proves(RSA_2048, &N, 6);
}

#[test]
fn rsa3072_proof_verifies() {
    let modulus = public_modulus(&RSA_3072, &mut SEED.clone());
    assert_proves(RSA_3072, &modulus, 4);
}

#[test]
fn rsa4096_proof_verifies() {
    let modulus = public_modulus(&RSA_4096, &mut SEED.clone());
    assert_proves(RSA_4096, &modulus, 6);
}

#[test]
fn flipped_result_rejected() {
    let tables = [
        (PALLAS_P, &PALLAS_P_MODULUS[..]),
        (RSA_2048, &N[..]),
        (PRODUCT_768, &[][..]),
    ];

    for (params, modulus) in tables {
        let st = statement(params, calls(&params, modulus, 1));
        for word in [0, st.request.result.len() - 1] {
            let mut host = host_trace(&st);
            let mut chiplet = st.chiplet.trace(&st.calls).unwrap();

            xor_b32(&mut host, st.request.result.at(word).index(), 0, 1);
            xor_b32(
                &mut chiplet,
                st.chiplet.result_column(word),
                st.chiplet.emit_row(0),
                1,
            );

            let (honest_instance, honest_witness) = honest(&st);
            let instance = ProgramInstance::new(st.host_rows, Vec::new());
            let forged = witness(host, chiplet);

            let fault = Fault {
                constraint_tables: &[TableId::Chiplet(0)],
                ..Fault::NONE
            };

            assert_rejected(
                &st.program,
                (&honest_instance, &honest_witness),
                (&instance, &forged),
                fault,
                &Config::dev(),
            );
        }
    }
}

#[test]
fn forged_host_result_rejected() {
    let tables = [
        (PALLAS_P, &PALLAS_P_MODULUS[..]),
        (RSA_2048, &N[..]),
        (PRODUCT_768, &[][..]),
    ];

    for (params, modulus) in tables {
        let st = statement(params, calls(&params, modulus, 1));

        let mut host = host_trace(&st);

        xor_b32(&mut host, st.request.result.at(0).index(), 0, 1);

        let (honest_instance, honest_witness) = honest(&st);
        let instance = ProgramInstance::new(st.host_rows, Vec::new());
        let forged = witness(host, st.chiplet.trace(&st.calls).unwrap());

        let fault = Fault {
            buses: &[params.bus_id],
            ..Fault::NONE
        };

        assert_rejected(
            &st.program,
            (&honest_instance, &honest_witness),
            (&instance, &forged),
            fault,
            &Config::dev(),
        );
    }
}

#[test]
fn invalid_parameters_rejected() {
    let invalid = |message| {
        Some(Error::Protocol {
            protocol: "modmul_chiplet",
            message,
        })
    };

    let cases: [(ModmulParams, &str); 12] = [
        (
            ModmulParams {
                words: 0,
                ..PALLAS_P
            },
            "operands take 1 to 1024 words",
        ),
        (
            ModmulParams {
                digit_bits: 12,
                ..PALLAS_P
            },
            "digits must be 8, 16, 24 or 32 bits",
        ),
        (
            ModmulParams {
                limb_digits: 5,
                ..PALLAS_P
            },
            "limbs must be whole words of at most 96 bits",
        ),
        (
            ModmulParams {
                degree: 6,
                ..PALLAS_P
            },
            "degree must be odd, from 5 to 13",
        ),
        (
            ModmulParams {
                limbs_per_row: 3,
                ..PALLAS_P
            },
            "limbs per row must divide the limb count",
        ),
        (
            ModmulParams {
                limbs_per_row: 2,
                ..PALLAS_P
            },
            "fixed modulus takes one call per row, a public one a limb per row",
        ),
        (
            ModmulParams {
                limbs_per_row: 2,
                ..PRODUCT_768
            },
            "unreduced product takes one call per row",
        ),
        (
            ModmulParams {
                modulus: Modulus::Fixed(&[3, 0, 0, 0]),
                ..PALLAS_P
            },
            "fixed modulus takes the operand width",
        ),
        (
            ModmulParams {
                modulus: Modulus::Fixed(&[1, 0, 0, 0, 0, 0, 0, 0]),
                ..PALLAS_P
            },
            "a fixed modulus must be at least 2",
        ),
        (
            ModmulParams {
                words: 4,
                digit_bits: 32,
                limb_digits: 3,
                ..RSA_2048
            },
            "the tail spans fewer columns than one row finalizes",
        ),
        (
            ModmulParams {
                limb_digits: 3,
                limbs_per_row: 3,
                ..PALLAS_P
            },
            "column bound overflows 128 bits",
        ),
        (
            ModmulParams {
                words: 3,
                limb_digits: 3,
                limbs_per_row: 1,
                modulus: Modulus::Fixed(&[u32::MAX; 3]),
                ..PALLAS_P
            },
            "carry bias outruns the exponent table",
        ),
    ];

    for (params, message) in cases {
        assert_eq!(ModmulChiplet::new(params, 1).err(), invalid(message));
    }

    let heights = [
        (0, "a table serves at least one call"),
        ((1 << 24) + 1, "the calls need more than 2^24 rows"),
    ];

    for (calls, message) in heights {
        assert_eq!(ModmulChiplet::new(PALLAS_P, calls).err(), invalid(message));
    }

    let short = [1; 7];

    assert_eq!(
        ModmulCall::new(&PALLAS_P, &short, &short, &PALLAS_P_MODULUS).err(),
        invalid("operands and modulus take the table's width")
    );

    let word = [1];

    assert_eq!(
        ModmulCall::new(&PRODUCT_64, &word, &word, &word).err(),
        invalid("unreduced product takes no modulus")
    );
}

#[test]
fn pallas_scribble() {
    assert_scribbled(PALLAS_P, &PALLAS_P_MODULUS);
}

#[test]
fn pallas_q_scribble() {
    assert_scribbled(PALLAS_Q, &PALLAS_Q_MODULUS);
}

#[test]
fn rsa2048_scribble() {
    assert_scribbled(RSA_2048, &N);
}

#[test]
fn rsa3072_scribble() {
    assert_scribbled(RSA_3072, &public_modulus(&RSA_3072, &mut SEED.clone()));
}

#[test]
fn rsa4096_scribble() {
    assert_scribbled(RSA_4096, &public_modulus(&RSA_4096, &mut SEED.clone()));
}

#[test]
fn power_of_two_rows_proof_verifies() {
    let params = ModmulParams {
        words: 16,
        digit_bits: 32,
        limb_digits: 2,
        ..RSA_2048
    };

    assert_eq!(ModmulChiplet::new(params, 1).unwrap().rows_per_call(), 8);
    assert_proves(params, &public_modulus(&params, &mut SEED.clone()), 2);
}

#[test]
fn layout_widths() {
    // Physical columns and row bytes, counted on 2026-12-17,
    // the whole products on 2026-12-23, the RSA tables on 2026-12-24.
    let expected = [
        ("ModmulPallasP", 768, 10749),
        ("ModmulPallasQ", 768, 10749),
        ("ModmulRsa2048", 3015, 42060),
        ("ModmulRsa3072", 3955, 57124),
        ("ModmulRsa4096", 5786, 82976),
        ("ModmulProduct64", 73, 721),
        ("ModmulProduct768", 1601, 16433),
        ("ModmulProduct7040", 44026, 617473),
    ];

    let presets = [
        PALLAS_P,
        PALLAS_Q,
        RSA_2048,
        RSA_3072,
        RSA_4096,
        PRODUCT_64,
        PRODUCT_768,
        PRODUCT_7040,
    ];

    let widths: Vec<(&str, usize, usize)> = presets
        .into_iter()
        .map(|params| {
            let chiplet = ModmulChiplet::new(params, 1).unwrap();
            let layout = chiplet.program().column_layout();

            (
                params.name,
                layout.len(),
                layout.iter().map(ColumnType::byte_size).sum(),
            )
        })
        .collect();

    assert_eq!(widths, expected);
}

#[test]
fn whole_products_match_reference() {
    let mut state = SEED;
    for params in [PRODUCT_64, PRODUCT_768, PRODUCT_7040] {
        let mut operands = product_edges(params.words).to_vec();
        operands.extend((0..2).map(|_| random_words(&mut state, params.words)));

        for x in &operands {
            for y in &operands {
                let call = ModmulCall::new(&params, x, y, &[]).unwrap();
                assert_eq!(call.result(), reference_product(x, y));
            }
        }
    }
}

#[test]
fn product64_proof_verifies() {
    assert_proves(PRODUCT_64, &[], 48);
}

#[test]
fn product768_proof_verifies() {
    assert_proves(PRODUCT_768, &[], 6);
}

#[test]
fn product64_scribble() {
    assert_scribbled(PRODUCT_64, &[]);
}

#[test]
fn product768_scribble() {
    assert_scribbled(PRODUCT_768, &[]);
}

#[test]
fn product7040_scribble() {
    assert_scribbled(PRODUCT_7040, &[]);
}

#[test]
fn unrequested_call_rejected() {
    let n_3072 = public_modulus(&RSA_3072, &mut SEED.clone());
    let n_4096 = public_modulus(&RSA_4096, &mut SEED.clone());

    let tables = [
        (PALLAS_P, PALLAS_P_MODULUS.to_vec(), true),
        (PALLAS_Q, PALLAS_Q_MODULUS.to_vec(), false),
        (RSA_2048, N.to_vec(), true),
        (RSA_3072, n_3072, false),
        (RSA_4096, n_4096, false),
        (PRODUCT_64, Vec::new(), false),
        (PRODUCT_768, Vec::new(), true),
        (PRODUCT_7040, Vec::new(), false),
    ];

    let fault = Fault {
        constraint_tables: &[TableId::Chiplet(0)],
        ..Fault::NONE
    };

    for (params, modulus, proves) in tables {
        let (st, forged, row) = unrequested(params, &modulus);
        let (instance, witness) = honest(&st);
        let report = preflight(&st.program, &instance, &forged).unwrap();

        fault.assert_sole(&report);

        assert!(
            report
                .constraint_violations
                .iter()
                .all(|violation| violation.row_idx == row)
        );

        if proves {
            assert_rejected(
                &st.program,
                (&instance, &witness),
                (&instance, &forged),
                fault,
                &Config::dev(),
            );
        }
    }
}
