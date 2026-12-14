// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Each outer response is uniform on its constrained set, and openings
//! with responses together are independent of the committed rows.

use hekate_core::config::Config;
use hekate_core::ligero::{
    DrawnChallenges, LinearBatch, LinearChallenges, Opening, RowEncoder, column_leaves,
    verify_interleaved, verify_linear, verify_opening, verify_quadratic, weights_at_columns,
};
use hekate_core::outer::OuterGeometry;
use hekate_core::proofs::OuterOpening;
use hekate_crypto::merkle::{MerkleArity, MerkleTree};
use hekate_crypto::transcript::Transcript;
use hekate_crypto::{DefaultHasher, Digest, Hasher};
use hekate_math::{Block128, Block256, Flat, HardwareField, TowerField};
use hekate_program::outer::{
    OuterLayout, OuterStatement, aux_filler_len, build_aux_rows, build_claim_rows, build_pad_rows,
};

type K = Block256;
type H = DefaultHasher;
type D = <H as Hasher>::Digest;

const MASKED_SCALARS: usize = 16;
const CLAIMS: usize = 16;
const WIRE_COUNTS: [usize; 2] = [6, 40];
const SEED: u128 = 0x0f1e_2d3c_4b5a_6978_8796_a5b4_c3d2_e1f0;

struct Outer {
    geom: OuterGeometry,
    layout: OuterLayout,
    encoder: RowEncoder<K>,
}

/// Everything the verifier holds before it
/// reads the outer segment, coins included.
struct Coins {
    columns: Vec<usize>,
    data: DrawnChallenges<K>,
    masks: DrawnChallenges<K>,
    linear: LinearChallenges<K>,
    messages: Vec<Vec<Flat<K>>>,
    weights: Vec<(usize, Vec<Flat<K>>)>,
    rows_used: Vec<usize>,
    target: Flat<K>,
    triples: Vec<[usize; 3]>,
    quadratic: DrawnChallenges<K>,
}

struct View {
    pad_root: D,
    claims_root: D,
    aux_root: D,
    pad: OuterOpening<K>,
    claims: OuterOpening<K>,
    aux: OuterOpening<K>,
    data_interleaved: Vec<Flat<K>>,
    mask_interleaved: Vec<Flat<K>>,
    linear: Vec<Flat<K>>,
    quadratic: Vec<Flat<K>>,
}

fn zero() -> Flat<K> {
    Flat::from_raw(K::ZERO)
}

fn rank(mut rows: Vec<Vec<Flat<K>>>) -> usize {
    let cols = rows.first().map_or(0, Vec::len);
    let mut rank = 0;

    for col in 0..cols {
        let Some(pivot) = (rank..rows.len()).find(|&r| rows[r][col] != zero()) else {
            continue;
        };

        rows.swap(rank, pivot);

        let inv = rows[rank][col].to_tower().invert().to_hardware();
        for v in rows[rank][col..].iter_mut() {
            *v *= inv;
        }

        let pivot_row = rows[rank].clone();
        for (r, row) in rows.iter_mut().enumerate() {
            if r == rank || row[col] == zero() {
                continue;
            }

            let factor = row[col];
            for (v, p) in row[col..].iter_mut().zip(&pivot_row[col..]) {
                *v += *p * factor;
            }
        }

        rank += 1;
    }

    rank
}

fn outer(mul_wires: usize) -> Outer {
    let statement = OuterStatement {
        masked_scalars: MASKED_SCALARS,
        claims: CLAIMS,
        mul_wires,
        affine_rows: 0,
    };

    let geom = Config::dev()
        .outer_geom(MASKED_SCALARS, CLAIMS, mul_wires, K::BITS)
        .unwrap();

    let layout = OuterLayout::new(&geom, &statement).unwrap();
    let encoder = RowEncoder::<K>::new(&geom).unwrap();

    Outer {
        geom,
        layout,
        encoder,
    }
}

/// Filler entries that feed no mask row
/// contribute zero and leave the rank alone.
fn mask_images(
    outer: &Outer,
    mask: impl Fn(&[Vec<Flat<K>>], usize) -> Flat<K>,
) -> Vec<Vec<Flat<K>>> {
    let Outer { geom, layout, .. } = outer;

    let len = aux_filler_len(layout, geom.code_len);

    (0..len)
        .map(|j| {
            let mut filler = vec![zero(); len];
            filler[j] = Flat::from_raw(K::ONE);

            let mut rows = build_aux_rows(layout, &[], geom.code_len, &filler).unwrap();
            encode_rows(outer, layout.aux_first(), &mut rows);

            (0..geom.domain_len).map(|c| mask(&rows, c)).collect()
        })
        .collect()
}

/// The space every response lives in.
fn product_code_basis(outer: &Outer) -> Vec<Vec<Flat<K>>> {
    let product = 2 * outer.geom.code_len;

    (0..product)
        .map(|i| {
            let mut values = vec![zero(); product];
            values[i] = Flat::from_raw(K::ONE);

            product_row(outer, &values)
        })
        .collect()
}

fn rnd(state: &mut u128) -> Flat<K> {
    let lo = Block128(step(state));
    let hi = Block128(step(state));

    K::new(lo, hi).to_hardware()
}

fn step(state: &mut u128) -> u128 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;

    *state
}

fn wire_form(outer: &Outer, response: &[Flat<K>], len: usize) -> Vec<Flat<K>> {
    outer.encoder.coefficients(response).unwrap()[..len].to_vec()
}

fn is_codeword(outer: &Outer, values: &[Flat<K>]) -> bool {
    outer.encoder.coefficients(values).unwrap()[outer.geom.code_len..]
        .iter()
        .all(|c| *c == zero())
}

fn sum_on_message(outer: &Outer, values: &[Flat<K>]) -> Flat<K> {
    outer.encoder.message_evaluations(values).unwrap().unwrap()[..outer.geom.code_len]
        .iter()
        .fold(zero(), |a, b| a + *b)
}

fn vanishes_on_message(outer: &Outer, values: &[Flat<K>]) -> bool {
    outer.encoder.message_evaluations(values).unwrap().unwrap()[..outer.geom.message_len]
        .iter()
        .all(|v| *v == zero())
}

fn coins(outer: &Outer, state: &mut u128) -> Coins {
    let Outer { geom, layout, .. } = outer;

    let mut columns = Vec::with_capacity(geom.queries);
    let mut c = 0usize;

    // Hull-Dobell: `37x + 11` has full
    // period on a power-of-two modulus.
    while columns.len() < geom.queries {
        c = (c * 37 + 11) % geom.domain_len;

        if !columns.contains(&c) {
            columns.push(c);
        }
    }

    columns.sort_unstable();

    let rows_used = vec![
        0,
        layout.pad_rows,
        layout.aux_first(),
        layout.aux_first() + layout.aux_rows,
    ];

    let messages: Vec<Vec<Flat<K>>> = rows_used
        .iter()
        .map(|_| (0..geom.message_len).map(|_| rnd(state)).collect())
        .collect();

    let mut transcript = Transcript::<H>::new(b"outer-hiding");
    let linear = LinearChallenges::draw(&mut transcript, 1).unwrap();

    let triples = layout.hadamard_triples();
    let data =
        DrawnChallenges::draw(&mut transcript, b"outer_r_data", layout.data_blind()).unwrap();
    let masks =
        DrawnChallenges::draw(&mut transcript, b"outer_r_mask", layout.masks().len()).unwrap();
    let target = rnd(state);
    let quadratic = DrawnChallenges::draw(&mut transcript, b"outer_r_quad", triples.len()).unwrap();

    assert!(
        data.values()
            .iter()
            .chain(quadratic.values())
            .any(|v| *v != zero())
    );

    let mut coins = Coins {
        columns,
        data,
        masks,
        linear,
        messages,
        weights: Vec::new(),
        rows_used,
        target,
        triples,
        quadratic,
    };

    let batch = linear_batch(outer, &coins);

    coins.weights = batch
        .rows()
        .iter()
        .zip(batch.weights())
        .map(|(&r, m)| (r, codeword(outer, &m)))
        .collect();

    coins
}

fn linear_batch(outer: &Outer, coins: &Coins) -> LinearBatch<K> {
    let mut weights = vec![Vec::new(); outer.layout.total_rows()];
    for (message, &r) in coins.messages.iter().zip(&coins.rows_used) {
        weights[r] = message.clone();
    }

    LinearBatch::new(&coins.linear, weights, coins.target)
}

fn codeword(outer: &Outer, message: &[Flat<K>]) -> Vec<Flat<K>> {
    let mut row = vec![zero(); outer.geom.domain_len];
    row[..message.len()].copy_from_slice(message);

    outer.encoder.encode(&mut row).unwrap();

    row
}

fn uniform_codeword(outer: &Outer, state: &mut u128) -> Vec<Flat<K>> {
    let message: Vec<Flat<K>> = (0..outer.geom.code_len).map(|_| rnd(state)).collect();

    codeword(outer, &message)
}

fn product_row(outer: &Outer, values: &[Flat<K>]) -> Vec<Flat<K>> {
    let mut row = vec![zero(); outer.geom.domain_len];
    row[..values.len()].copy_from_slice(values);

    outer.encoder.encode_product(&mut row).unwrap();

    row
}

fn uniform_product(outer: &Outer, state: &mut u128) -> Vec<Flat<K>> {
    let values: Vec<Flat<K>> = (0..2 * outer.geom.code_len).map(|_| rnd(state)).collect();

    product_row(outer, &values)
}

fn encode_rows(outer: &Outer, first: usize, rows: &mut [Vec<Flat<K>>]) {
    for (i, row) in rows.iter_mut().enumerate() {
        match first + i >= outer.layout.linear_mask() {
            true => outer.encoder.encode_product(row).unwrap(),
            false => outer.encoder.encode(row).unwrap(),
        }
    }
}

/// Uniform on `{deg < 2k, sum on message = target}`.
fn response_with_sum(outer: &Outer, target: Flat<K>, state: &mut u128) -> Vec<Flat<K>> {
    let k = outer.geom.code_len;

    let mut values: Vec<Flat<K>> = (0..2 * k).map(|_| rnd(state)).collect();
    values[k - 1] = values[..k - 1].iter().fold(target, |acc, v| acc + *v);

    product_row(outer, &values)
}

/// Uniform on `{deg < 2k, zero on the message}`.
fn response_vanishing(outer: &Outer, state: &mut u128) -> Vec<Flat<K>> {
    let mut values: Vec<Flat<K>> = (0..2 * outer.geom.code_len).map(|_| rnd(state)).collect();
    values[..outer.geom.message_len].fill(zero());

    product_row(outer, &values)
}

fn commit(
    outer: &Outer,
    coins: &Coins,
    opened: &[Vec<Flat<K>>],
    rows: core::ops::Range<usize>,
) -> (D, OuterOpening<K>) {
    let cell = |i: usize, r: usize| opened[i][rows.start + r];

    let mut hashes = vec![D::ZERO; coins.columns.len()];
    column_leaves::<K, H>(rows.len(), cell, &mut hashes, &mut Vec::new()).unwrap();

    let mut leaves = vec![D::ZERO; outer.geom.domain_len];
    for (&c, hash) in coins.columns.iter().zip(hashes) {
        leaves[c] = hash;
    }

    let tree = MerkleTree::<K, H>::new(&leaves, MerkleArity::Two);

    let opening = Opening {
        columns: coins
            .columns
            .iter()
            .enumerate()
            .map(|(i, &c)| (c, opened[i][rows.clone()].to_vec()))
            .collect(),
        multiproof: tree
            .prove_batch(&coins.columns, outer.geom.queries)
            .unwrap(),
    };

    (tree.root(), opening.to_wire())
}

fn simulate(outer: &Outer, coins: &Coins, state: &mut u128) -> View {
    let Outer { layout, .. } = outer;

    let total = layout.total_rows();
    let data_interleaved = uniform_codeword(outer, state);
    let mask_interleaved = uniform_product(outer, state);
    let linear = response_with_sum(outer, linear_batch(outer, coins).target(), state);
    let quadratic = response_vanishing(outer, state);

    let mut opened: Vec<Vec<Flat<K>>> = coins
        .columns
        .iter()
        .map(|_| (0..total).map(|_| rnd(state)).collect())
        .collect();

    for (i, &c) in coins.columns.iter().enumerate() {
        let values = &mut opened[i];

        let mut acc = quadratic[c];
        for (t, [x, y, z]) in coins.triples.iter().enumerate() {
            acc += coins.quadratic.values()[t] * (values[*x] * values[*y] + values[*z]);
        }

        values[layout.quadratic_mask()] = acc;

        let mut acc = linear[c];
        for (r, w) in &coins.weights {
            acc += w[c] * values[*r];
        }

        values[layout.linear_mask()] = acc;

        let mut acc = mask_interleaved[c];
        for (w, r) in coins.masks.values().iter().zip(layout.masks()) {
            acc += *w * values[r];
        }

        values[layout.mask_blind()] = acc;

        let mut acc = data_interleaved[c];
        for (r, w) in coins.data.values().iter().enumerate() {
            acc += *w * values[r];
        }

        values[layout.data_blind()] = acc;
    }

    let (pad_root, pad) = commit(outer, coins, &opened, 0..layout.pad_rows);
    let (claims_root, claims) = commit(outer, coins, &opened, layout.pad_rows..layout.aux_first());
    let (aux_root, aux) = commit(outer, coins, &opened, layout.aux_first()..total);

    View {
        pad_root,
        claims_root,
        aux_root,
        pad,
        claims,
        aux,
        data_interleaved: wire_form(outer, &data_interleaved, outer.geom.code_len),
        mask_interleaved: wire_form(outer, &mask_interleaved, 2 * outer.geom.code_len),
        linear: wire_form(outer, &linear, 2 * outer.geom.code_len),
        quadratic: wire_form(outer, &quadratic, 2 * outer.geom.code_len),
    }
}

/// The check block of `verify_outer` at fixed coins:
/// simulating Fiat-Shamir needs a programmable oracle.
fn accepts(outer: &Outer, coins: &Coins, view: &View) -> bool {
    let Outer {
        geom,
        layout,
        encoder,
        ..
    } = outer;

    let aux_rows = layout.total_rows() - layout.aux_first();

    let (Ok(pad), Ok(claims), Ok(aux)) = (
        Opening::from_wire(&view.pad, layout.pad_rows),
        Opening::from_wire(&view.claims, layout.claim_rows),
        Opening::from_wire(&view.aux, aux_rows),
    ) else {
        return false;
    };

    if !verify_opening::<K, H>(&view.pad_root, geom, &pad)
        || !verify_opening::<K, H>(&view.claims_root, geom, &claims)
        || !verify_opening::<K, H>(&view.aux_root, geom, &aux)
    {
        return false;
    }

    let stacked = Opening::stack(&[&pad, &claims, &aux]).unwrap();

    let opened_weights =
        weights_at_columns(encoder, linear_batch(outer, coins), &coins.columns).unwrap();
    let data_rows: Vec<usize> = (0..layout.data_blind()).collect();

    verify_interleaved(
        encoder,
        &view.data_interleaved,
        geom.code_len,
        &coins.data,
        &data_rows,
        layout.data_blind(),
        &stacked,
    ) && verify_interleaved(
        encoder,
        &view.mask_interleaved,
        2 * geom.code_len,
        &coins.masks,
        &layout.masks(),
        layout.mask_blind(),
        &stacked,
    ) && verify_linear(
        encoder,
        &view.linear,
        &opened_weights,
        layout.linear_mask(),
        &stacked,
    ) && verify_quadratic(
        encoder,
        &view.quadratic,
        &coins.triples,
        &coins.quadratic,
        layout.quadratic_mask(),
        geom.message_len,
        &stacked,
    )
}

fn honest_rows(outer: &Outer, coins: &Coins, state: &mut u128) -> Vec<Vec<Flat<K>>> {
    let Outer { geom, layout, .. } = outer;

    let tail = geom.code_len - geom.message_len;

    let pad: Vec<Flat<K>> = (0..MASKED_SCALARS).map(|_| rnd(state)).collect();
    let pad_filler: Vec<Flat<K>> = (0..layout.pad_rows * tail).map(|_| rnd(state)).collect();

    let claims: Vec<Flat<K>> = (0..CLAIMS).map(|_| rnd(state)).collect();
    let claims_filler: Vec<Flat<K>> = (0..layout.claim_rows * tail).map(|_| rnd(state)).collect();

    let wires: Vec<[Flat<K>; 3]> = coins
        .triples
        .iter()
        .map(|_| {
            let lhs = rnd(state);
            let rhs = rnd(state);

            [lhs, rhs, lhs * rhs]
        })
        .collect();

    let aux_filler: Vec<Flat<K>> = (0..aux_filler_len(layout, geom.code_len))
        .map(|_| rnd(state))
        .collect();

    let mut rows = build_pad_rows(layout, &pad, geom.code_len, &pad_filler).unwrap();
    rows.extend(build_claim_rows(layout, &claims, geom.code_len, &claims_filler).unwrap());
    rows.extend(build_aux_rows(layout, &wires, geom.code_len, &aux_filler).unwrap());

    rows
}

/// The linear form the rows carry, before encoding.
fn message_sum(coins: &Coins, rows: &[Vec<Flat<K>>]) -> Flat<K> {
    let mut target = zero();
    for (message, &r) in coins.messages.iter().zip(&coins.rows_used) {
        for (w, v) in message.iter().zip(&rows[r]) {
            target += *w * *v;
        }
    }

    target
}

fn honest_view(outer: &Outer, coins: &Coins, rows: &[Vec<Flat<K>>]) -> View {
    let Outer { geom, layout, .. } = outer;

    let data_interleaved: Vec<Flat<K>> = (0..geom.domain_len)
        .map(|c| {
            let mut acc = rows[layout.data_blind()][c];
            for (r, w) in coins.data.values().iter().enumerate() {
                acc += *w * rows[r][c];
            }

            acc
        })
        .collect();

    let mask_interleaved: Vec<Flat<K>> = (0..geom.domain_len)
        .map(|c| {
            let mut acc = rows[layout.mask_blind()][c];
            for (w, r) in coins.masks.values().iter().zip(layout.masks()) {
                acc += *w * rows[r][c];
            }

            acc
        })
        .collect();

    let linear: Vec<Flat<K>> = (0..geom.domain_len)
        .map(|c| {
            let mut acc = rows[layout.linear_mask()][c];
            for (r, w) in &coins.weights {
                acc += w[c] * rows[*r][c];
            }

            acc
        })
        .collect();

    let quadratic: Vec<Flat<K>> = (0..geom.domain_len)
        .map(|c| {
            let mut acc = rows[layout.quadratic_mask()][c];
            for (t, [x, y, z]) in coins.triples.iter().enumerate() {
                acc += coins.quadratic.values()[t] * (rows[*x][c] * rows[*y][c] + rows[*z][c]);
            }

            acc
        })
        .collect();

    let opened: Vec<Vec<Flat<K>>> = coins
        .columns
        .iter()
        .map(|&c| rows.iter().map(|row| row[c]).collect())
        .collect();

    let (pad_root, pad) = commit(outer, coins, &opened, 0..layout.pad_rows);
    let (claims_root, claims) = commit(outer, coins, &opened, layout.pad_rows..layout.aux_first());
    let (aux_root, aux) = commit(
        outer,
        coins,
        &opened,
        layout.aux_first()..layout.total_rows(),
    );

    View {
        pad_root,
        claims_root,
        aux_root,
        pad,
        claims,
        aux,
        data_interleaved: wire_form(outer, &data_interleaved, geom.code_len),
        mask_interleaved: wire_form(outer, &mask_interleaved, 2 * geom.code_len),
        linear: wire_form(outer, &linear, 2 * geom.code_len),
        quadratic: wire_form(outer, &quadratic, 2 * geom.code_len),
    }
}

fn rows_of(outer: &Outer, cells: &[Flat<K>]) -> Vec<Vec<Flat<K>>> {
    let Outer { geom, layout, .. } = outer;

    let k = geom.code_len;
    let tail = k - geom.message_len;
    let wire_tails = (layout.data_blind() - layout.aux_first()) * tail;

    let (pad, rest) = cells.split_at(MASKED_SCALARS);
    let (claims, rest) = rest.split_at(CLAIMS);
    let (pad_filler, rest) = rest.split_at(layout.pad_rows * tail);
    let (claims_filler, masks) = rest.split_at(layout.claim_rows * tail);

    let mut aux_filler = vec![zero(); wire_tails];
    aux_filler.extend_from_slice(masks);

    let mut rows = build_pad_rows(layout, pad, k, pad_filler).unwrap();
    rows.extend(build_claim_rows(layout, claims, k, claims_filler).unwrap());
    rows.extend(build_aux_rows(layout, &[], k, &aux_filler).unwrap());

    encode_rows(outer, 0, &mut rows);

    rows
}

fn view_vector(outer: &Outer, coins: &Coins, cells: &[Flat<K>], split: bool) -> Vec<Flat<K>> {
    let rows = rows_of(outer, cells);
    let view = honest_view(outer, coins, &rows);

    let mut out: Vec<Flat<K>> = [&view.pad, &view.claims, &view.aux]
        .into_iter()
        .flat_map(|opening| opening.values.iter().map(|v| v.to_hardware()))
        .chain(view.data_interleaved)
        .chain(view.mask_interleaved)
        .chain(view.linear)
        .chain(view.quadratic)
        .collect();

    if split {
        let coeffs = outer
            .encoder
            .coefficients(&rows[outer.layout.linear_mask()])
            .unwrap();

        out.extend(
            outer
                .encoder
                .evaluate_at(&coeffs[..outer.geom.code_len], &coins.columns)
                .unwrap(),
        );
    }

    out
}

fn statement_weight(outer: &Outer, coins: &Coins, cell: usize) -> Flat<K> {
    let l = outer.geom.message_len;
    let (row, slot) = match cell < MASKED_SCALARS {
        true => (cell / l, cell % l),
        false => (
            outer.layout.pad_rows + (cell - MASKED_SCALARS) / l,
            (cell - MASKED_SCALARS) % l,
        ),
    };

    coins
        .rows_used
        .iter()
        .zip(&coins.messages)
        .filter(|&(&r, _)| r == row)
        .fold(zero(), |acc, (_, message)| acc + message[slot])
}

fn view_leak(outer: &Outer, coins: &Coins, split: bool) -> usize {
    let Outer { geom, layout, .. } = outer;

    let tail = geom.code_len - geom.message_len;
    let data = MASKED_SCALARS + CLAIMS;
    let random = (layout.pad_rows + layout.claim_rows) * tail
        + aux_filler_len(layout, geom.code_len)
        - (layout.data_blind() - layout.aux_first()) * tail;

    let unit = |i: usize| {
        let mut cells = vec![zero(); data + random];
        cells[i] = Flat::from_raw(K::ONE);

        view_vector(outer, coins, &cells, split)
    };

    let randomness: Vec<Vec<Flat<K>>> = (data..data + random).map(unit).collect();
    let base = rank(randomness.clone());

    let weights: Vec<Flat<K>> = (0..data)
        .map(|i| statement_weight(outer, coins, i))
        .collect();
    let pivot = weights.iter().position(|w| *w != zero()).unwrap();
    let pivot_view = unit(pivot);
    let pivot_inv = weights[pivot].to_tower().invert().to_hardware();

    let hidden = (0..data).filter(|&i| i != pivot).map(|i| {
        let scale = weights[i] * pivot_inv;

        unit(i)
            .into_iter()
            .zip(&pivot_view)
            .map(|(v, p)| v + scale * *p)
            .collect()
    });

    rank(randomness.into_iter().chain(hidden).collect()) - base
}

#[test]
fn product_code_basis_is_independent() {
    for wires in WIRE_COUNTS {
        let outer = outer(wires);

        assert_eq!(
            rank(product_code_basis(&outer)),
            2 * outer.geom.code_len,
            "{wires} wires"
        );
    }
}

#[test]
fn data_blind_spans_row_code() {
    for wires in WIRE_COUNTS {
        let outer = outer(wires);
        let row = outer.layout.data_blind() - outer.layout.aux_first();

        let images = mask_images(&outer, |rows, c| rows[row][c]);

        for image in &images {
            assert!(is_codeword(&outer, image), "{wires} wires");
        }

        assert_eq!(rank(images), outer.geom.code_len, "{wires} wires");
    }
}

/// The target fixes the coset,
/// the mask covers the rest.
#[test]
fn linear_mask_spans_zero_sum_product_code() {
    for wires in WIRE_COUNTS {
        let outer = outer(wires);
        let row = outer.layout.linear_mask() - outer.layout.aux_first();

        let images = mask_images(&outer, |rows, c| rows[row][c]);

        for image in &images {
            assert_eq!(sum_on_message(&outer, image), zero(), "{wires} wires");
        }

        let sums: Vec<Vec<Flat<K>>> = product_code_basis(&outer)
            .iter()
            .map(|v| vec![sum_on_message(&outer, v)])
            .collect();

        let constrained = 2 * outer.geom.code_len - rank(sums);

        assert_eq!(constrained, 2 * outer.geom.code_len - 1, "{wires} wires");
        assert_eq!(rank(images), constrained, "{wires} wires");
    }
}

#[test]
fn quadratic_mask_spans_vanishing_product_code() {
    for wires in WIRE_COUNTS {
        let outer = outer(wires);
        let row = outer.layout.quadratic_mask() - outer.layout.aux_first();

        let images = mask_images(&outer, |rows, c| rows[row][c]);

        for image in &images {
            assert!(vanishes_on_message(&outer, image), "{wires} wires");
        }

        let evals: Vec<Vec<Flat<K>>> = product_code_basis(&outer)
            .iter()
            .map(|v| {
                outer.encoder.message_evaluations(v).unwrap().unwrap()[..outer.geom.message_len]
                    .to_vec()
            })
            .collect();

        let constrained = 2 * outer.geom.code_len - rank(evals);

        assert_eq!(
            constrained,
            2 * outer.geom.code_len - outer.geom.message_len,
            "{wires} wires"
        );
        assert_eq!(rank(images), constrained, "{wires} wires");
    }
}

#[test]
fn mask_blind_spans_product_code() {
    for wires in WIRE_COUNTS {
        let outer = outer(wires);
        let row = outer.layout.mask_blind() - outer.layout.aux_first();

        assert_eq!(
            rank(mask_images(&outer, |rows, c| rows[row][c])),
            2 * outer.geom.code_len,
            "{wires} wires"
        );
    }
}

#[test]
fn honest_view_verifies() {
    for wires in WIRE_COUNTS {
        let outer = outer(wires);
        let mut state = SEED;

        let mut coins = coins(&outer, &mut state);
        let mut rows = honest_rows(&outer, &coins, &mut state);

        coins.target = message_sum(&coins, &rows);
        encode_rows(&outer, 0, &mut rows);

        let view = honest_view(&outer, &coins, &rows);

        assert!(accepts(&outer, &coins, &view), "{wires} wires");
    }
}

#[test]
fn simulated_view_verifies() {
    for wires in WIRE_COUNTS {
        let outer = outer(wires);
        let mut state = SEED;

        let coins = coins(&outer, &mut state);
        let view = simulate(&outer, &coins, &mut state);

        assert!(accepts(&outer, &coins, &view), "{wires} wires");
    }
}

#[test]
fn whole_view_hides_rows_split_mask_does_not() {
    for wires in WIRE_COUNTS {
        let outer = outer(wires);
        let coins = coins(&outer, &mut SEED.clone());

        assert_eq!(view_leak(&outer, &coins, false), 0, "{wires} wires");
        assert!(view_leak(&outer, &coins, true) > 0, "{wires} wires");
    }
}
