// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use crate::errors::{Error, Result};
use crate::outer::OuterGeometry;
use crate::proofs::OuterOpening;
use alloc::vec;
use alloc::vec::Vec;
use hekate_crypto::merkle::{MerkleArity, MerkleTree, Multiproof, Tag};
use hekate_crypto::transcript::Transcript;
use hekate_crypto::{Digest, Hasher};
use hekate_math::fft::vanish_eval;
use hekate_math::{
    AdditiveFft, BinaryFieldExtras, CantorBasis, FftError, Flat, HardwareField, TowerField,
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

const MAX_LOG: u32 = 63;
const LEAF_BATCH: usize = 64;

pub struct RowEncoder<F> {
    message: AdditiveFft<F>,
    code: AdditiveFft<F>,
    product: AdditiveFft<F>,
    basis: CantorBasis<F>,
    code_shift: Flat<F>,
    code_len: usize,
    domain_len: usize,
}

impl<F: BinaryFieldExtras + HardwareField> RowEncoder<F> {
    pub fn new(geom: &OuterGeometry) -> Result<Self> {
        if !geom.code_len.is_power_of_two() || !geom.domain_len.is_power_of_two() {
            return Err(Error::Protocol {
                protocol: "ligero",
                message: "code and domain lengths must be powers of two",
            });
        }

        let log_k = geom.code_len.ilog2();
        let log_n = geom.domain_len.ilog2();

        if log_k < 1 || log_k >= log_n || log_n > MAX_LOG {
            return Err(Error::Protocol {
                protocol: "ligero",
                message: "require 1 <= log_k < log_n <= 63",
            });
        }

        let basis = CantorBasis::<F>::new(log_n as usize + 1).map_err(|_| Error::Protocol {
            protocol: "ligero",
            message: "Cantor chain has no next basis element",
        })?;

        // beta_{log_n} lies outside W_{log_n}
        let code_shift = basis.betas()[log_n as usize];

        if vanish_eval(log_n as usize, code_shift.to_tower()) == F::ZERO {
            return Err(Error::Protocol {
                protocol: "ligero",
                message: "coset shift landed inside the message subspace",
            });
        }

        let plan = |log: u32| {
            AdditiveFft::new(log).map_err(|e| Error::Protocol {
                protocol: "ligero",
                message: match e {
                    FftError::TwiddleAlloc { .. } => "transform twiddle table allocation failed",
                    _ => "transform size has no Cantor basis",
                },
            })
        };

        Ok(Self {
            message: plan(log_k)?,
            code: plan(log_n)?,
            product: plan(log_k + 1)?,
            basis,
            code_shift,
            code_len: geom.code_len,
            domain_len: geom.domain_len,
        })
    }

    pub fn encode(&self, row: &mut [Flat<F>]) -> Result<()> {
        if row.len() != self.domain_len {
            return Err(Error::Protocol {
                protocol: "ligero",
                message: "row buffer must be domain_len long",
            });
        }

        self.message
            .inverse_scalar(&mut row[..self.code_len])
            .map_err(|_| Error::Protocol {
                protocol: "ligero",
                message: "message interpolation rejected its length",
            })?;

        row[self.code_len..].fill(Flat::from_raw(F::ZERO));

        self.code
            .forward_coset_scalar(row, self.code_shift)
            .map_err(|_| Error::Protocol {
                protocol: "ligero",
                message: "codeword evaluation rejected its length",
            })?;

        Ok(())
    }

    pub fn encode_product(&self, row: &mut [Flat<F>]) -> Result<()> {
        if row.len() != self.domain_len {
            return Err(Error::Protocol {
                protocol: "ligero",
                message: "row buffer must be domain_len long",
            });
        }

        let product_len = 2 * self.code_len;

        self.product
            .inverse_scalar(&mut row[..product_len])
            .map_err(|_| Error::Protocol {
                protocol: "ligero",
                message: "product interpolation rejected its length",
            })?;

        row[product_len..].fill(Flat::from_raw(F::ZERO));

        self.code
            .forward_coset_scalar(row, self.code_shift)
            .map_err(|_| Error::Protocol {
                protocol: "ligero",
                message: "codeword evaluation rejected its length",
            })?;

        Ok(())
    }

    /// Coset-domain values at sorted `columns`
    /// of `2^m` novel-basis coefficients.
    pub fn evaluate_at(&self, coeffs: &[Flat<F>], columns: &[usize]) -> Result<Vec<Flat<F>>> {
        let zero = Flat::from_raw(F::ZERO);

        let mut scratch = vec![zero; coeffs.len().saturating_sub(1)];
        let mut out = vec![zero; columns.len()];

        self.values_at(coeffs, columns, &mut scratch, &mut out)?;

        Ok(out)
    }

    /// Novel-basis coefficients
    /// of a coset-domain vector.
    pub fn coefficients(&self, values: &[Flat<F>]) -> Result<Vec<Flat<F>>> {
        if values.len() != self.domain_len {
            return Err(Error::Protocol {
                protocol: "ligero",
                message: "coefficient extraction needs a domain_len buffer",
            });
        }

        let mut buf = values.to_vec();

        self.code
            .inverse_coset_scalar(&mut buf, self.code_shift)
            .map_err(|_| Error::Protocol {
                protocol: "ligero",
                message: "coset interpolation rejected its length",
            })?;

        Ok(buf)
    }

    /// Evaluations on `W_{log 2k}` of a
    /// coefficient vector of degree `< 2k`.
    fn product_evaluations(&self, coeffs: &[Flat<F>]) -> Result<Vec<Flat<F>>> {
        let product_len = 2 * self.code_len;

        if coeffs.len() > product_len {
            return Err(Error::Protocol {
                protocol: "ligero",
                message: "product coefficients exceed dimension 2k",
            });
        }

        let mut evals = vec![Flat::from_raw(F::ZERO); product_len];
        evals[..coeffs.len()].copy_from_slice(coeffs);

        self.product
            .forward_scalar(&mut evals)
            .map_err(|_| Error::Protocol {
                protocol: "ligero",
                message: "product evaluation rejected its length",
            })?;

        Ok(evals)
    }

    pub fn message_evaluations(&self, values: &[Flat<F>]) -> Result<Option<Vec<Flat<F>>>> {
        if values.len() != self.domain_len {
            return Err(Error::Protocol {
                protocol: "ligero",
                message: "response must be a domain_len buffer",
            });
        }

        let mut coeffs = values.to_vec();

        self.code
            .inverse_coset_scalar(&mut coeffs, self.code_shift)
            .map_err(|_| Error::Protocol {
                protocol: "ligero",
                message: "response interpolation rejected its length",
            })?;

        let product_len = 2 * self.code_len;

        // Products of two degree-<k rows and the 2k masks sit in dimension 2k
        if coeffs[product_len..]
            .iter()
            .any(|c| *c != Flat::from_raw(F::ZERO))
        {
            return Ok(None);
        }

        self.product_evaluations(&coeffs[..product_len]).map(Some)
    }

    pub fn code_len(&self) -> usize {
        self.code_len
    }

    pub fn domain_len(&self) -> usize {
        self.domain_len
    }

    fn values_at(
        &self,
        coeffs: &[Flat<F>],
        columns: &[usize],
        scratch: &mut [Flat<F>],
        out: &mut [Flat<F>],
    ) -> Result<()> {
        if coeffs.len() > self.domain_len || columns.last().is_some_and(|&c| c >= self.domain_len) {
            return Err(Error::Protocol {
                protocol: "ligero",
                message: "coefficients or columns exceed the code domain",
            });
        }

        self.basis
            .evaluate_at(coeffs, self.code_shift, columns, scratch, out)
            .map_err(|_| Error::Protocol {
                protocol: "ligero",
                message: "evaluation needs sorted columns and 2^m coefficients",
            })
    }

    fn encode_at(
        &self,
        message: &[Flat<F>],
        columns: &[usize],
        coeffs: &mut [Flat<F>],
        scratch: &mut [Flat<F>],
    ) -> Result<Vec<Flat<F>>> {
        if message.len() > self.code_len {
            return Err(Error::Protocol {
                protocol: "ligero",
                message: "weight message exceeds the code length",
            });
        }

        let zero = Flat::from_raw(F::ZERO);

        coeffs[..message.len()].copy_from_slice(message);
        coeffs[message.len()..].fill(zero);

        self.message
            .inverse_scalar(coeffs)
            .map_err(|_| Error::Protocol {
                protocol: "ligero",
                message: "message interpolation rejected its length",
            })?;

        let mut out = vec![zero; columns.len()];
        self.values_at(coeffs, columns, scratch, &mut out)?;

        Ok(out)
    }
}

pub struct Opening<F> {
    pub columns: Vec<(usize, Vec<Flat<F>>)>,
    pub multiproof: Multiproof,
}

impl<F: TowerField> Opening<F> {
    pub fn from_wire(wire: &OuterOpening<F>, rows: usize) -> Result<Self>
    where
        F: HardwareField,
    {
        if rows == 0 || wire.values.len() != wire.columns.len() * rows {
            return Err(Error::Protocol {
                protocol: "ligero",
                message: "opening values do not match columns × rows",
            });
        }

        let columns = wire
            .columns
            .iter()
            .zip(wire.values.chunks_exact(rows))
            .map(|(&col, values)| {
                (
                    col as usize,
                    values.iter().map(|v| v.to_hardware()).collect(),
                )
            })
            .collect();

        Ok(Self {
            columns,
            multiproof: wire.multiproof.clone(),
        })
    }

    pub fn to_wire(&self) -> OuterOpening<F>
    where
        F: HardwareField,
    {
        OuterOpening {
            columns: self.columns.iter().map(|(c, _)| *c as u32).collect(),
            values: self
                .columns
                .iter()
                .flat_map(|(_, v)| v.iter().map(|x| x.to_tower()))
                .collect(),
            multiproof: self.multiproof.clone(),
        }
    }

    pub fn column_indices(&self) -> Vec<usize> {
        self.columns.iter().map(|(col, _)| *col).collect()
    }

    /// The verifier's view of a stack: the parts' openings
    /// at the same columns, values concatenated per column.
    pub fn stack(parts: &[&Opening<F>]) -> Result<Self> {
        let first = parts.first().ok_or(Error::Protocol {
            protocol: "ligero",
            message: "stack needs at least one opening",
        })?;

        let rows: usize = parts
            .iter()
            .map(|p| p.columns.first().map_or(0, |(_, v)| v.len()))
            .sum();

        let columns = first
            .columns
            .iter()
            .enumerate()
            .map(|(i, (col, _))| {
                let mut values = Vec::with_capacity(rows);
                for part in parts {
                    match part.columns.get(i) {
                        Some((c, v)) if c == col => values.extend_from_slice(v),
                        _ => {
                            return Err(Error::Protocol {
                                protocol: "ligero",
                                message: "stacked openings must cover the same columns",
                            });
                        }
                    }
                }

                Ok((*col, values))
            })
            .collect::<Result<Vec<_>>>()?;

        Ok(Self {
            columns,
            multiproof: Multiproof::default(),
        })
    }
}

/// `outer_r_lin`: the scale `ρ`, then one tensor challenge per
/// variable of the affine rows, drawn only from a transcript.
pub struct LinearChallenges<F> {
    scale: Flat<F>,
    tensor: Vec<Flat<F>>,
}

impl<F: TowerField + HardwareField> LinearChallenges<F> {
    /// Returns the challenge count for `rows` affine rows; the
    /// scale and the tensor batch them at `(⌈log2 rows⌉ + 1) / |F|`.
    pub fn count(rows: usize) -> usize {
        rows.next_power_of_two().ilog2() as usize + 1
    }

    pub fn draw<H: Hasher>(transcript: &mut Transcript<H>, rows: usize) -> Result<Self> {
        let scale = transcript
            .challenge_field::<F>(b"outer_r_lin")?
            .to_hardware();

        let mut tensor = Vec::with_capacity(Self::count(rows) - 1);
        for _ in 1..Self::count(rows) {
            tensor.push(
                transcript
                    .challenge_field::<F>(b"outer_r_lin")?
                    .to_hardware(),
            );
        }

        Ok(Self { scale, tensor })
    }

    /// Expands the tensor into one weight per row, row `i` taking
    /// the product over the set bits of `i`, unscaled: `ρ` comes
    /// in [`LinearBatch::new`]. Errs unless the tensor fits `rows`.
    pub fn tensor(&self, rows: usize) -> Result<Vec<Flat<F>>> {
        if self.tensor.len() + 1 != Self::count(rows) {
            return Err(Error::Protocol {
                protocol: "outer",
                message: "linear batch takes ceil(log2(affine rows)) + 1 challenges",
            });
        }

        let mut weights = vec![Flat::from_raw(F::ZERO); rows];
        if let Some(first) = weights.first_mut() {
            *first = Flat::from_raw(F::ONE);
        }

        for (j, &r) in self.tensor.iter().enumerate() {
            let half = 1usize << j;
            for i in half..rows.min(half << 1) {
                weights[i] = weights[i - half] * r;
            }
        }

        Ok(weights)
    }
}

/// Weights and target of a linear test, each scaled by `ρ`:
/// a weight the prover knows before `outer_r_lin` lets
/// the linear mask's sum absorb a row's error.
pub struct LinearBatch<F> {
    weights: Vec<Vec<Flat<F>>>,
    rows: Vec<usize>,
    target: Flat<F>,
    scale: Flat<F>,
}

impl<F: TowerField + HardwareField> LinearBatch<F> {
    /// Keeps the rows holding a nonzero weight, `weights[r]` weighing
    /// row `r`, and carries `ρ` for every read below to apply.
    pub fn new(
        challenges: &LinearChallenges<F>,
        weights: Vec<Vec<Flat<F>>>,
        target: Flat<F>,
    ) -> Self {
        let zero = Flat::from_raw(F::ZERO);

        let (rows, weights) = weights
            .into_iter()
            .enumerate()
            .filter(|(_, row)| row.iter().any(|w| *w != zero))
            .unzip();

        Self {
            weights,
            rows,
            target,
            scale: challenges.scale,
        }
    }

    /// Returns a copy of each kept row's weights scaled by `ρ`.
    pub fn weights(&self) -> Vec<Vec<Flat<F>>> {
        self.weights
            .iter()
            .map(|row| row.iter().map(|&w| w * self.scale).collect())
            .collect()
    }

    pub fn rows(&self) -> &[usize] {
        &self.rows
    }

    pub fn target(&self) -> Flat<F> {
        self.target * self.scale
    }

    pub fn into_parts(mut self) -> (Vec<Vec<Flat<F>>>, Vec<usize>) {
        for w in self.weights.iter_mut().flatten() {
            *w *= self.scale;
        }

        (self.weights, self.rows)
    }
}

/// One weight per row or triple a test combines, drawn only
/// from a transcript: a weight the caller picks lets a mask
/// absorb a broken triple, or two rows cancel an error they share.
pub struct DrawnChallenges<F> {
    values: Vec<Flat<F>>,
}

impl<F: TowerField + HardwareField> DrawnChallenges<F> {
    pub fn draw<H: Hasher>(
        transcript: &mut Transcript<H>,
        label: &'static [u8],
        count: usize,
    ) -> Result<Self> {
        let mut values = Vec::with_capacity(count);
        for _ in 0..count {
            values.push(transcript.challenge_field::<F>(label)?.to_hardware());
        }

        Ok(Self { values })
    }

    pub fn values(&self) -> &[Flat<F>] {
        &self.values
    }
}

/// Rows are indexed by opening position, not by column.
pub struct OpenedWeights<F> {
    columns: Vec<usize>,
    rows: Vec<Vec<Flat<F>>>,
    rows_used: Vec<usize>,
    target: Flat<F>,
}

impl<F> OpenedWeights<F> {
    fn covers(&self, opening: &Opening<F>) -> bool {
        self.columns.len() == opening.columns.len()
            && self
                .columns
                .iter()
                .zip(&opening.columns)
                .all(|(&want, (col, _))| want == *col)
            && self.rows.iter().all(|r| r.len() == self.columns.len())
    }
}

/// The response's degree bound is `bound`:
/// `k` over the data rows, `2k` over the product masks.
pub fn verify_interleaved<F: BinaryFieldExtras + HardwareField + TowerField>(
    encoder: &RowEncoder<F>,
    coeffs: &[Flat<F>],
    bound: usize,
    weights: &DrawnChallenges<F>,
    rows: &[usize],
    blind: usize,
    opening: &Opening<F>,
) -> bool {
    if coeffs.len() != bound || weights.values.len() != rows.len() {
        return false;
    }

    let Ok(response) = encoder.evaluate_at(coeffs, &opening.column_indices()) else {
        return false;
    };

    opening
        .columns
        .iter()
        .zip(&response)
        .all(|((_, values), &expected)| {
            if blind >= values.len() || rows.iter().any(|&r| r >= values.len()) {
                return false;
            }

            let mut acc = values[blind];
            for (w, &r) in weights.values.iter().zip(rows) {
                acc += *w * values[r];
            }

            acc == expected
        })
}

pub fn verify_linear<F: BinaryFieldExtras + HardwareField + TowerField>(
    encoder: &RowEncoder<F>,
    coeffs: &[Flat<F>],
    weights: &OpenedWeights<F>,
    mask: usize,
    opening: &Opening<F>,
) -> bool {
    if coeffs.len() != 2 * encoder.code_len() || !weights.covers(opening) {
        return false;
    }

    let Ok(evals) = encoder.product_evaluations(coeffs) else {
        return false;
    };

    let sum = evals[..encoder.code_len()]
        .iter()
        .fold(Flat::from_raw(F::ZERO), |a, b| a + *b);

    if sum != weights.target {
        return false;
    }

    let Ok(response) = encoder.evaluate_at(coeffs, &opening.column_indices()) else {
        return false;
    };

    opening
        .columns
        .iter()
        .zip(&response)
        .enumerate()
        .all(|(i, ((_, values), &expected))| {
            if mask >= values.len() || weights.rows_used.iter().any(|&r| r >= values.len()) {
                return false;
            }

            let mut acc = values[mask];
            for (weight_row, &row) in weights.rows.iter().zip(&weights.rows_used) {
                acc += weight_row[i] * values[row];
            }

            acc == expected
        })
}

pub fn verify_quadratic<F: BinaryFieldExtras + HardwareField + TowerField>(
    encoder: &RowEncoder<F>,
    coeffs: &[Flat<F>],
    triples: &[[usize; 3]],
    r_quad: &DrawnChallenges<F>,
    mask: usize,
    message_len: usize,
    opening: &Opening<F>,
) -> bool {
    if coeffs.len() != 2 * encoder.code_len() || r_quad.values.len() != triples.len() {
        return false;
    }

    let Ok(evals) = encoder.product_evaluations(coeffs) else {
        return false;
    };

    if evals[..message_len]
        .iter()
        .any(|v| *v != Flat::from_raw(F::ZERO))
    {
        return false;
    }

    let Ok(response) = encoder.evaluate_at(coeffs, &opening.column_indices()) else {
        return false;
    };

    opening
        .columns
        .iter()
        .zip(&response)
        .all(|((_, values), &expected)| {
            if mask >= values.len() || triples.iter().flatten().any(|&r| r >= values.len()) {
                return false;
            }

            let mut acc = values[mask];
            for (t, [x, y, z]) in triples.iter().enumerate() {
                acc += r_quad.values[t] * (values[*x] * values[*y] - values[*z]);
            }

            acc == expected
        })
}

/// Checks the opening against `root`; its row count is
/// [`Opening::from_wire`]'s to check. Leaves are hashed
/// from hardware-basis bytes, as [`column_leaves`] does.
pub fn verify_opening<F: TowerField + HardwareField, H: Hasher>(
    root: &H::Digest,
    geom: &OuterGeometry,
    opening: &Opening<F>,
) -> bool {
    let rows = opening.columns.first().map_or(0, |(_, cells)| cells.len());

    if opening.columns.iter().any(|(_, cells)| cells.len() != rows) {
        return false;
    }

    let mut hashes = vec![H::Digest::ZERO; opening.columns.len()];

    let cell = |j: usize, r: usize| opening.columns[j].1[r];

    if column_leaves::<F, H>(rows, cell, &mut hashes, &mut Vec::new()).is_err() {
        return false;
    }

    let leaves: Vec<(usize, H::Digest)> = opening
        .columns
        .iter()
        .map(|(col, _)| *col)
        .zip(hashes)
        .collect();

    MerkleTree::<F, H>::verify_batch(
        root,
        geom.domain_len,
        geom.queries,
        &leaves,
        &opening.multiproof,
        MerkleArity::Two,
    )
}

pub fn weights_at_columns<F: BinaryFieldExtras + HardwareField + TowerField>(
    encoder: &RowEncoder<F>,
    batch: LinearBatch<F>,
    columns: &[usize],
) -> Result<OpenedWeights<F>> {
    let LinearBatch {
        weights: messages,
        rows: rows_used,
        target,
        scale,
    } = batch;

    if columns.iter().any(|&c| c >= encoder.domain_len()) {
        return Err(Error::Protocol {
            protocol: "ligero",
            message: "weight column out of range",
        });
    }

    let zero = Flat::from_raw(F::ZERO);
    let k = encoder.code_len();
    let buffers = || (vec![zero; k], vec![zero; k - 1]);

    let scaled = |mut row: Vec<Flat<F>>| {
        for v in row.iter_mut() {
            *v *= scale;
        }

        row
    };

    #[cfg(feature = "parallel")]
    let rows = messages
        .par_iter()
        .map_init(buffers, |(coeffs, scratch), message| {
            encoder
                .encode_at(message, columns, coeffs, scratch)
                .map(scaled)
        })
        .collect::<Result<Vec<_>>>()?;

    #[cfg(not(feature = "parallel"))]
    let rows = {
        let (mut coeffs, mut scratch) = buffers();

        messages
            .iter()
            .map(|message| {
                encoder
                    .encode_at(message, columns, &mut coeffs, &mut scratch)
                    .map(scaled)
            })
            .collect::<Result<Vec<_>>>()?
    };

    Ok(OpenedWeights {
        columns: columns.to_vec(),
        rows,
        rows_used,
        target: target * scale,
    })
}

/// Writes leaf `j` as the hash of column `j`: hardware-basis bytes of
/// its `rows` cells `cell(j, r)`, top to bottom, then `Tag::OuterLeaf`.
pub fn column_leaves<F: TowerField, H: Hasher>(
    rows: usize,
    cell: impl Fn(usize, usize) -> Flat<F>,
    leaves: &mut [H::Digest],
    preimages: &mut Vec<u8>,
) -> Result<()> {
    let width = F::ZERO.serialized_size();
    let len = rows * width + 1;

    preimages.resize(LEAF_BATCH.min(leaves.len()) * len, 0);

    for (b, slots) in leaves.chunks_mut(LEAF_BATCH).enumerate() {
        let batch = &mut preimages[..slots.len() * len];
        for (j, preimage) in batch.chunks_exact_mut(len).enumerate() {
            let (cells, tag) = preimage.split_at_mut(rows * width);
            for (r, bytes) in cells.chunks_exact_mut(width).enumerate() {
                cell(b * LEAF_BATCH + j, r)
                    .into_raw()
                    .serialize(bytes)
                    .map_err(|()| Error::Protocol {
                        protocol: "ligero",
                        message: "leaf cell does not fill its field's width",
                    })?;
            }

            tag[0] = Tag::OuterLeaf as u8;
        }

        H::digest_many(batch, len, slots);
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Config;
    use alloc::vec;
    use alloc::vec::Vec;
    use hekate_math::{Block128, Block256, CanonicalSerialize, TowerField};

    const OPENED: [usize; 4] = [1, 9, 40, 77];

    type F = Block256;

    fn geometry() -> OuterGeometry {
        Config::prod().outer_geom(75, 4_000, 2_384, 256).unwrap()
    }

    fn geometries() -> Vec<OuterGeometry> {
        let config = Config::prod();

        [(1, 1, 0), (75, 4_000, 2_384), (1_025, 40_000, 34_648)]
            .iter()
            .map(|&(scalars, claims, wires)| {
                config.outer_geom(scalars, claims, wires, 256).unwrap()
            })
            .collect()
    }

    fn mix(seed: u128) -> Flat<F> {
        let lo = seed
            .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .wrapping_add(0x51ed_2701);

        F::new(Block128(lo), Block128(!lo)).to_hardware()
    }

    fn message(geom: &OuterGeometry, salt: u128) -> Vec<Flat<F>> {
        let mut row = vec![Flat::from_raw(F::ZERO); geom.domain_len];
        for (i, slot) in row[..geom.code_len].iter_mut().enumerate() {
            *slot = mix(i as u128 + salt);
        }

        row
    }

    fn opening_at(rows: &[Vec<Flat<F>>], columns: &[usize]) -> Opening<F> {
        Opening {
            columns: columns
                .iter()
                .map(|&c| (c, rows.iter().map(|r| r[c]).collect()))
                .collect(),
            multiproof: Multiproof::default(),
        }
    }

    fn encoded(encoder: &RowEncoder<F>, geom: &OuterGeometry, salt: u128) -> Vec<Flat<F>> {
        let mut row = message(geom, salt);
        encoder.encode(&mut row).unwrap();

        row
    }

    fn product_row(
        encoder: &RowEncoder<F>,
        geom: &OuterGeometry,
        values: &[Flat<F>],
    ) -> Vec<Flat<F>> {
        let mut row = vec![Flat::from_raw(F::ZERO); geom.domain_len];
        row[..values.len()].copy_from_slice(values);

        encoder.encode_product(&mut row).unwrap();

        row
    }

    /// Hull-Dobell: `37x + 11` has full
    /// period on a power-of-two modulus.
    fn spread_columns(geom: &OuterGeometry) -> Vec<usize> {
        let mut columns = Vec::with_capacity(geom.queries);
        let mut c = 0usize;

        while columns.len() < geom.queries {
            c = (c * 37 + 11) % geom.domain_len;

            if !columns.contains(&c) {
                columns.push(c);
            }
        }

        columns
    }

    fn rank(mut rows: Vec<Vec<Flat<F>>>) -> usize {
        let zero = Flat::from_raw(F::ZERO);
        let cols = rows.first().map_or(0, Vec::len);

        let mut rank = 0;
        for col in 0..cols {
            let Some(pivot) = (rank..rows.len()).find(|&r| rows[r][col] != zero) else {
                continue;
            };

            rows.swap(rank, pivot);

            let inv = rows[rank][col].to_tower().invert().to_hardware();
            for v in rows[rank][col..].iter_mut() {
                *v *= inv;
            }

            let pivot_row = rows[rank].clone();

            for (r, row) in rows.iter_mut().enumerate() {
                if r == rank || row[col] == zero {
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

    fn wire_form(encoder: &RowEncoder<F>, response: &[Flat<F>], len: usize) -> Vec<Flat<F>> {
        encoder.coefficients(response).unwrap()[..len].to_vec()
    }

    fn interleaved_response(
        rows: &[Vec<Flat<F>>],
        coeffs: &[Flat<F>],
        mask: usize,
        domain_len: usize,
    ) -> Vec<Flat<F>> {
        (0..domain_len)
            .map(|c| {
                let mut acc = rows[mask][c];
                for (r, k) in coeffs.iter().enumerate() {
                    acc += *k * rows[r][c];
                }

                acc
            })
            .collect()
    }

    fn check_outer_leaf_tag<H: Hasher>() {
        let rows = 5;

        let cell = |j: usize, r: usize| {
            let lo = (j * rows + r + 1) as u128;
            let lo = lo.wrapping_mul(0x9E37_79B9_7F4A_7C15_F39C_C060_5CED_C835);

            F::new(Block128(lo), Block128(!lo)).to_hardware()
        };

        // One full batch and tail of three, short of 4-lane group
        let mut leaves = vec![H::Digest::ZERO; LEAF_BATCH + 3];
        let mut preimages = Vec::new();

        // A first call leaves longer preimages in the buffer.
        column_leaves::<F, H>(rows + 1, cell, &mut leaves, &mut preimages).unwrap();
        column_leaves::<F, H>(rows, cell, &mut leaves, &mut preimages).unwrap();

        for (j, leaf) in leaves.iter().enumerate() {
            let mut preimage: Vec<u8> = (0..rows)
                .flat_map(|r| cell(j, r).into_raw().to_bytes())
                .collect();

            preimage.push(Tag::OuterLeaf as u8);

            assert_eq!(*leaf, H::digest(&preimage), "column {j}");
        }
    }

    #[test]
    fn code_domain_is_disjoint_from_message_domain() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();
        let log_n = geom.domain_len.ilog2() as usize;

        assert_ne!(vanish_eval(log_n, encoder.code_shift.to_tower()), F::ZERO);
    }

    #[test]
    fn encoding_is_linear() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();

        let mut a = message(&geom, 1);
        let mut b = message(&geom, 5_000);
        let mut sum: Vec<Flat<F>> = a.iter().zip(&b).map(|(x, y)| *x + *y).collect();

        encoder.encode(&mut a).unwrap();
        encoder.encode(&mut b).unwrap();
        encoder.encode(&mut sum).unwrap();

        for i in 0..geom.domain_len {
            assert_eq!(a[i] + b[i], sum[i]);
        }
    }

    #[test]
    fn zero_message_encodes_to_zero_codeword() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();
        let mut row = vec![Flat::from_raw(F::ZERO); geom.domain_len];

        encoder.encode(&mut row).unwrap();

        assert!(row.iter().all(|v| *v == Flat::from_raw(F::ZERO)));
    }

    #[test]
    fn encoding_agrees_with_coefficient_path() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();

        let coeffs: Vec<Flat<F>> = (0..geom.code_len).map(|i| mix(i as u128 + 77)).collect();

        let mut evals = vec![Flat::from_raw(F::ZERO); geom.domain_len];
        evals[..geom.code_len].copy_from_slice(&coeffs);

        AdditiveFft::<F>::new(geom.code_len.ilog2())
            .unwrap()
            .forward_scalar(&mut evals[..geom.code_len])
            .unwrap();

        let mut direct = vec![Flat::from_raw(F::ZERO); geom.domain_len];
        direct[..geom.code_len].copy_from_slice(&coeffs);

        AdditiveFft::<F>::new(geom.domain_len.ilog2())
            .unwrap()
            .forward_coset_scalar(&mut direct, encoder.code_shift)
            .unwrap();

        encoder.encode(&mut evals).unwrap();

        assert_eq!(evals, direct);
    }

    /// The bijection behind the length gate:
    /// it accepts what `is_codeword` used to accept.
    #[test]
    fn coefficients_invert_evaluate_at_both_degree_bounds() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();

        let all: Vec<usize> = (0..geom.domain_len).collect();

        for len in [geom.code_len, 2 * geom.code_len] {
            let coeffs: Vec<Flat<F>> = (0..len).map(|i| mix((i + len) as u128 + 5)).collect();
            let codeword = encoder.evaluate_at(&coeffs, &all).unwrap();
            let back = encoder.coefficients(&codeword).unwrap();

            assert_eq!(codeword.len(), geom.domain_len, "{len}");
            assert_eq!(back[..len], coeffs[..], "{len}");
            assert!(
                back[len..].iter().all(|c| *c == Flat::from_raw(F::ZERO)),
                "{len}"
            );
        }
    }

    #[test]
    fn nonzero_message_is_far_from_zero() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();
        let mut row = message(&geom, 31);

        encoder.encode(&mut row).unwrap();

        let zeros = row
            .iter()
            .filter(|v| **v == Flat::from_raw(F::ZERO))
            .count();

        assert!(zeros < geom.code_len);
    }

    #[test]
    fn wrong_length_buffer_is_rejected() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();
        let mut row = vec![Flat::from_raw(F::ZERO); geom.domain_len - 1];

        assert!(encoder.encode(&mut row).is_err());
    }

    /// `coeffs.len()` is the only degree gate;
    /// a codeword is all the wire can express.
    #[test]
    fn interleaved_test_rejects_wrong_degree_bound() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();

        let rows: Vec<Vec<Flat<F>>> = (0..4)
            .map(|i| encoded(&encoder, &geom, 100 * i + 1))
            .collect();

        let coeffs = DrawnChallenges {
            values: (0..3).map(|i| mix(i as u128 + 7_000)).collect(),
        };
        let mask = 3;

        let honest = interleaved_response(&rows, &coeffs.values, mask, geom.domain_len);
        let wire = wire_form(&encoder, &honest, geom.code_len);
        let opening = opening_at(&rows, &OPENED);
        let k = geom.code_len;

        assert!(verify_interleaved(
            &encoder,
            &wire,
            k,
            &coeffs,
            &[0, 1, 2],
            mask,
            &opening
        ));

        let mut long = wire.clone();
        long.push(Flat::from_raw(F::ONE));

        assert!(!verify_interleaved(
            &encoder,
            &long,
            k,
            &coeffs,
            &[0, 1, 2],
            mask,
            &opening
        ));

        assert!(!verify_interleaved(
            &encoder,
            &wire[..wire.len() - 1],
            k,
            &coeffs,
            &[0, 1, 2],
            mask,
            &opening
        ));
    }

    #[test]
    fn mask_interleaved_test_takes_degree_below_2k() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();
        let k = geom.code_len;

        let masks = [0, 1];
        let blind = masks.len();

        let rows: Vec<Vec<Flat<F>>> = (0..=blind)
            .map(|r| {
                let values: Vec<Flat<F>> =
                    (0..2 * k).map(|c| mix((c + 3_000 * r) as u128)).collect();

                product_row(&encoder, &geom, &values)
            })
            .collect();

        let coeffs = DrawnChallenges {
            values: vec![mix(12_001), mix(12_002)],
        };
        let response = interleaved_response(&rows, &coeffs.values, blind, geom.domain_len);
        let opening = opening_at(&rows, &OPENED);

        assert!(verify_interleaved(
            &encoder,
            &wire_form(&encoder, &response, 2 * k),
            2 * k,
            &coeffs,
            &masks,
            blind,
            &opening
        ));

        assert!(!verify_interleaved(
            &encoder,
            &wire_form(&encoder, &response, k),
            k,
            &coeffs,
            &masks,
            blind,
            &opening
        ));
    }

    #[test]
    fn interleaved_test_rejects_column_that_misses_response() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();

        let rows: Vec<Vec<Flat<F>>> = (0..4)
            .map(|i| encoded(&encoder, &geom, 200 * i + 3))
            .collect();

        let coeffs = DrawnChallenges {
            values: (0..3).map(|i| mix(i as u128 + 8_000)).collect(),
        };
        let mask = 3;

        let response = interleaved_response(&rows, &coeffs.values, mask, geom.domain_len);
        let mut opening = opening_at(&rows, &OPENED);

        opening.columns[0].1[0] += Flat::from_raw(F::ONE);

        assert!(!verify_interleaved(
            &encoder,
            &wire_form(&encoder, &response, geom.code_len),
            geom.code_len,
            &coeffs,
            &[0, 1, 2],
            mask,
            &opening,
        ));
    }

    #[test]
    fn shared_row_error_cancels_only_under_equal_weights() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();
        let k = geom.code_len;

        let error: Vec<Flat<F>> = (0..geom.domain_len)
            .map(|c| mix(c as u128 + 9_000))
            .collect();

        let mut rows: Vec<Vec<Flat<F>>> = (0..3)
            .map(|i| encoded(&encoder, &geom, 300 * i + 5))
            .collect();

        for row in &mut rows[..2] {
            for (v, &e) in row.iter_mut().zip(&error) {
                *v += e;
            }
        }

        let blind = 2;
        let opening = opening_at(&rows, &OPENED);

        let accepts = |values: Vec<Flat<F>>| {
            let weights = DrawnChallenges { values };
            let response = interleaved_response(&rows, &weights.values, blind, geom.domain_len);

            verify_interleaved(
                &encoder,
                &wire_form(&encoder, &response, k),
                k,
                &weights,
                &[0, 1],
                blind,
                &opening,
            )
        };

        assert!(accepts(vec![mix(1), mix(1)]));
        assert!(!accepts(vec![mix(1), mix(2)]));
    }

    #[test]
    fn linear_test_rejects_wrong_target() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();
        let k = geom.code_len;

        let data_msgs: Vec<Vec<Flat<F>>> = (0..2).map(|i| message(&geom, 300 * i + 11)).collect();
        let weight_msgs: Vec<Vec<Flat<F>>> = (0..2)
            .map(|i| {
                (0..geom.message_len)
                    .map(|c| mix(c as u128 + 400 * i + 17))
                    .collect()
            })
            .collect();

        let mut target = Flat::from_raw(F::ZERO);
        for (w, u) in weight_msgs.iter().zip(&data_msgs) {
            for c in 0..geom.message_len {
                target += w[c] * u[c];
            }
        }

        let mut rows: Vec<Vec<Flat<F>>> = data_msgs
            .iter()
            .map(|m| {
                let mut row = m.clone();
                encoder.encode(&mut row).unwrap();

                row
            })
            .collect();

        let mut mask: Vec<Flat<F>> = (0..2 * k).map(|c| mix(c as u128 + 991)).collect();
        mask[k - 1] = mask[..k - 1]
            .iter()
            .fold(Flat::from_raw(F::ZERO), |a, b| a + *b);

        rows.push(product_row(&encoder, &geom, &mask));

        let challenges = LinearChallenges {
            scale: mix(23),
            tensor: Vec::new(),
        };

        let batch = |target| LinearBatch::new(&challenges, weight_msgs.clone(), target);

        let honest = batch(target);
        let weights: Vec<Vec<Flat<F>>> = honest
            .weights()
            .iter()
            .map(|m| {
                let mut row = vec![Flat::from_raw(F::ZERO); geom.domain_len];
                row[..m.len()].copy_from_slice(m);

                encoder.encode(&mut row).unwrap();

                row
            })
            .collect();

        let mask = 2;
        let response: Vec<Flat<F>> = (0..geom.domain_len)
            .map(|c| {
                let mut acc = rows[mask][c];
                for (w, u) in weights.iter().zip(&rows) {
                    acc += w[c] * u[c];
                }

                acc
            })
            .collect();

        let opening = opening_at(&rows, &OPENED);
        let wire = wire_form(&encoder, &response, 2 * geom.code_len);

        let opened = |batch: LinearBatch<F>| weights_at_columns(&encoder, batch, &OPENED).unwrap();

        assert!(verify_linear(
            &encoder,
            &wire,
            &opened(honest),
            mask,
            &opening
        ));

        assert!(!verify_linear(
            &encoder,
            &wire,
            &opened(batch(target + Flat::from_raw(F::ONE))),
            mask,
            &opening,
        ));
    }

    #[test]
    fn quadratic_test_rejects_broken_triple() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();
        let k = geom.code_len;

        let build = |break_triple: bool| -> (Vec<Vec<Flat<F>>>, Vec<Flat<F>>) {
            let x = message(&geom, 501);
            let y = message(&geom, 607);

            let mut z = message(&geom, 709);
            for c in 0..geom.message_len {
                z[c] = x[c] * y[c];
            }

            if break_triple {
                z[0] += Flat::from_raw(F::ONE);
            }

            let mut rows: Vec<Vec<Flat<F>>> = [x, y, z]
                .into_iter()
                .map(|mut m| {
                    encoder.encode(&mut m).unwrap();

                    m
                })
                .collect();

            let mut mask = vec![Flat::from_raw(F::ZERO); 2 * k];
            for (c, slot) in mask[geom.message_len..].iter_mut().enumerate() {
                *slot = mix(c as u128 + 811);
            }

            rows.push(product_row(&encoder, &geom, &mask));

            let r_quad = [mix(1_009)];
            let response: Vec<Flat<F>> = (0..geom.domain_len)
                .map(|c| rows[3][c] + r_quad[0] * (rows[0][c] * rows[1][c] - rows[2][c]))
                .collect();

            (rows, response)
        };

        let mask = 3;

        let triples = [[0usize, 1, 2]];
        let r_quad = DrawnChallenges {
            values: vec![mix(1_009)],
        };

        let (rows, response) = build(false);

        assert!(verify_quadratic(
            &encoder,
            &wire_form(&encoder, &response, 2 * k),
            &triples,
            &r_quad,
            mask,
            geom.message_len,
            &opening_at(&rows, &OPENED),
        ));

        let (rows, response) = build(true);

        assert!(!verify_quadratic(
            &encoder,
            &wire_form(&encoder, &response, 2 * k),
            &triples,
            &r_quad,
            mask,
            geom.message_len,
            &opening_at(&rows, &OPENED),
        ));
    }

    /// Row privacy: an opening is independent of
    /// the row's message (Ligero 2017 Lemma 4.15).
    #[test]
    fn filler_reaches_every_opening_pattern() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();

        let units: Vec<Vec<Flat<F>>> = (geom.message_len..geom.code_len)
            .map(|i| {
                let mut row = vec![Flat::from_raw(F::ZERO); geom.domain_len];
                row[i] = Flat::from_raw(F::ONE);

                encoder.encode(&mut row).unwrap();

                row
            })
            .collect();

        assert_eq!(units.len(), geom.queries + 1);

        for columns in [spread_columns(&geom), (0..geom.queries).collect()] {
            let map: Vec<Vec<Flat<F>>> = units
                .iter()
                .map(|row| columns.iter().map(|&c| row[c]).collect())
                .collect();

            assert_eq!(rank(map), geom.queries);
        }
    }

    /// The masks' constraints live on these 2k values:
    /// encoding must give them back on `W_{log 2k}`.
    #[test]
    fn product_row_keeps_its_values() {
        for geom in geometries() {
            let encoder = RowEncoder::<F>::new(&geom).unwrap();
            let values: Vec<Flat<F>> = (0..2 * geom.code_len)
                .map(|c| mix(c as u128 + 4_201))
                .collect();

            let row = product_row(&encoder, &geom, &values);

            assert_eq!(
                encoder.message_evaluations(&row).unwrap().unwrap(),
                values,
                "n {}",
                geom.domain_len
            );
        }
    }

    #[test]
    fn evaluate_at_matches_full_coset_transform() {
        for geom in geometries() {
            let encoder = RowEncoder::<F>::new(&geom).unwrap();
            let code = AdditiveFft::<F>::new(geom.domain_len.ilog2()).unwrap();

            let mut spread = spread_columns(&geom);
            spread.sort_unstable();

            let all: Vec<usize> = (0..geom.domain_len).collect();
            let edges = vec![0, geom.domain_len - 1];

            for len in [geom.code_len, 2 * geom.code_len] {
                let coeffs: Vec<Flat<F>> = (0..len).map(|i| mix((i + 3 * len) as u128)).collect();

                let mut full = vec![Flat::from_raw(F::ZERO); geom.domain_len];
                full[..len].copy_from_slice(&coeffs);

                code.forward_coset_scalar(&mut full, encoder.code_shift)
                    .unwrap();

                for columns in [&OPENED.to_vec(), &spread, &edges, &all] {
                    let want: Vec<Flat<F>> = columns.iter().map(|&c| full[c]).collect();

                    assert_eq!(
                        encoder.evaluate_at(&coeffs, columns).unwrap(),
                        want,
                        "n {} len {len}",
                        geom.domain_len
                    );
                }
            }
        }
    }

    #[test]
    fn weights_at_columns_match_encoded_rows() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();

        let messages: Vec<Vec<Flat<F>>> = [geom.message_len, geom.code_len, 1]
            .iter()
            .enumerate()
            .map(|(r, &len)| (0..len).map(|c| mix((c + 7_000 * r) as u128)).collect())
            .collect();

        let mut spread = spread_columns(&geom);
        spread.sort_unstable();

        let challenges = LinearChallenges {
            scale: mix(23),
            tensor: Vec::new(),
        };

        let batch = LinearBatch::new(&challenges, messages, Flat::from_raw(F::ZERO));
        let scaled = batch.weights();
        let opened = weights_at_columns(&encoder, batch, &spread).unwrap();

        for (message, row) in scaled.iter().zip(&opened.rows) {
            let mut full = vec![Flat::from_raw(F::ZERO); geom.domain_len];
            full[..message.len()].copy_from_slice(message);

            encoder.encode(&mut full).unwrap();

            let want: Vec<Flat<F>> = spread.iter().map(|&c| full[c]).collect();

            assert_eq!(*row, want);
        }
    }

    #[test]
    fn evaluation_rejects_unsorted_or_outside_columns() {
        let geom = geometry();
        let encoder = RowEncoder::<F>::new(&geom).unwrap();
        let coeffs: Vec<Flat<F>> = (0..geom.code_len).map(|i| mix(i as u128)).collect();

        let challenges = LinearChallenges {
            scale: mix(23),
            tensor: Vec::new(),
        };

        let batch = LinearBatch::new(&challenges, vec![coeffs.clone()], Flat::from_raw(F::ZERO));

        assert!(encoder.evaluate_at(&coeffs, &[9, 1]).is_err());
        assert!(encoder.evaluate_at(&coeffs, &[1, geom.domain_len]).is_err());
        assert!(weights_at_columns(&encoder, batch, &[40, 9]).is_err());
    }

    #[test]
    fn linear_tensor_is_product_over_set_bits() {
        let [a, b, c] = [mix(11), mix(12), mix(13)];
        let one = Flat::from_raw(F::ONE);

        let challenges = |tensor: Vec<Flat<F>>| LinearChallenges {
            scale: mix(10),
            tensor,
        };

        assert_eq!(challenges(vec![]).tensor(1).unwrap(), vec![one]);
        assert_eq!(challenges(vec![a]).tensor(2).unwrap(), vec![one, a]);
        assert_eq!(
            challenges(vec![a, b]).tensor(4).unwrap(),
            vec![one, a, b, a * b]
        );

        assert_eq!(
            challenges(vec![a, b, c]).tensor(8).unwrap(),
            vec![one, a, b, a * b, c, a * c, b * c, a * b * c],
        );
    }

    #[test]
    fn linear_tensor_truncates_within_its_count() {
        let challenges = LinearChallenges {
            scale: mix(10),
            tensor: vec![mix(11), mix(12)],
        };

        let full = challenges.tensor(4).unwrap();

        assert_eq!(challenges.tensor(3).unwrap(), full[..3]);
        assert!(challenges.tensor(2).is_err());
        assert!(challenges.tensor(5).is_err());
    }

    #[test]
    fn linear_batch_scales_every_weight_and_target() {
        let zero = Flat::from_raw(F::ZERO);
        let scale = mix(10);

        let challenges = LinearChallenges {
            scale,
            tensor: Vec::new(),
        };

        let weights = vec![vec![mix(1), mix(2)], vec![zero, zero], vec![zero, mix(3)]];
        let batch = LinearBatch::new(&challenges, weights, mix(4));

        assert_eq!(batch.rows(), [0, 2]);
        assert_eq!(
            batch.weights(),
            [
                vec![scale * mix(1), scale * mix(2)],
                vec![zero, scale * mix(3)]
            ]
        );

        assert_eq!(batch.target(), scale * mix(4));
    }

    #[cfg(feature = "blake3")]
    #[test]
    fn blake3_outer_leaf_ends_in_its_tag() {
        check_outer_leaf_tag::<hekate_crypto::blake3::Blake3Hasher>();
    }

    #[cfg(feature = "sha2")]
    #[test]
    fn sha256_outer_leaf_ends_in_its_tag() {
        check_outer_leaf_tag::<hekate_crypto::sha256::Sha256Hasher>();
    }

    #[cfg(feature = "sha3")]
    #[test]
    fn sha3_outer_leaf_ends_in_its_tag() {
        check_outer_leaf_tag::<hekate_crypto::sha3::Sha3_256Hasher>();
    }
}
