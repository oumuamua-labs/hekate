// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! The fixed tree, one pool tree over every table's pinned
//! columns and rank clocks, whose root the verifier derives
//! from the program at its keyed heights and configuration.

use alloc::vec;
use alloc::vec::Vec;
use hekate_core::errors::{self, Error};
use hekate_core::fold::{CodeField, PolyKind, TreeKind};
use hekate_core::trace::{ColumnType, TraceColumn, get_col_views};
use hekate_crypto::merkle::{MerkleArity, MerkleTree, Tag, hash_symbol_leaves, reduce_subtrees};
use hekate_crypto::{Digest, Hasher};
use hekate_math::{
    AdditiveFft, BinaryFieldExtras, Bit, Block8, Block16, Block32, Block64, Block128, CantorBasis,
    Flat, FlatPromote, HardwareField, TowerField,
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

use crate::expander::{ColumnRead, VirtualExpander};
use crate::fold_pool::{FoldPool, PoolTable};
use crate::permutation::RankClock;
use crate::{FixedColumn, FixedShape};

trait CodeSymbol: TowerField + HardwareField + BinaryFieldExtras + From<Bit> {
    fn lift(column: &TraceColumn, out: &mut [Flat<Self>]) -> errors::Result<()>;
}

const SUBTREES_PER_TASK: usize = 64;

/// Leaf hashes a task holds at most, 128 KiB of 32-byte
/// digests; a subtree above it is a task of its own.
const LEAVES_PER_TASK: usize = 1 << 12;

struct LeafScratch<'a, D> {
    leaves: Vec<D>,
    preimages: Vec<u8>,
    parts: Vec<(&'a [u8], usize)>,
}

/// Pins of one physical column: one on the whole
/// column, or one on each tower bit plane by bit.
pub(crate) enum ColumnPins<'a, F> {
    Whole(&'a FixedShape<F>),
    Planes(Vec<&'a FixedShape<F>>),
}

struct Member {
    table: usize,
    rows: usize,
    run: usize,
}

impl Member {
    fn encode(
        &self,
        columns: &[TraceColumn],
        log_inv_rate: usize,
        coset: usize,
        code: &mut TraceColumn,
    ) -> errors::Result<()> {
        let rows = self.rows;
        match code {
            TraceColumn::B32(cells) => encode_coset(columns, rows, log_inv_rate, coset, cells),
            TraceColumn::B64(cells) => encode_coset(columns, rows, log_inv_rate, coset, cells),
            TraceColumn::B128(cells) => encode_coset(columns, rows, log_inv_rate, coset, cells),
            TraceColumn::Bit(_) | TraceColumn::B8(_) | TraceColumn::B16(_) => {
                Err(Error::Protocol {
                    protocol: "fixed_tree",
                    message: "code buffer outside the code fields",
                })
            }
        }
    }
}

macro_rules! code_symbol {
    ($field:ty, [$($lift:ident),*], [$($wide:ident),*]) => {
        impl CodeSymbol for $field {
            fn lift(column: &TraceColumn, out: &mut [Flat<Self>]) -> errors::Result<()> {
                if column.len() != out.len() {
                    return Err(Error::Protocol {
                        protocol: "fixed_tree",
                        message: "fixed column height differs from its table",
                    });
                }

                match column {
                    TraceColumn::Bit(bits) => {
                        for (cell, &bit) in out.iter_mut().zip(bits) {
                            *cell = Flat::from_raw(<$field>::from(bit));
                        }
                    }
                    $(TraceColumn::$lift(cells) => <$field>::promote_flat_batch(cells, out),)*
                    $(TraceColumn::$wide(_) => return Err(Error::Protocol {
                        protocol: "fixed_tree",
                        message: "fixed column wider than its code field",
                    }),)*
                }

                Ok(())
            }
        }
    };
}

code_symbol!(Block32, [B8, B16, B32], [B64, B128]);
code_symbol!(Block64, [B8, B16, B32, B64], [B128]);
code_symbol!(Block128, [B8, B16, B32, B64, B128], []);

/// One table's fixed data: physical layout,
/// expander, pins and ordered endpoints' clocks.
pub struct FixedSource<'a, F> {
    pub layout: &'a [ColumnType],
    pub expander: Option<&'a VirtualExpander>,
    pub pins: &'a [FixedColumn<F>],
    pub clocks: &'a [Option<RankClock>],
}

/// Pool tree over every table's pinned columns and rank
/// clocks, with each pool table's columns in block order.
pub struct FixedTree<H: Hasher> {
    tree: MerkleTree<Block128, H>,
    columns: Vec<Vec<TraceColumn>>,
}

impl<H: Hasher> FixedTree<H> {
    /// Commits each pool table's fixed polynomial, levels below
    /// `floor` pruned; `None` when the layout has no fixed tree.
    /// Errs on sources unlike the pool or pins outside their field.
    pub fn new<F: TowerField + HardwareField>(
        pool: &FoldPool,
        sources: &[FixedSource<'_, F>],
        floor: usize,
    ) -> errors::Result<Option<Self>> {
        let layout = pool.layout();

        let Some(tree) = layout
            .trees()
            .iter()
            .find(|t| t.kind == TreeKind::Polys(PolyKind::Fixed))
        else {
            return Ok(None);
        };

        if sources.len() != pool.tables().len() {
            return Err(unlike_pool());
        }

        #[cfg(feature = "parallel")]
        let tables = pool.tables().par_iter().zip(sources.par_iter());

        #[cfg(not(feature = "parallel"))]
        let tables = pool.tables().iter().zip(sources);

        let columns = tables
            .map(|(table, source)| table_columns(table, source))
            .collect::<errors::Result<Vec<_>>>()?;

        let log_inv_rate = layout.log_inv_rate();

        let mut owner = vec![None; layout.polys().len()];
        for (table, pooled) in pool.tables().iter().enumerate() {
            if let Some(poly) = pooled.fixed {
                owner[poly] = Some(table);
            }
        }

        let mut members = Vec::with_capacity(tree.polys.len());
        let mut codes = Vec::with_capacity(tree.polys.len());

        for &poly in &tree.polys {
            let Some(table) = owner[poly] else {
                return Err(unlike_pool());
            };

            if pool.noise_blocks(poly) != 0 {
                return Err(Error::Protocol {
                    protocol: "fixed_tree",
                    message: "fixed polynomial carries noise blocks",
                });
            }

            let fold = &layout.polys()[poly];

            members.push(Member {
                table,
                rows: 1 << pool.tables()[table].num_vars,
                run: fold.field.bytes() << fold.leaf_vars,
            });

            codes.push(code_buffer(fold.field, fold.vars));
        }

        let coset_log = layout.num_vars() - layout.arity_log();

        let Some(subtree_log) = coset_log.checked_sub(floor) else {
            return Err(Error::Protocol {
                protocol: "fixed_tree",
                message: "floor above one coset's leaves",
            });
        };

        let arity = layout.merkle_arity();
        let span = 1usize << floor;
        let coset_subtrees = 1usize << subtree_log;

        let mut roots = vec![H::Digest::ZERO; coset_subtrees << log_inv_rate];
        for (coset, coset_roots) in roots.chunks_mut(coset_subtrees).enumerate() {
            let encode = |(member, code): (&Member, &mut TraceColumn)| {
                member.encode(&columns[member.table], log_inv_rate, coset, code)
            };

            #[cfg(feature = "parallel")]
            members
                .par_iter()
                .zip(codes.par_iter_mut())
                .try_for_each(encode)?;

            #[cfg(not(feature = "parallel"))]
            members.iter().zip(codes.iter_mut()).try_for_each(encode)?;

            let runs: Vec<(&[u8], usize)> = get_col_views(&codes)
                .into_iter()
                .zip(&members)
                .map(|((bytes, _), member)| (bytes, member.run))
                .collect();

            hash_subtrees::<H>(&runs, span, arity, coset_roots)?;
        }

        let tree = MerkleTree::from_subtree_roots(1 << tree.depth, floor, &roots, arity)?;

        Ok(Some(Self { tree, columns }))
    }

    /// Derives the root alone through [`Self::new`], the stored
    /// subtree roots and one subtree's leaves near equal in count.
    pub fn root<F: TowerField + HardwareField>(
        pool: &FoldPool,
        sources: &[FixedSource<'_, F>],
    ) -> errors::Result<Option<H::Digest>> {
        let layout = pool.layout();
        let coset_log = layout.num_vars() - layout.arity_log();
        let floor = coset_log.min((coset_log + layout.log_inv_rate()) / 2);

        let fixed = Self::new(pool, sources, floor - floor % layout.merkle_arity().log())?;

        Ok(fixed.map(|fixed| fixed.tree.root()))
    }

    /// Returns the tree, levels below its floor pruned.
    pub fn tree(&self) -> &MerkleTree<Block128, H> {
        &self.tree
    }

    /// Returns each pool table's fixed columns in block order.
    pub fn columns(&self) -> &[Vec<TraceColumn>] {
        &self.columns
    }
}

/// Groups a table's overlay pins by the physical column they
/// pin, ascending; errs on a column whose planes mix pinned
/// and witness ones and on two pins of one column.
pub(crate) fn overlay_pins<'a, F>(
    pins: &'a [FixedColumn<F>],
    expander: Option<&VirtualExpander>,
) -> errors::Result<Vec<(usize, ColumnPins<'a, F>)>> {
    let mut reads = Vec::with_capacity(pins.len());
    for pin in pins.iter().filter(|pin| pin.shape.is_overlay()) {
        let read = match expander {
            None => Some(ColumnRead::Whole(pin.col_idx)),
            Some(expander) => expander.column_read(pin.col_idx),
        };

        let Some(read) = read else {
            return Err(Error::Protocol {
                protocol: "fixed_tree",
                message: "pin outside the expanded layout",
            });
        };

        reads.push((read, &pin.shape));
    }

    reads.sort_unstable_by_key(|&(read, _)| match read {
        ColumnRead::Whole(column) => (column, 0),
        ColumnRead::Plane { column, bit, .. } => (column, bit),
    });

    let mut moved = Vec::with_capacity(reads.len());
    for group in reads.chunk_by(|a, b| a.0.column() == b.0.column()) {
        let pins = match group {
            [(ColumnRead::Whole(_), shape)] => ColumnPins::Whole(*shape),
            [(ColumnRead::Plane { planes, .. }, _), ..]
                if group.len() == *planes
                    && group.iter().enumerate().all(
                        |(k, &(read, _))| matches!(read, ColumnRead::Plane { bit, .. } if bit == k),
                    ) =>
            {
                ColumnPins::Planes(group.iter().map(|&(_, shape)| shape).collect())
            }
            _ => {
                return Err(Error::Protocol {
                    protocol: "fixed_tree",
                    message: "column mixes overlay-pinned planes with other planes or carries two pins",
                });
            }
        };

        moved.push((group[0].0.column(), pins));
    }

    Ok(moved)
}

fn table_columns<F: TowerField + HardwareField>(
    table: &PoolTable,
    source: &FixedSource<'_, F>,
) -> errors::Result<Vec<TraceColumn>> {
    let plan = &table.plan;
    let rows = 1usize << table.num_vars;

    let pins = overlay_pins(source.pins, source.expander)?;

    if !pins
        .iter()
        .map(|&(column, _)| column)
        .eq(plan.fixed_columns().iter().copied())
    {
        return Err(unlike_pool());
    }

    let mut columns = Vec::with_capacity(plan.fixed_blocks());
    for (column, pins) in pins {
        let Some(&column_type) = source.layout.get(column) else {
            return Err(unlike_pool());
        };

        columns.push(match pins {
            ColumnPins::Whole(shape) => pin_column(shape, column_type, rows)?,
            ColumnPins::Planes(planes) => plane_column(&planes, column_type, rows)?,
        });
    }

    for clock in source.clocks.iter().flatten() {
        let mut cells = vec![Flat::from_raw(Block128::ZERO); rows];

        clock.accumulate(&mut cells, Flat::from_raw(Block128::ONE))?;
        columns.push(TraceColumn::B128(cells));
    }

    match columns.len() == plan.fixed_blocks() {
        true => Ok(columns),
        false => Err(unlike_pool()),
    }
}

fn pin_column<F: TowerField + HardwareField>(
    shape: &FixedShape<F>,
    column_type: ColumnType,
    rows: usize,
) -> errors::Result<TraceColumn> {
    macro_rules! narrow {
        ($variant:ident, $block:ty, $int:ty) => {{
            let mut cells = vec![Flat::from_raw(<$block>::ZERO); rows];
            fill(shape, &mut cells, |v| {
                low_bytes::<F, { size_of::<$int>() }>(v)
                    .map(|b| <$block>::from(<$int>::from_le_bytes(b)).to_hardware())
            })?;

            TraceColumn::$variant(cells)
        }};
    }

    Ok(match column_type {
        ColumnType::Bit => {
            let mut bits = vec![Bit::ZERO; rows];
            fill(shape, &mut bits, |value| match value {
                v if v == F::ZERO => Ok(Bit::ZERO),
                v if v == F::ONE => Ok(Bit::ONE),
                _ => Err(outside_field()),
            })?;

            TraceColumn::Bit(bits)
        }
        ColumnType::B8 => narrow!(B8, Block8, u8),
        ColumnType::B16 => narrow!(B16, Block16, u16),
        ColumnType::B32 => narrow!(B32, Block32, u32),
        ColumnType::B64 => narrow!(B64, Block64, u64),
        ColumnType::B128 => narrow!(B128, Block128, u128),
    })
}

fn plane_column<F: TowerField>(
    planes: &[&FixedShape<F>],
    column_type: ColumnType,
    rows: usize,
) -> errors::Result<TraceColumn> {
    Ok(match column_type {
        ColumnType::B8 => TraceColumn::B8(packed(planes, rows)?),
        ColumnType::B16 => TraceColumn::B16(packed(planes, rows)?),
        ColumnType::B32 => TraceColumn::B32(packed(planes, rows)?),
        ColumnType::B64 => TraceColumn::B64(packed(planes, rows)?),
        ColumnType::B128 => TraceColumn::B128(packed(planes, rows)?),
        ColumnType::Bit => return Err(planes_unlike_column()),
    })
}

/// Packs tower bit `k` from `planes[k]` as `Σ b_k · φ(2^k)`:
/// φ is GF(2)-linear, one conversion per plane, none per row.
fn packed<F: TowerField, T: HardwareField>(
    planes: &[&FixedShape<F>],
    rows: usize,
) -> errors::Result<Vec<Flat<T>>> {
    if planes.len() != T::BITS {
        return Err(planes_unlike_column());
    }

    let zero = Flat::from_raw(T::ZERO);

    let mut cells = vec![zero; rows];
    for (k, shape) in planes.iter().enumerate() {
        let plane = T::from(1u128 << k).to_hardware();
        fill(shape, &mut cells, |value| match value {
            v if v == F::ZERO => Ok(zero),
            v if v == F::ONE => Ok(plane),
            _ => Err(outside_field()),
        })?;
    }

    Ok(cells)
}

/// Sums each of `shape`'s values into the rows of `out` it
/// covers, the sum its MLE takes; errs on a row past `out`.
fn fill<F, T>(
    shape: &FixedShape<F>,
    out: &mut [T],
    cell: impl Fn(F) -> errors::Result<T>,
) -> errors::Result<()>
where
    F: Copy,
    T: Copy + core::ops::Add<Output = T>,
{
    let rows = out.len();

    let mut add = |row: usize, value: T| match out.get_mut(row) {
        Some(slot) => {
            *slot = *slot + value;

            Ok(())
        }
        None => Err(Error::Protocol {
            protocol: "fixed_tree",
            message: "pin reaches past its table's height",
        }),
    };

    match shape {
        FixedShape::Periodic { period, values } => {
            if values.len() != *period || *period == 0 {
                return Err(malformed_shape());
            }

            for (j, &value) in values.iter().enumerate() {
                let value = cell(value)?;
                for row in (j..rows).step_by(*period) {
                    add(row, value)?;
                }
            }
        }
        FixedShape::Sparse(entries) => {
            for &(row, value) in entries {
                add(row, cell(value)?)?;
            }
        }
        FixedShape::Dense(values) => {
            if values.len() != rows {
                return Err(malformed_shape());
            }

            for (row, &value) in values.iter().enumerate() {
                add(row, cell(value)?)?;
            }
        }
        FixedShape::Cadence {
            stride,
            count,
            origin,
            values,
        } => {
            cadence(*stride, *count, *origin, values, &cell, &mut add)?;
        }
        FixedShape::Segments(segments) => {
            for seg in segments {
                cadence(
                    seg.stride,
                    seg.count,
                    seg.origin,
                    &seg.values,
                    &cell,
                    &mut add,
                )?;
            }
        }
        FixedShape::LastRow | FixedShape::FirstRow | FixedShape::Custom(_) => {
            return Err(Error::Protocol {
                protocol: "fixed_tree",
                message: "substituted shape has no fixed column",
            });
        }
    }

    Ok(())
}

fn cadence<F: Copy, T: Copy>(
    stride: usize,
    count: usize,
    origin: usize,
    values: &[F],
    cell: &impl Fn(F) -> errors::Result<T>,
    add: &mut impl FnMut(usize, T) -> errors::Result<()>,
) -> errors::Result<()> {
    if values.len() != stride || stride == 0 {
        return Err(malformed_shape());
    }

    for (j, &value) in values.iter().enumerate() {
        let value = cell(value)?;
        for k in 0..count {
            add(origin + k * stride + j, value)?;
        }
    }

    Ok(())
}

/// Returns `value`'s low `N` tower bytes;
/// errs when its higher bytes leave the subfield.
fn low_bytes<F: TowerField, const N: usize>(value: F) -> errors::Result<[u8; N]> {
    let mut bytes = [0u8; 32];

    value.serialize(&mut bytes).map_err(|()| outside_field())?;

    if bytes[N..].iter().any(|&b| b != 0) {
        return Err(outside_field());
    }

    let mut low = [0u8; N];
    low.copy_from_slice(&bytes[..N]);

    Ok(low)
}

fn encode_coset<S: CodeSymbol>(
    columns: &[TraceColumn],
    rows: usize,
    log_inv_rate: usize,
    coset: usize,
    out: &mut [Flat<S>],
) -> errors::Result<()> {
    let vars = out.len().trailing_zeros() as usize;

    if columns.len() * rows > out.len() {
        return Err(Error::Protocol {
            protocol: "fixed_tree",
            message: "fixed columns overflow their polynomial",
        });
    }

    let offset = CantorBasis::<S>::new(vars + log_inv_rate)
        .and_then(|basis| basis.point(coset << vars))
        .map_err(|_| transform_failed())?;

    out.fill(Flat::from_raw(S::ZERO));

    for (column, cells) in columns.iter().zip(out.chunks_mut(rows)) {
        S::lift(column, cells)?;
    }

    AdditiveFft::<S>::new(vars as u32)
        .and_then(|fft| fft.forward_coset_scalar(out, offset))
        .map_err(|_| transform_failed())
}

fn hash_subtrees<'a, H: Hasher>(
    runs: &[(&'a [u8], usize)],
    span: usize,
    arity: MerkleArity,
    roots: &mut [H::Digest],
) -> errors::Result<()> {
    let subtrees = (LEAVES_PER_TASK / span).clamp(1, SUBTREES_PER_TASK);

    let reduce = |scratch: &mut LeafScratch<'a, H::Digest>,
                  (c, chunk): (usize, &mut [H::Digest])|
     -> errors::Result<()> {
        let at = c * subtrees * span;
        let leaves = &mut scratch.leaves[..chunk.len() * span];

        scratch.parts.clear();
        scratch.parts.extend(
            runs.iter()
                .map(|&(bytes, run)| (&bytes[at * run..(at + leaves.len()) * run], run)),
        );

        hash_symbol_leaves::<H>(
            &scratch.parts,
            Tag::PoolLeaf,
            leaves,
            &mut scratch.preimages,
        );

        let count = reduce_subtrees::<H>(leaves, span, arity)?;
        chunk.copy_from_slice(&leaves[..count]);

        Ok(())
    };

    let init = || LeafScratch {
        leaves: vec![H::Digest::ZERO; subtrees * span],
        preimages: Vec::new(),
        parts: Vec::with_capacity(runs.len()),
    };

    #[cfg(feature = "parallel")]
    roots
        .par_chunks_mut(subtrees)
        .enumerate()
        .try_for_each_init(init, reduce)?;

    #[cfg(not(feature = "parallel"))]
    {
        let mut scratch = init();
        for pair in roots.chunks_mut(subtrees).enumerate() {
            reduce(&mut scratch, pair)?;
        }
    }

    Ok(())
}

fn code_buffer(field: CodeField, vars: usize) -> TraceColumn {
    let len = 1usize << vars;
    match field {
        CodeField::B32 => TraceColumn::B32(vec![Flat::from_raw(Block32::ZERO); len]),
        CodeField::B64 => TraceColumn::B64(vec![Flat::from_raw(Block64::ZERO); len]),
        CodeField::B128 => TraceColumn::B128(vec![Flat::from_raw(Block128::ZERO); len]),
    }
}

fn unlike_pool() -> Error {
    Error::Protocol {
        protocol: "fixed_tree",
        message: "fixed sources do not match the pool's tables",
    }
}

fn outside_field() -> Error {
    Error::Protocol {
        protocol: "fixed_tree",
        message: "pinned value outside its column's field",
    }
}

fn planes_unlike_column() -> Error {
    Error::Protocol {
        protocol: "fixed_tree",
        message: "pinned planes do not match their column's width",
    }
}

fn malformed_shape() -> Error {
    Error::Protocol {
        protocol: "fixed_tree",
        message: "pin shape values do not match its period or stride",
    }
}

fn transform_failed() -> Error {
    Error::Protocol {
        protocol: "fixed_tree",
        message: "fixed polynomial coset transform failed",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::CadenceSegment;
    use crate::expander::{FixedBlocks, RingSwitchPlan};
    use crate::permutation::{
        EMIT_RANK_LABEL, PermutationCheckSpec, RankTable, Side, Source, TableHeight, rank_clocks,
    };
    use hekate_core::config::Config;
    use hekate_crypto::DefaultHasher;
    use hekate_crypto::merkle::MerkleArity;

    type F = Block128;
    type D = <DefaultHasher as Hasher>::Digest;

    fn config(merkle_arity: MerkleArity) -> Config {
        Config {
            num_queries: 2,
            fold_arity_log: 1,
            early_stop_vars: 0,
            min_security_bits: 0,
            zero_knowledge: false,
            merkle_arity,
            fixed_tree: true,
            ..Config::prod()
        }
    }

    fn shapes() -> [FixedShape<F>; 5] {
        let v = |x: u32| F::from(x);

        [
            FixedShape::Periodic {
                period: 4,
                values: vec![v(7), v(0), v(0xFFFF_FFFF), v(1)],
            },
            FixedShape::Sparse(vec![(3, v(5)), (17, v(1 << 31))]),
            FixedShape::Dense((0..32).map(|row| v(row * 3)).collect()),
            FixedShape::Cadence {
                stride: 5,
                count: 5,
                origin: 2,
                values: vec![v(1), v(0), v(9), v(0), v(4)],
            },
            FixedShape::Segments(vec![
                CadenceSegment {
                    stride: 4,
                    count: 3,
                    origin: 1,
                    values: vec![v(6), v(0), v(0), v(2)],
                },
                CadenceSegment {
                    stride: 3,
                    count: 4,
                    origin: 16,
                    values: vec![v(0), v(8), v(0)],
                },
            ]),
        ]
    }

    #[test]
    fn columns_follow_shapes() {
        let num_vars = 5;
        for shape in shapes() {
            let TraceColumn::B32(cells) =
                pin_column(&shape, ColumnType::B32, 1 << num_vars).unwrap()
            else {
                panic!("B32 pin materialized as another type");
            };

            for (row, &cell) in cells.iter().enumerate() {
                assert_eq!(F::promote_flat(cell), shape.value_at_row(row, num_vars));
            }
        }
    }

    #[test]
    fn planes_pack_tower_bits() {
        let (low, high) = (0xA5u8, 0x3Cu8);
        let bit = |byte: u8, k: usize| F::from(u32::from((byte >> k) & 1));

        let shapes: Vec<FixedShape<F>> = (0..8)
            .map(|k| FixedShape::Periodic {
                period: 2,
                values: vec![bit(low, k), bit(high, k)],
            })
            .collect();

        let planes: Vec<&FixedShape<F>> = shapes.iter().collect();

        let TraceColumn::B8(cells) = plane_column(&planes, ColumnType::B8, 8).unwrap() else {
            panic!("B8 planes materialized as another type");
        };

        for (row, &cell) in cells.iter().enumerate() {
            let byte = if row % 2 == 0 { low } else { high };
            assert_eq!(cell, Block8::from(byte).to_hardware());
        }
    }

    #[test]
    fn root_ignores_floor() {
        let layout = [ColumnType::B32, ColumnType::Bit, ColumnType::B64];
        let [periodic, sparse, ..] = shapes();

        let pins = [
            FixedColumn {
                col_idx: 0,
                shape: periodic,
            },
            FixedColumn {
                col_idx: 2,
                shape: sparse,
            },
        ];

        let sources = [FixedSource {
            layout: &layout,
            expander: None,
            pins: &pins,
            clocks: &[],
        }];

        let fixed = FixedBlocks {
            columns: vec![0, 2],
            clocks: 0,
        };

        let plan = RingSwitchPlan::with_fixed(&layout, None, 0, 0, &[false; 3], fixed).unwrap();

        for arity in [MerkleArity::Two, MerkleArity::Four] {
            let pool = FoldPool::new(&[(&plan, 5)], &config(arity)).unwrap();
            let layout = pool.layout();
            let coset_log = layout.num_vars() - layout.arity_log();

            let roots: Vec<_> = (0..=coset_log)
                .filter(|floor| floor % arity.log() == 0)
                .map(|floor| {
                    FixedTree::<DefaultHasher>::new(&pool, &sources, floor)
                        .unwrap()
                        .unwrap()
                        .tree
                        .root()
                })
                .collect();

            assert!(roots.len() > 1);
            assert!(roots.windows(2).all(|pair| pair[0] == pair[1]));
            assert_eq!(
                FixedTree::<DefaultHasher>::root(&pool, &sources).unwrap(),
                Some(roots[0])
            );
        }
    }

    #[test]
    fn pin_refusals() {
        let wide = FixedShape::Periodic {
            period: 1,
            values: vec![F::from(0x1FFu32)],
        };

        assert!(pin_column(&wide, ColumnType::B8, 4).is_err());

        let expander = VirtualExpander::new()
            .expand_bits(1, ColumnType::B8)
            .build()
            .unwrap();

        let plane_pins: Vec<FixedColumn<F>> = (0..8)
            .map(|col_idx| FixedColumn {
                col_idx,
                shape: FixedShape::Dense(vec![F::ZERO; 4]),
            })
            .collect();

        assert!(overlay_pins(&plane_pins, Some(&expander)).is_ok());
        assert!(overlay_pins(&plane_pins[1..], Some(&expander)).is_err());

        let twice = [plane_pins[0].clone(), plane_pins[0].clone()];

        assert!(overlay_pins(&twice, None).is_err());
    }

    #[test]
    fn root_binds_program() {
        let layout = [ColumnType::B32, ColumnType::Bit];
        let specs = [(
            String::from("ordered"),
            PermutationCheckSpec::new(
                vec![
                    (Source::Column(0), b"k_v"),
                    (Source::EmitRank(Side::Request), EMIT_RANK_LABEL),
                ],
                Some(1),
            ),
        )];

        let pins = |value: u32, emits: [usize; 3]| {
            [
                FixedColumn {
                    col_idx: 0,
                    shape: FixedShape::Periodic {
                        period: 2,
                        values: vec![F::from(value), F::ONE],
                    },
                },
                FixedColumn {
                    col_idx: 1,
                    shape: FixedShape::Sparse(emits.iter().map(|&row| (row, F::ONE)).collect()),
                },
            ]
        };

        let fixed = FixedBlocks {
            columns: vec![0, 1],
            clocks: 1,
        };

        let plan = RingSwitchPlan::with_fixed(&layout, None, 0, 0, &[false; 2], fixed).unwrap();

        let root = |pins: &[FixedColumn<F>], clocked: &[FixedColumn<F>], num_vars: usize| {
            let rank = RankTable {
                specs: &specs,
                fixed: clocked,
                height: TableHeight::Main(num_vars),
            };

            let clocks = rank_clocks(&[rank]).unwrap();
            let pool = FoldPool::new(&[(&plan, num_vars)], &config(MerkleArity::Two)).unwrap();

            let sources = [FixedSource {
                layout: &layout,
                expander: None,
                pins,
                clocks: &clocks[0],
            }];

            FixedTree::<DefaultHasher>::root(&pool, &sources)
                .unwrap()
                .unwrap()
        };

        let shipped = pins(7, [1, 4, 9]);
        let base = root(&shipped, &shipped, 5);

        assert_eq!(base, root(&shipped, &shipped, 5));
        assert_ne!(base, root(&pins(8, [1, 4, 9]), &shipped, 5));
        assert_ne!(base, root(&shipped, &pins(7, [1, 5, 9]), 5));
        assert_ne!(base, root(&shipped, &shipped, 6));
    }

    #[test]
    fn subtree_tasks_match_single_subtrees() {
        // 2^14 leaves of 16 bytes: a task takes 64, 16 and
        // 1 subtrees at spans of 2^6, 2^8 and 2^13 leaves.
        let (count, run) = (1usize << 14, 16);
        let bytes: Vec<u8> = (0..count as u64)
            .flat_map(|leaf| [leaf, !leaf])
            .flat_map(u64::to_le_bytes)
            .collect();

        for span in [1 << 6, 1 << 8, 1 << 13] {
            let mut roots = vec![D::ZERO; count / span];
            hash_subtrees::<DefaultHasher>(&[(&bytes, run)], span, MerkleArity::Two, &mut roots)
                .unwrap();

            let alone: Vec<D> = bytes
                .chunks(span * run)
                .map(|subtree| {
                    let mut leaves = vec![D::ZERO; span];
                    hash_symbol_leaves::<DefaultHasher>(
                        &[(subtree, run)],
                        Tag::PoolLeaf,
                        &mut leaves,
                        &mut Vec::new(),
                    );

                    reduce_subtrees::<DefaultHasher>(&mut leaves, span, MerkleArity::Two).unwrap();

                    leaves[0]
                })
                .collect();

            assert_eq!(roots, alone);
        }
    }

    #[test]
    fn root_binds_every_table() {
        let wide_layout = [ColumnType::B32, ColumnType::B64];
        let narrow_layout = [ColumnType::B32, ColumnType::B32];

        let fixed = FixedBlocks {
            columns: vec![1],
            clocks: 0,
        };

        let wide = RingSwitchPlan::with_fixed(&wide_layout, None, 0, 0, &[false; 2], fixed.clone())
            .unwrap();
        let bare = RingSwitchPlan::new(&narrow_layout, None, 0, 0, &[false; 2]).unwrap();
        let narrow =
            RingSwitchPlan::with_fixed(&narrow_layout, None, 0, 0, &[false; 2], fixed).unwrap();

        let tables = [(&wide, 5), (&bare, 4), (&narrow, 3)];
        let pool = FoldPool::new(&tables, &config(MerkleArity::Two)).unwrap();

        let code = |table: usize| {
            pool.tables()[table]
                .fixed
                .map(|poly| pool.layout().polys()[poly].field)
        };

        assert_eq!(
            [code(0), code(1), code(2)],
            [Some(CodeField::B64), None, Some(CodeField::B32)]
        );

        let pin = |value: u32| {
            [FixedColumn {
                col_idx: 1,
                shape: FixedShape::Periodic {
                    period: 2,
                    values: vec![F::from(value), F::ONE],
                },
            }]
        };

        let root = |wide_pin: u32, narrow_pin: u32| {
            let (wide_pins, narrow_pins) = (pin(wide_pin), pin(narrow_pin));

            let sources = [
                (&wide_layout, &wide_pins[..]),
                (&narrow_layout, &[][..]),
                (&narrow_layout, &narrow_pins[..]),
            ]
            .map(|(layout, pins)| FixedSource {
                layout,
                expander: None,
                pins,
                clocks: &[],
            });

            FixedTree::<DefaultHasher>::root(&pool, &sources)
                .unwrap()
                .unwrap()
        };

        let base = root(7, 9);

        assert_eq!(base, root(7, 9));
        assert_ne!(base, root(8, 9));
        assert_ne!(base, root(7, 10));
    }
}
