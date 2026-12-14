// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use crate::{DefaultHasher, Digest, Hasher};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use core::marker::PhantomData;
use core::mem::MaybeUninit;
use hekate_math::TowerField;
#[cfg(feature = "parallel")]
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

/// Leaves of one subtree a worker hashes whole.
#[cfg(feature = "parallel")]
const SUBTREE_LEAVES: usize = 1024;

const BATCH: usize = 64;
const MAX_NODE_BYTES: usize = 4 * 64 + 1;

pub type Result<T> = core::result::Result<T, Error>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    LeafIndexOutOfBounds {
        leaf_index: usize,
        num_leaves: usize,
    },
    Pruned {
        floor: usize,
    },
    SubtreeMismatch {
        subtree: usize,
    },
    SubtreeTiling {
        num_leaves: usize,
        floor: usize,
        roots: usize,
    },
    SubtreeWidth {
        leaves: usize,
        span: usize,
    },
    UnsupportedArity {
        log: u32,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LeafIndexOutOfBounds {
                leaf_index,
                num_leaves,
            } => write!(
                f,
                "Merkle leaf index out of bounds: leaf_index={leaf_index}, num_leaves={num_leaves}",
            ),
            Self::Pruned { floor } => write!(
                f,
                "Merkle tree stores no level below {floor}: open it with prove_batch_with",
            ),
            Self::SubtreeMismatch { subtree } => write!(
                f,
                "Merkle subtree {subtree} rebuilt to a root the tree does not hold",
            ),
            Self::SubtreeTiling {
                num_leaves,
                floor,
                roots,
            } => write!(
                f,
                "{roots} Merkle subtree roots do not tile {num_leaves} leaves at level {floor}",
            ),
            Self::SubtreeWidth { leaves, span } => write!(
                f,
                "{leaves} Merkle leaf hashes do not tile subtrees of {span}, which must be a power of two",
            ),
            Self::UnsupportedArity { log } => {
                write!(f, "Merkle arity 2^{log} is not one of 2, 4")
            }
        }
    }
}

/// Last byte of every Merkle preimage, one per kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum Tag {
    Node = 0x01,
    Node4 = 0x02,
    PoolLeaf = 0x03,
    OuterLeaf = 0x04,
    RoundLeaf = 0x05,
}

/// Children of every internal node of one tree; four-ary tree
/// of odd depth closes with one binary node at its root.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MerkleArity {
    Two,
    Four,
}

impl MerkleArity {
    /// Returns `log2` of the children per node.
    pub const fn log(self) -> usize {
        match self {
            Self::Two => 1,
            Self::Four => 2,
        }
    }

    /// Returns the children per node.
    pub const fn children(self) -> usize {
        1 << self.log()
    }

    const fn tag(self) -> Tag {
        match self {
            Self::Two => Tag::Node,
            Self::Four => Tag::Node4,
        }
    }
}

impl TryFrom<u32> for MerkleArity {
    type Error = Error;

    fn try_from(log: u32) -> Result<Self> {
        match log {
            1 => Ok(Self::Two),
            2 => Ok(Self::Four),
            _ => Err(Error::UnsupportedArity { log }),
        }
    }
}

/// Opening of a leaf set: the octopus siblings below the [`layer_log`] layer,
/// then the layer nodes no opened path reaches, ascending by position,
/// each a run of digests back to back.
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct Multiproof {
    pub siblings: Vec<u8>,
    pub unreached: Vec<u8>,
}

/// Full sibling paths of the leaves one accepted
/// multiproof opens, beside the nodes of its layer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Expansion<D> {
    /// Nodes of the multiproof layer, ascending by position.
    pub layer: Vec<D>,

    indices: Vec<usize>,
    paths: Vec<D>,
    path_len: usize,
}

impl<D> Expansion<D> {
    /// Returns each opened leaf's index with
    /// its path to the root, ascending by index.
    pub fn paths(&self) -> impl Iterator<Item = (usize, &[D])> {
        self.indices.iter().enumerate().map(|(k, &index)| {
            let path = &self.paths[k * self.path_len..(k + 1) * self.path_len];

            (index, path)
        })
    }
}

/// Merkle tree over digest leaves, its internal nodes of [`MerkleArity`]
/// children; leaves are already hashes, from `hash_symbol_leaves`.
#[derive(Clone, Debug)]
pub struct MerkleTree<F: TowerField, H: Hasher = DefaultHasher> {
    nodes: Vec<MaybeUninit<H::Digest>>,
    num_leaves: usize,
    arity: MerkleArity,

    /// Guard for the `MaybeUninit` nodes:
    /// reading `root`/`prove`/`prove_batch`
    /// before `build_layers` runs is UB.
    built: bool,

    /// Lowest stored level.
    floor: usize,

    _marker: PhantomData<(F, H)>,
}

impl<F: TowerField, H: Hasher> MerkleTree<F, H> {
    /// Build a tree from pre-computed leaf hashes.
    /// Non-power-of-two inputs pad with zero leaves.
    pub fn new(leaves: &[H::Digest], arity: MerkleArity) -> Self {
        let num_leaves = leaves.len();
        if num_leaves == 0 {
            return Self::empty(arity);
        }

        let (mut tree, leaf_offset) = Self::allocate_tree(num_leaves, arity);

        let leaf_layer = &mut tree.nodes[leaf_offset..leaf_offset + tree.num_leaves];

        #[cfg(feature = "parallel")]
        {
            leaf_layer
                .par_iter_mut()
                .with_min_len(256)
                .enumerate()
                .for_each(|(i, slot)| {
                    if i < leaves.len() {
                        slot.write(leaves[i]);
                    } else {
                        slot.write(H::Digest::ZERO);
                    }
                });
        }

        #[cfg(not(feature = "parallel"))]
        {
            for (i, slot) in leaf_layer.iter_mut().enumerate() {
                if i < leaves.len() {
                    slot.write(leaves[i]);
                } else {
                    slot.write(H::Digest::ZERO);
                }
            }
        }

        tree.hash_layers(leaf_offset);

        tree
    }

    /// Builds the tree over `num_leaves` leaves from its
    /// level-`floor` nodes `roots`, storing levels `floor` and up;
    /// errors unless roots at node height tile power-of-two leaves.
    pub fn from_subtree_roots(
        num_leaves: usize,
        floor: usize,
        roots: &[H::Digest],
        arity: MerkleArity,
    ) -> Result<Self> {
        let depth = num_leaves.trailing_zeros() as usize;

        if !(num_leaves.is_power_of_two()
            && floor <= depth
            && is_node_height(floor, depth, arity)
            && roots.len() == num_leaves >> floor)
        {
            return Err(Error::SubtreeTiling {
                num_leaves,
                floor,
                roots: roots.len(),
            });
        }

        let mut tree = Self::new(roots, arity);
        tree.num_leaves = num_leaves;
        tree.floor = floor;

        Ok(tree)
    }

    pub fn num_leaves(&self) -> usize {
        self.num_leaves
    }

    /// Mutable view of the leaf layer for streaming
    /// writes. Slots are `MaybeUninit`, the caller
    /// must populate every slot before `build_layers`.
    pub fn leaves_mut(&mut self, leaf_offset: usize) -> Result<&mut [MaybeUninit<H::Digest>]> {
        if self.floor > 0 {
            return Err(Error::Pruned { floor: self.floor });
        }

        Ok(&mut self.nodes[leaf_offset..leaf_offset + self.num_leaves])
    }

    pub fn root(&self) -> H::Digest {
        if self.nodes.is_empty() {
            return H::Digest::ZERO;
        }

        // SAFETY:
        // `self.built` means every node
        // slot has been initialized.
        assert!(self.built, "MerkleTree::root called before build_layers");

        unsafe { self.nodes[0].assume_init() }
    }

    /// Sibling path from `leaf_index` up to the root.
    pub fn prove(&self, leaf_index: usize) -> Result<Vec<H::Digest>> {
        // SAFETY:
        // see `root`, requires `built`.
        assert!(
            self.nodes.is_empty() || self.built,
            "MerkleTree::prove called before build_layers"
        );

        if self.floor > 0 {
            return Err(Error::Pruned { floor: self.floor });
        }

        if leaf_index >= self.num_leaves {
            return Err(Error::LeafIndexOutOfBounds {
                leaf_index,
                num_leaves: self.num_leaves,
            });
        }

        let depth = self.num_leaves.trailing_zeros() as usize;

        let mut proof = Vec::with_capacity(path_digests(depth, 0, self.arity));
        let mut position = leaf_index;
        let mut width = self.num_leaves;

        while width > 1 {
            let step = step(depth - width.trailing_zeros() as usize, depth, self.arity);
            let first = position >> step.log() << step.log();
            let offset = self.offset(width);

            for child in (first..first + step.children()).filter(|&child| child != position) {
                proof.push(unsafe { self.nodes[offset + child].assume_init() });
            }

            position >>= step.log();
            width >>= step.log();
        }

        Ok(proof)
    }

    /// Verify a sibling path against `root`.
    /// `leaf_hash` is already the leaf digest.
    pub fn verify(
        root: &H::Digest,
        leaf_hash: H::Digest,
        mut leaf_index: usize,
        proof: &[H::Digest],
        arity: MerkleArity,
    ) -> bool {
        let mut current = leaf_hash;
        let mut rest = proof;

        while !rest.is_empty() {
            let step = match (arity, rest.len()) {
                (MerkleArity::Four, 2) => return false,
                (MerkleArity::Four, 1) => MerkleArity::Two,
                (arity, _) => arity,
            };

            let (siblings, tail) = rest.split_at(step.children() - 1);
            let slot = leaf_index & (step.children() - 1);

            let mut children = [H::Digest::ZERO; 4];
            children[..slot].copy_from_slice(&siblings[..slot]);
            children[slot] = current;
            children[slot + 1..step.children()].copy_from_slice(&siblings[slot..]);

            current = hash_node::<H>(&children[..step.children()], step);
            leaf_index >>= step.log();
            rest = tail;
        }

        leaf_index == 0 && &current == root
    }

    // =================================
    // Helpers
    // =================================

    pub fn allocate_tree(num_leaves: usize, arity: MerkleArity) -> (Self, usize) {
        let pow2_leaves = if num_leaves.is_power_of_two() {
            num_leaves
        } else {
            num_leaves.next_power_of_two()
        };

        let depth = pow2_leaves.trailing_zeros() as usize;
        let leaf_offset = level_offset(pow2_leaves, depth, arity);
        let num_nodes = leaf_offset + pow2_leaves;

        // SAFETY:
        // elements are `MaybeUninit` and
        // `build_layers` writes every slot
        // before any read.
        let mut nodes: Vec<MaybeUninit<H::Digest>> = Vec::with_capacity(num_nodes);
        unsafe {
            nodes.set_len(num_nodes);
        }

        (
            Self {
                nodes,
                num_leaves: pow2_leaves,
                arity,
                built: false,
                floor: 0,
                _marker: PhantomData,
            },
            leaf_offset,
        )
    }

    pub fn build_layers(&mut self, leaf_offset: usize) -> Result<()> {
        if self.floor > 0 {
            return Err(Error::Pruned { floor: self.floor });
        }

        self.hash_layers(leaf_offset);

        Ok(())
    }

    fn hash_layers(&mut self, leaf_offset: usize) {
        let depth = self.num_leaves.trailing_zeros() as usize;

        #[cfg(feature = "parallel")]
        let (mut width, mut offset) = self.build_subtrees(leaf_offset);

        #[cfg(not(feature = "parallel"))]
        let (mut width, mut offset) = (self.num_leaves, leaf_offset);

        while width > 1 {
            let step = step(depth - width.trailing_zeros() as usize, depth, self.arity);
            let parent_width = width >> step.log();
            let parent_offset = self.offset(parent_width);

            let (upper, lower) = self.nodes.split_at_mut(offset);
            let parents = &mut upper[parent_offset..parent_offset + parent_width];
            let children = &lower[..width];

            hash_layer::<H>(children, parents, step);

            width = parent_width;
            offset = parent_offset;
        }

        self.built = true;
    }

    /// Hashes the bottom layers by whole subtrees on the pool
    /// and returns the subtree roots' layer `(size, offset)`.
    #[cfg(feature = "parallel")]
    fn build_subtrees(&mut self, leaf_offset: usize) -> (usize, usize) {
        let num_leaves = self.num_leaves;
        let arity = self.arity;

        let levels = SUBTREE_LEAVES.min(num_leaves).trailing_zeros() as usize;
        let levels = levels - levels % arity.log();

        let count = num_leaves >> levels;
        let top_offset = self.offset(count);

        let mut subtrees: Vec<Vec<&mut [MaybeUninit<H::Digest>]>> =
            (0..count).map(|_| Vec::with_capacity(levels + 1)).collect();

        let mut rest = &mut self.nodes[top_offset..leaf_offset + num_leaves];
        let mut layers = Vec::with_capacity(levels + 1);

        for t in (0..=levels).rev().step_by(arity.log()) {
            let (layer, tail) = rest.split_at_mut(num_leaves >> t);
            layers.push(layer);

            rest = tail;
        }

        for layer in layers.into_iter().rev() {
            let chunk = layer.len() / count;
            for (subtree, part) in subtrees.iter_mut().zip(layer.chunks_mut(chunk)) {
                subtree.push(part);
            }
        }

        subtrees.par_iter_mut().for_each(|layers| {
            for t in 1..layers.len() {
                let (lower, upper) = layers.split_at_mut(t);
                hash_layer::<H>(&lower[t - 1][..], &mut upper[0][..], arity);
            }
        });

        (count, top_offset)
    }

    fn empty(arity: MerkleArity) -> Self {
        Self {
            nodes: vec![],
            num_leaves: 0,
            arity,
            built: true,
            floor: 0,
            _marker: PhantomData,
        }
    }

    fn offset(&self, width: usize) -> usize {
        level_offset(width, self.num_leaves.trailing_zeros() as usize, self.arity)
    }

    // =================================
    // Batch (octopus) proofs
    // =================================

    /// Multiproof opening every `leaf_indices` entry against
    /// the root for `queries` draws, each shared sibling sent
    /// once; `verify_batch` consumes it in the same order.
    pub fn prove_batch(&self, leaf_indices: &[usize], queries: usize) -> Result<Multiproof> {
        // SAFETY:
        // see `root`, requires `built`.
        assert!(
            self.nodes.is_empty() || self.built,
            "MerkleTree::prove_batch called before build_layers"
        );

        if self.floor > 0 {
            return Err(Error::Pruned { floor: self.floor });
        }

        self.multiproof(leaf_indices, queries, |layer_width, position| {
            // SAFETY:
            // `built` guarantees every node is initialized;
            // `position < layer_width` keeps the index inside the layer.
            Ok(unsafe { self.nodes[self.offset(layer_width) + position].assume_init() })
        })
    }

    /// Opens `leaf_indices` as `prove_batch` does, rebuilding each
    /// pruned subtree `s` it reads from the hashes `subtree(s, ..)`
    /// writes; errs when a rebuilt root differs from the stored one.
    pub fn prove_batch_with(
        &self,
        leaf_indices: &[usize],
        queries: usize,
        subtree: impl Fn(usize, &mut [H::Digest]) + Sync,
    ) -> Result<Multiproof> {
        if self.floor == 0 {
            return self.prove_batch(leaf_indices, queries);
        }

        let depth = self.num_leaves.trailing_zeros() as usize;
        let width = self.num_leaves >> self.floor;
        let span = 1usize << self.floor;

        let frontier = self.frontier(leaf_indices)?;

        let needed: Vec<usize> = match 1usize << layer_log(queries, depth, self.arity) > width {
            true => (0..width).collect(),
            false => {
                let mut subtrees: Vec<usize> =
                    frontier.iter().map(|&idx| idx >> self.floor).collect();

                subtrees.dedup();

                subtrees
            }
        };

        let rebuild =
            |&s: &usize| subtree_nodes::<H>(span, self.arity, |hashes| subtree(s, hashes));

        #[cfg(feature = "parallel")]
        let rebuilt: Vec<Vec<H::Digest>> = needed.par_iter().map(rebuild).collect();

        #[cfg(not(feature = "parallel"))]
        let rebuilt: Vec<Vec<H::Digest>> = needed.iter().map(rebuild).collect();

        for (&s, nodes) in needed.iter().zip(&rebuilt) {
            // SAFETY:
            // a pruned tree is built when constructed; `s < width`
            // keeps the index inside its lowest stored layer.
            if nodes[0] != unsafe { self.nodes[self.offset(width) + s].assume_init() } {
                return Err(Error::SubtreeMismatch { subtree: s });
            }
        }

        self.multiproof(leaf_indices, queries, |layer_width, position| {
            if layer_width <= width {
                // SAFETY:
                // a pruned tree is built when constructed;
                // `position < layer_width` keeps the index inside the layer.
                return Ok(unsafe {
                    self.nodes[self.offset(layer_width) + position].assume_init()
                });
            }

            let per = layer_width / width;
            let s = position / per;
            let slot = needed
                .binary_search(&s)
                .map_err(|_| Error::SubtreeMismatch { subtree: s })?;

            Ok(rebuilt[slot][level_offset(per, self.floor, self.arity) + position % per])
        })
    }

    /// Verifies a `prove_batch` multiproof for `queries` draws against `root`.
    /// `num_leaves` is the padded power-of-two leaf count;
    /// `leaves` must be sorted strictly ascending by index.
    pub fn verify_batch(
        root: &H::Digest,
        num_leaves: usize,
        queries: usize,
        leaves: &[(usize, H::Digest)],
        proof: &Multiproof,
        arity: MerkleArity,
    ) -> bool {
        walk::<H>(
            root,
            num_leaves,
            queries,
            leaves,
            proof,
            arity,
            |_, _, _| {},
        )
    }

    /// Returns each opened leaf's full path and the multiproof
    /// layer when [`Self::verify_batch`] accepts the same arguments.
    pub fn expand_batch(
        root: &H::Digest,
        num_leaves: usize,
        queries: usize,
        leaves: &[(usize, H::Digest)],
        proof: &Multiproof,
        arity: MerkleArity,
    ) -> Option<Expansion<H::Digest>> {
        let mut groups: Vec<(usize, usize, usize)> = Vec::new();
        let mut children: Vec<H::Digest> = Vec::new();

        let record = |height: usize, parent: usize, group: &[H::Digest]| {
            groups.push((height, parent, children.len()));
            children.extend_from_slice(group);
        };

        if !walk::<H>(root, num_leaves, queries, leaves, proof, arity, record) {
            return None;
        }

        let depth = num_leaves.trailing_zeros() as usize;
        let layer_height = depth - layer_log(queries, depth, arity);
        let layer_step = step(layer_height, depth, arity);

        let layer = match layer_height == depth {
            true => vec![*root],
            false => groups
                .iter()
                .filter(|&&(height, _, _)| height == layer_height)
                .flat_map(|&(_, _, start)| &children[start..start + layer_step.children()])
                .copied()
                .collect(),
        };

        let path_len = path_digests(depth, 0, arity);

        let mut paths = Vec::with_capacity(leaves.len() * path_len);
        for &(index, _) in leaves {
            let mut position = index;
            let mut height = 0;

            while height < depth {
                let step = step(height, depth, arity);
                let parent = position >> step.log();
                let slot = position & (step.children() - 1);

                let found = groups
                    .binary_search_by_key(&(height, parent), |&(h, p, _)| (h, p))
                    .ok()?;

                let start = groups[found].2;
                let group = &children[start..start + step.children()];

                paths.extend(
                    group
                        .iter()
                        .enumerate()
                        .filter(|&(child, _)| child != slot)
                        .map(|(_, &digest)| digest),
                );

                position = parent;
                height += step.log();
            }
        }

        Some(Expansion {
            layer,
            indices: leaves.iter().map(|&(index, _)| index).collect(),
            paths,
            path_len,
        })
    }

    fn multiproof(
        &self,
        leaf_indices: &[usize],
        queries: usize,
        node: impl Fn(usize, usize) -> Result<H::Digest>,
    ) -> Result<Multiproof> {
        let mut frontier = self.frontier(leaf_indices)?;

        let Some(depth) = self.num_leaves.checked_ilog2() else {
            return Ok(Multiproof::default());
        };

        let depth = depth as usize;
        let top_width = 1 << layer_log(queries, depth, self.arity);

        let mut siblings = Vec::new();
        let mut next: Vec<usize> = Vec::with_capacity(frontier.len());
        let mut layer_width = self.num_leaves;

        while layer_width > top_width {
            let step = step(
                depth - layer_width.trailing_zeros() as usize,
                depth,
                self.arity,
            );

            next.clear();

            let mut i = 0;
            while i < frontier.len() {
                let parent = frontier[i] >> step.log();
                let first = parent << step.log();

                for child in first..first + step.children() {
                    match frontier.get(i) == Some(&child) {
                        true => i += 1,
                        false => siblings.extend_from_slice(node(layer_width, child)?.as_ref()),
                    }
                }

                next.push(parent);
            }

            core::mem::swap(&mut frontier, &mut next);

            layer_width >>= step.log();
        }

        let mut reached = frontier.iter().copied().peekable();
        let mut unreached = Vec::with_capacity((top_width - frontier.len()) * H::Digest::BYTES);

        for position in 0..top_width {
            if reached.next_if_eq(&position).is_none() {
                unreached.extend_from_slice(node(top_width, position)?.as_ref());
            }
        }

        Ok(Multiproof {
            siblings,
            unreached,
        })
    }

    fn frontier(&self, leaf_indices: &[usize]) -> Result<Vec<usize>> {
        let mut frontier: Vec<usize> = Vec::with_capacity(leaf_indices.len());
        for &idx in leaf_indices {
            if idx >= self.num_leaves {
                return Err(Error::LeafIndexOutOfBounds {
                    leaf_index: idx,
                    num_leaves: self.num_leaves,
                });
            }

            frontier.push(idx);
        }

        frontier.sort_unstable();
        frontier.dedup();

        Ok(frontier)
    }
}

/// Level of the [`Multiproof`] layer: `⌈log2 queries⌉`, capped at `depth`;
/// four-ary, any layer below the root moves down to the next even height.
pub fn layer_log(queries: usize, depth: usize, arity: MerkleArity) -> usize {
    let ceil_log2 = match queries {
        0 | 1 => 0,
        q => (usize::BITS - (q - 1).leading_zeros()) as usize,
    };

    let layer = ceil_log2.min(depth);
    match (arity, layer) {
        (MerkleArity::Two, _) | (MerkleArity::Four, 0) => layer,
        (MerkleArity::Four, _) => layer + (depth - layer) % 2,
    }
}

/// Returns the sibling digests one path carries from its
/// leaf up to the layer `layer_log` levels below the root.
pub fn path_digests(depth: usize, layer_log: usize, arity: MerkleArity) -> usize {
    let Some(top) = depth.checked_sub(layer_log) else {
        return 0;
    };

    let mut digests = 0;
    let mut height = 0;

    while height < top {
        let step = step(height, depth, arity);

        digests += step.children() - 1;
        height += step.log();
    }

    digests
}

/// Writes leaf `j` as [`hash_symbol_leaf`] over `bytes[j·run..(j+1)·run]`
/// of every `(bytes, run)` member, in member order.
///
/// # Panics
/// If a member holds fewer than `leaves.len()` runs.
pub fn hash_symbol_leaves<H: Hasher>(
    members: &[(&[u8], usize)],
    tag: Tag,
    leaves: &mut [H::Digest],
    preimages: &mut Vec<u8>,
) {
    let len = members.iter().map(|&(_, run)| run).sum::<usize>() + 1;

    for (b, slots) in leaves.chunks_mut(BATCH).enumerate() {
        preimages.clear();
        preimages.reserve_exact(slots.len() * len);

        for j in b * BATCH..b * BATCH + slots.len() {
            for &(bytes, run) in members {
                preimages.extend_from_slice(&bytes[j * run..(j + 1) * run]);
            }

            preimages.push(tag as u8);
        }

        H::digest_many(preimages, len, slots);
    }
}

/// `H(parts ‖ tag)`: one leaf of a tree over codeword symbols.
pub fn hash_symbol_leaf<'a, H: Hasher>(
    parts: impl IntoIterator<Item = &'a [u8]>,
    tag: Tag,
) -> H::Digest {
    let mut hasher = H::new();

    for part in parts {
        hasher.update(part);
    }

    hasher.update(&[tag as u8]);

    hasher.finalize()
}

/// Reduces adjacent subtrees of `span` leaf hashes each to their
/// roots, in place: root `k` ends in `leaves[k]`. Returns subtree
/// count; errors when `span` is no power of two dividing leaf count.
pub fn reduce_subtrees<H: Hasher>(
    leaves: &mut [H::Digest],
    span: usize,
    arity: MerkleArity,
) -> Result<usize> {
    if !span.is_power_of_two() || !leaves.len().is_multiple_of(span) {
        return Err(Error::SubtreeWidth {
            leaves: leaves.len(),
            span,
        });
    }

    let depth = span.trailing_zeros() as usize;

    let mut preimages = [0u8; BATCH * MAX_NODE_BYTES];
    let mut digests = [H::Digest::ZERO; BATCH];

    let mut live = leaves.len();
    let mut width = span;

    while width > 1 {
        let step = step(depth - width.trailing_zeros() as usize, depth, arity);
        let node = node_bytes::<H>(step);
        let parents = live >> step.log();

        for first in (0..parents).step_by(BATCH) {
            let count = BATCH.min(parents - first);
            for (k, preimage) in preimages.chunks_exact_mut(node).take(count).enumerate() {
                let group = (first + k) << step.log();
                write_node::<H>(preimage, &leaves[group..group + step.children()], step);
            }

            H::digest_many(&preimages[..count * node], node, &mut digests[..count]);

            leaves[first..first + count].copy_from_slice(&digests[..count]);
        }

        live = parents;
        width >>= step.log();
    }

    Ok(live)
}

/// One tree layer, each parent the node of its `step` children.
fn hash_layer<H: Hasher>(
    children: &[MaybeUninit<H::Digest>],
    parents: &mut [MaybeUninit<H::Digest>],
    step: MerkleArity,
) {
    let write = |k: usize, digest: H::Digest| {
        parents[k].write(digest);
    };

    // SAFETY: a layer is hashed only after the one below
    // it is written, the leaves by `build_layers`' caller.
    match step {
        MerkleArity::Two => {
            let groups = children.as_chunks::<2>().0.iter();
            let groups =
                groups.map(|group| group.each_ref().map(|c| unsafe { c.assume_init_ref() }));

            hash_groups::<H, 2>(groups, step, write);
        }
        MerkleArity::Four => {
            let groups = children.as_chunks::<4>().0.iter();
            let groups =
                groups.map(|group| group.each_ref().map(|c| unsafe { c.assume_init_ref() }));

            hash_groups::<H, 4>(groups, step, write);
        }
    }
}

fn subtree_nodes<H: Hasher>(
    span: usize,
    arity: MerkleArity,
    leaves: impl FnOnce(&mut [H::Digest]),
) -> Vec<H::Digest> {
    let depth = span.trailing_zeros() as usize;
    let leaf_offset = level_offset(span, depth, arity);

    let mut nodes = vec![H::Digest::ZERO; leaf_offset + span];
    leaves(&mut nodes[leaf_offset..]);

    let mut width = span;
    while width > 1 {
        let step = step(depth - width.trailing_zeros() as usize, depth, arity);
        let parent_width = width >> step.log();

        let (upper, lower) = nodes.split_at_mut(level_offset(width, depth, arity));
        let parents = &mut upper[level_offset(parent_width, depth, arity)..];

        let write = |k: usize, digest: H::Digest| parents[k] = digest;

        match step {
            MerkleArity::Two => {
                let groups = lower[..width].as_chunks::<2>().0.iter();
                hash_groups::<H, 2>(groups.map(<[H::Digest; 2]>::each_ref), step, write);
            }
            MerkleArity::Four => {
                let groups = lower[..width].as_chunks::<4>().0.iter();
                hash_groups::<H, 4>(groups.map(<[H::Digest; 4]>::each_ref), step, write);
            }
        }

        width = parent_width;
    }

    nodes
}

fn hash_groups<'a, H: Hasher, const N: usize>(
    groups: impl Iterator<Item = [&'a H::Digest; N]>,
    step: MerkleArity,
    mut write: impl FnMut(usize, H::Digest),
) {
    let node = node_bytes::<H>(step);

    let mut preimages = [0u8; BATCH * MAX_NODE_BYTES];
    let mut digests = [H::Digest::ZERO; BATCH];

    let mut filled = 0;
    let mut written = 0;

    let mut flush = |filled: usize, written: usize, preimages: &[u8], digests: &mut [H::Digest]| {
        H::digest_many(&preimages[..filled * node], node, &mut digests[..filled]);

        for (k, digest) in digests[..filled].iter().enumerate() {
            write(written + k, *digest);
        }
    };

    for children in groups {
        write_node::<H>(
            &mut preimages[filled * node..(filled + 1) * node],
            children,
            step,
        );

        filled += 1;

        if filled == BATCH {
            flush(filled, written, &preimages, &mut digests);

            written += filled;
            filled = 0;
        }
    }

    flush(filled, written, &preimages, &mut digests);
}

/// `H(children ‖ tag)`, one internal node of [`MerkleTree`].
fn hash_node<H: Hasher>(children: &[H::Digest], step: MerkleArity) -> H::Digest {
    let node = node_bytes::<H>(step);

    let mut preimage = [0u8; MAX_NODE_BYTES];
    write_node::<H>(&mut preimage[..node], children, step);

    H::digest(&preimage[..node])
}

fn node_bytes<H: Hasher>(step: MerkleArity) -> usize {
    step.children() * H::Digest::BYTES + 1
}

fn write_node<'a, H: Hasher>(
    preimage: &mut [u8],
    children: impl IntoIterator<Item = &'a H::Digest>,
    step: MerkleArity,
) {
    let bytes = H::Digest::BYTES;

    for (k, child) in children.into_iter().enumerate() {
        preimage[k * bytes..(k + 1) * bytes].copy_from_slice(child.as_ref());
    }

    preimage[step.children() * bytes] = step.tag() as u8;
}

fn step(height: usize, depth: usize, arity: MerkleArity) -> MerkleArity {
    match (arity, depth - height) {
        (MerkleArity::Four, 2..) => MerkleArity::Four,
        (MerkleArity::Four, _) | (MerkleArity::Two, _) => MerkleArity::Two,
    }
}

/// Returns the index of the first node of the level `width` wide;
/// levels sit root first, four-ary offsets by the parity of `depth`.
fn level_offset(width: usize, depth: usize, arity: MerkleArity) -> usize {
    match (arity, depth % 2, width) {
        (MerkleArity::Two, _, _) => width - 1,
        (MerkleArity::Four, 0, _) => (width - 1) / 3,
        (MerkleArity::Four, _, 1) => 0,
        (MerkleArity::Four, _, _) => 1 + (width - 2) / 3,
    }
}

fn is_node_height(height: usize, depth: usize, arity: MerkleArity) -> bool {
    match arity {
        MerkleArity::Two => true,
        MerkleArity::Four => height.is_multiple_of(2) || height == depth,
    }
}

/// Replays `proof` from `leaves` up to `root`, handing every
/// hashed group to `sink` as `(height, parent, children)`.
fn walk<H: Hasher>(
    root: &H::Digest,
    num_leaves: usize,
    queries: usize,
    leaves: &[(usize, H::Digest)],
    proof: &Multiproof,
    arity: MerkleArity,
    mut sink: impl FnMut(usize, usize, &[H::Digest]),
) -> bool {
    let bytes = H::Digest::BYTES;

    if !num_leaves.is_power_of_two()
        || leaves.is_empty()
        || !proof.siblings.len().is_multiple_of(bytes)
        || !proof.unreached.len().is_multiple_of(bytes)
    {
        return false;
    }

    let mut frontier: Vec<(usize, H::Digest)> = Vec::with_capacity(leaves.len());
    let mut prev: Option<usize> = None;

    for &(idx, hash) in leaves {
        if idx >= num_leaves {
            return false;
        }

        if let Some(p) = prev
            && idx <= p
        {
            return false;
        }

        prev = Some(idx);

        frontier.push((idx, hash));
    }

    let depth = num_leaves.trailing_zeros() as usize;
    let top_width = 1 << layer_log(queries, depth, arity);

    let mut siblings = proof.siblings.chunks_exact(bytes);
    let mut next: Vec<(usize, H::Digest)> = Vec::with_capacity(leaves.len());
    let mut children = [H::Digest::ZERO; 4];
    let mut layer_width = num_leaves;

    while layer_width > top_width {
        let height = depth - layer_width.trailing_zeros() as usize;
        let step = step(height, depth, arity);

        next.clear();

        let mut i = 0;
        while i < frontier.len() {
            let parent = frontier[i].0 >> step.log();
            for (c, child) in children[..step.children()].iter_mut().enumerate() {
                *child = match frontier.get(i) {
                    Some(&(idx, hash)) if idx == (parent << step.log()) + c => {
                        i += 1;

                        hash
                    }
                    _ => match siblings.next().and_then(H::Digest::from_slice) {
                        Some(hash) => hash,
                        None => return false,
                    },
                };
            }

            let group = &children[..step.children()];

            sink(height, parent, group);
            next.push((parent, hash_node::<H>(group, step)));
        }

        core::mem::swap(&mut frontier, &mut next);

        layer_width >>= step.log();
    }

    if siblings.next().is_some() {
        return false;
    }

    let mut reached = frontier.iter().peekable();
    let mut unreached = proof.unreached.chunks_exact(bytes);
    let mut layer = Vec::with_capacity(top_width);

    for position in 0..top_width {
        let node = match reached.next_if(|&&(idx, _)| idx == position) {
            Some(&(_, hash)) => Some(hash),
            None => unreached.next().and_then(H::Digest::from_slice),
        };

        match node {
            Some(hash) => layer.push(hash),
            None => return false,
        }
    }

    if unreached.next().is_some() {
        return false;
    }

    while layer.len() > 1 {
        let height = depth - layer.len().trailing_zeros() as usize;
        let step = step(height, depth, arity);
        let parents = layer.len() >> step.log();

        for parent in 0..parents {
            let group = &layer[parent << step.log()..(parent + 1) << step.log()];
            sink(height, parent, group);

            layer[parent] = hash_node::<H>(group, step);
        }

        layer.truncate(parents);
    }

    layer.first() == Some(root)
}

#[cfg(test)]
mod tests {
    use super::*;
    use hekate_math::Block128;

    /// FNV-1a 64's offset basis, the state `Toy` starts from.
    const TOY_SEED: u64 = 0xcbf2_9ce4_8422_2325;

    /// FNV-1a 64's prime, the multiplier of every `Toy` step.
    const TOY_PRIME: u64 = 0x0100_0000_01b3;

    /// Golden-ratio increment `Toy` stretches its state with.
    const TOY_STEP: u64 = 0x9e37_79b9_7f4a_7c15;

    /// Two-ary tree of 16 leaves opening 1, 6 and 11 for
    /// three draws, one of its four layer nodes unreached.
    const BINARY16: KnownWalk = KnownWalk {
        num_leaves: 16,
        arity: MerkleArity::Two,
        indices: &[1, 6, 11],
        queries: 3,
        root: [
            0x8a, 0x7b, 0x05, 0x4c, 0xdc, 0x51, 0xc8, 0x5b, 0x93, 0x67, 0x9b, 0xac, 0x0e, 0x1d,
            0x16, 0x99, 0xde, 0x7a, 0x5b, 0xcb, 0xa8, 0x6c, 0x32, 0x5a, 0x4f, 0x43, 0xbc, 0x0b,
            0x8b, 0xfa, 0x60, 0x3d,
        ],
        siblings: &[
            0xb5, 0xed, 0x35, 0x34, 0xc1, 0x02, 0x6a, 0xa6, 0xa4, 0x66, 0xed, 0x36, 0x05, 0xdd,
            0x47, 0x9a, 0xc1, 0xe4, 0xaf, 0xd4, 0x95, 0xad, 0xba, 0xb3, 0x08, 0x30, 0x2c, 0xe6,
            0x51, 0x30, 0x51, 0xb4, 0x9a, 0xf9, 0x35, 0x34, 0xc1, 0x09, 0x6a, 0xa6, 0xc3, 0x9c,
            0x01, 0x37, 0x05, 0xa7, 0x5f, 0x9a, 0x6e, 0xdb, 0x07, 0xf7, 0x95, 0x0a, 0x5d, 0xf0,
            0xff, 0x57, 0xa4, 0x41, 0x8c, 0xe4, 0x2b, 0x14, 0xb3, 0xfe, 0x35, 0x34, 0xc1, 0x0c,
            0x6a, 0xa6, 0x3e, 0x46, 0x0a, 0x37, 0x05, 0xd9, 0x69, 0x9a, 0x6f, 0xd7, 0xbf, 0x05,
            0x96, 0x7b, 0x59, 0x0a, 0xb2, 0x8d, 0x45, 0x44, 0xa5, 0xe8, 0x1b, 0xf4, 0x34, 0xf7,
            0xf1, 0xf4, 0xa2, 0xbb, 0xe9, 0x85, 0x71, 0x89, 0x71, 0xb6, 0x9f, 0x83, 0x58, 0x1c,
            0x18, 0x07, 0x37, 0x82, 0x1c, 0x93, 0x28, 0x3a, 0xdd, 0x89, 0xcb, 0xc2, 0x2a, 0x8b,
            0x30, 0xa8, 0xc6, 0x9a, 0x2e, 0x2e, 0x0c, 0x1d, 0x55, 0x58, 0x87, 0x7a, 0x7b, 0xf8,
            0x6b, 0x9b, 0x72, 0xe5, 0x7a, 0xaf, 0x1b, 0xb9, 0x30, 0x19, 0x70, 0xfb, 0x63, 0xa8,
            0x55, 0x09, 0x84, 0xc1, 0x61, 0xf9, 0x4a, 0x32, 0x76, 0xd6, 0xf6, 0x09, 0x5f, 0x73,
            0xd3, 0xef, 0x21, 0xea, 0x27, 0xb2, 0xe7, 0x1e, 0x9e, 0xff, 0xf4, 0x56, 0x8c, 0x06,
            0xdb, 0x43, 0x8f, 0xd5, 0x98, 0x41, 0x31, 0x38, 0x63, 0xe0,
        ],
        unreached: &[
            0xa2, 0x50, 0xb2, 0x24, 0x9a, 0xf8, 0x2c, 0x7c, 0x5b, 0x7f, 0x49, 0xda, 0xa5, 0x89,
            0xf2, 0x50, 0xb6, 0xe3, 0x2d, 0x6a, 0x8b, 0xb9, 0xd6, 0x73, 0x57, 0x6a, 0x44, 0xeb,
            0x9e, 0x77, 0xf8, 0xa1,
        ],
    };

    /// Four-ary tree of 32 leaves, closed by one binary node, opening
    /// 5 and 20 for three draws, six of its eight layer nodes unreached.
    const QUAD32: KnownWalk = KnownWalk {
        num_leaves: 32,
        arity: MerkleArity::Four,
        indices: &[5, 20],
        queries: 3,
        root: [
            0xa8, 0x55, 0x0c, 0x34, 0xf9, 0xc9, 0x51, 0x0d, 0x8d, 0x08, 0x40, 0xf0, 0x2c, 0x54,
            0x87, 0x4c, 0xac, 0x03, 0x19, 0xbc, 0x15, 0x0f, 0x34, 0xe8, 0x59, 0xb9, 0xcb, 0x1d,
            0xa8, 0xc7, 0xb0, 0x47,
        ],
        siblings: &[
            0x81, 0xf4, 0x35, 0x34, 0xc1, 0x06, 0x6a, 0xa6, 0x48, 0xf3, 0xf8, 0x36, 0x05, 0x75,
            0x55, 0x9a, 0x6d, 0xdf, 0x4f, 0xe8, 0x95, 0x99, 0x60, 0xd6, 0x4c, 0x22, 0x03, 0x3f,
            0x73, 0xe0, 0x3b, 0x34, 0xe7, 0xf7, 0x35, 0x34, 0xc1, 0x08, 0x6a, 0xa6, 0x9a, 0xb9,
            0xfe, 0x36, 0x05, 0x41, 0x5c, 0x9a, 0xc3, 0xdc, 0x1f, 0xf2, 0x95, 0x8f, 0xb3, 0xe7,
            0x6e, 0x9b, 0x6e, 0xeb, 0x83, 0x38, 0x31, 0x74, 0x9a, 0xf9, 0x35, 0x34, 0xc1, 0x09,
            0x6a, 0xa6, 0xc3, 0x9c, 0x01, 0x37, 0x05, 0xa7, 0x5f, 0x9a, 0x6e, 0xdb, 0x07, 0xf7,
            0x95, 0x0a, 0x5d, 0xf0, 0xff, 0x57, 0xa4, 0x41, 0x8c, 0xe4, 0x2b, 0x14, 0x64, 0x11,
            0x36, 0x34, 0xc1, 0x17, 0x6a, 0xa6, 0x01, 0x09, 0x2a, 0x37, 0x05, 0x3b, 0x8f, 0x9a,
            0xc8, 0xc8, 0xb7, 0x3b, 0x96, 0xc4, 0xa1, 0x69, 0xed, 0xa7, 0x94, 0xf8, 0x00, 0x4d,
            0xe1, 0xd3, 0x17, 0x13, 0x36, 0x34, 0xc1, 0x18, 0x6a, 0xa6, 0x2a, 0xec, 0x2c, 0x37,
            0x05, 0xa1, 0x92, 0x9a, 0x73, 0xc7, 0x9f, 0x40, 0x96, 0x3f, 0x4b, 0x72, 0x7e, 0x64,
            0xca, 0x4e, 0x09, 0xf9, 0xdb, 0x73, 0xca, 0x14, 0x36, 0x34, 0xc1, 0x19, 0x6a, 0xa6,
            0x53, 0xcf, 0x2f, 0x37, 0x05, 0x07, 0x96, 0x9a, 0x1e, 0xc6, 0x87, 0x45, 0x96, 0xba,
            0xf4, 0x7a, 0x0f, 0x21, 0x00, 0xa5, 0x11, 0xa5, 0xd6, 0x13,
        ],
        unreached: &[
            0x2a, 0x37, 0xf8, 0xe5, 0xae, 0x89, 0x40, 0xb4, 0x73, 0x38, 0x10, 0x44, 0xea, 0x97,
            0x18, 0xe0, 0x7e, 0x67, 0xda, 0x26, 0xcb, 0x0f, 0x3a, 0x78, 0x2f, 0x57, 0x68, 0x84,
            0xec, 0xcd, 0x47, 0xc3, 0xa0, 0xcd, 0x47, 0xbc, 0xe2, 0x25, 0x24, 0x25, 0xf5, 0xe2,
            0x4c, 0x6d, 0xff, 0x79, 0x71, 0x02, 0x64, 0x22, 0xf0, 0x38, 0xc0, 0xbb, 0xec, 0x11,
            0x01, 0xec, 0x54, 0x3f, 0x5a, 0xe5, 0x9c, 0x03, 0x09, 0xf3, 0xc8, 0x92, 0x22, 0x75,
            0x01, 0x15, 0x60, 0x74, 0xbf, 0xea, 0x78, 0x8c, 0xa4, 0x18, 0x35, 0x3b, 0x9d, 0x62,
            0x30, 0x8b, 0x46, 0x3d, 0x24, 0x17, 0x76, 0x10, 0xf1, 0x31, 0x51, 0x5a, 0x66, 0x89,
            0x7a, 0x4c, 0x18, 0x0e, 0x7c, 0x67, 0x67, 0xf4, 0x81, 0x73, 0x03, 0xd3, 0x8c, 0xf0,
            0x1a, 0xc7, 0x1c, 0xc5, 0x96, 0x6f, 0x76, 0xdf, 0x43, 0xcd, 0x30, 0x6f, 0xea, 0x30,
            0x3e, 0x71, 0x46, 0x22, 0x30, 0x5e, 0xda, 0x87, 0x03, 0xee, 0x07, 0xb9, 0x14, 0x8b,
            0xc7, 0x97, 0x59, 0x3e, 0xfa, 0xe2, 0x80, 0xd3, 0xca, 0x68, 0x2d, 0xa5, 0xe3, 0x2a,
            0x4c, 0xe3, 0x5e, 0x84, 0x43, 0xcb, 0x7c, 0xf8, 0x12, 0x75, 0xdc, 0xc9, 0xda, 0x8d,
            0xc9, 0xb6, 0x86, 0x6e, 0x54, 0xf7, 0xf4, 0xbb, 0xa0, 0x13, 0x33, 0x4e, 0x31, 0x87,
            0x2e, 0x86, 0xf5, 0xd4, 0x14, 0x60, 0x81, 0xd2, 0x5a, 0xd2,
        ],
    };

    /// Four-ary tree of 16 leaves opening 6 for one draw, layer at root.
    const QUAD16: KnownWalk = KnownWalk {
        num_leaves: 16,
        arity: MerkleArity::Four,
        indices: &[6],
        queries: 1,
        root: [
            0x98, 0xb0, 0xd5, 0xd2, 0xc3, 0x45, 0x7a, 0x29, 0x5d, 0x8e, 0x65, 0xc0, 0x78, 0x9d,
            0xac, 0xee, 0x1c, 0x64, 0xdb, 0x6b, 0xe8, 0x6a, 0x15, 0x93, 0xa9, 0x97, 0x15, 0xc5,
            0xa8, 0x3e, 0x00, 0x67,
        ],
        siblings: &[
            0x81, 0xf4, 0x35, 0x34, 0xc1, 0x06, 0x6a, 0xa6, 0x48, 0xf3, 0xf8, 0x36, 0x05, 0x75,
            0x55, 0x9a, 0x6d, 0xdf, 0x4f, 0xe8, 0x95, 0x99, 0x60, 0xd6, 0x4c, 0x22, 0x03, 0x3f,
            0x73, 0xe0, 0x3b, 0x34, 0x34, 0xf6, 0x35, 0x34, 0xc1, 0x07, 0x6a, 0xa6, 0x71, 0xd6,
            0xfb, 0x36, 0x05, 0xdb, 0x58, 0x9a, 0x18, 0xde, 0x37, 0xed, 0x95, 0x14, 0x0a, 0xdf,
            0xdd, 0xde, 0x38, 0x95, 0x7b, 0x8c, 0x36, 0xd4, 0x9a, 0xf9, 0x35, 0x34, 0xc1, 0x09,
            0x6a, 0xa6, 0xc3, 0x9c, 0x01, 0x37, 0x05, 0xa7, 0x5f, 0x9a, 0x6e, 0xdb, 0x07, 0xf7,
            0x95, 0x0a, 0x5d, 0xf0, 0xff, 0x57, 0xa4, 0x41, 0x8c, 0xe4, 0x2b, 0x14, 0x2a, 0x37,
            0xf8, 0xe5, 0xae, 0x89, 0x40, 0xb4, 0x73, 0x38, 0x10, 0x44, 0xea, 0x97, 0x18, 0xe0,
            0x7e, 0x67, 0xda, 0x26, 0xcb, 0x0f, 0x3a, 0x78, 0x2f, 0x57, 0x68, 0x84, 0xec, 0xcd,
            0x47, 0xc3, 0xa0, 0xcd, 0x47, 0xbc, 0xe2, 0x25, 0x24, 0x25, 0xf5, 0xe2, 0x4c, 0x6d,
            0xff, 0x79, 0x71, 0x02, 0x64, 0x22, 0xf0, 0x38, 0xc0, 0xbb, 0xec, 0x11, 0x01, 0xec,
            0x54, 0x3f, 0x5a, 0xe5, 0x9c, 0x03, 0x09, 0xf3, 0xc8, 0x92, 0x22, 0x75, 0x01, 0x15,
            0x60, 0x74, 0xbf, 0xea, 0x78, 0x8c, 0xa4, 0x18, 0x35, 0x3b, 0x9d, 0x62, 0x30, 0x8b,
            0x46, 0x3d, 0x24, 0x17, 0x76, 0x10, 0xf1, 0x31, 0x51, 0x5a,
        ],
        unreached: &[],
    };

    /// Four-ary tree of 32 leaves opening 27 for one draw, whose climb
    /// reaches the root through the binary node closing its odd depth.
    const QUAD32_CLIMB: KnownWalk = KnownWalk {
        num_leaves: 32,
        arity: MerkleArity::Four,
        indices: &[27],
        queries: 1,
        root: [
            0xa8, 0x55, 0x0c, 0x34, 0xf9, 0xc9, 0x51, 0x0d, 0x8d, 0x08, 0x40, 0xf0, 0x2c, 0x54,
            0x87, 0x4c, 0xac, 0x03, 0x19, 0xbc, 0x15, 0x0f, 0x34, 0xe8, 0x59, 0xb9, 0xcb, 0x1d,
            0xa8, 0xc7, 0xb0, 0x47,
        ],
        siblings: &[
            0x7d, 0x16, 0x36, 0x34, 0xc1, 0x1a, 0x6a, 0xa6, 0x7c, 0xb2, 0x32, 0x37, 0x05, 0x6d,
            0x99, 0x9a, 0xc9, 0xc4, 0x6f, 0x4a, 0x96, 0x35, 0x9e, 0x83, 0xa0, 0xdd, 0x35, 0xfb,
            0x19, 0x51, 0xd1, 0xb3, 0x30, 0x18, 0x36, 0x34, 0xc1, 0x1b, 0x6a, 0xa6, 0xa5, 0x95,
            0x35, 0x37, 0x05, 0xd3, 0x9c, 0x9a, 0x74, 0xc3, 0x57, 0x4f, 0x96, 0xb0, 0x47, 0x8c,
            0x31, 0x9a, 0x6b, 0x51, 0x22, 0xfd, 0xcb, 0x53, 0xe3, 0x19, 0x36, 0x34, 0xc1, 0x1c,
            0x6a, 0xa6, 0xce, 0x78, 0x38, 0x37, 0x05, 0x39, 0xa0, 0x9a, 0x1f, 0xc2, 0x3f, 0x54,
            0x96, 0x2b, 0xf1, 0x94, 0xc2, 0x56, 0xa1, 0xa7, 0x2a, 0xa9, 0xc6, 0xf3, 0x66, 0x89,
            0x7a, 0x4c, 0x18, 0x0e, 0x7c, 0x67, 0x67, 0xf4, 0x81, 0x73, 0x03, 0xd3, 0x8c, 0xf0,
            0x1a, 0xc7, 0x1c, 0xc5, 0x96, 0x6f, 0x76, 0xdf, 0x43, 0xcd, 0x30, 0x6f, 0xea, 0x30,
            0x3e, 0x71, 0x88, 0x78, 0xe3, 0x39, 0x37, 0x46, 0xf6, 0x38, 0x2d, 0x4b, 0xd0, 0xdc,
            0x90, 0x51, 0x29, 0x4c, 0x8c, 0x39, 0x3a, 0xb5, 0xe0, 0x3f, 0xb8, 0xd8, 0xf9, 0x44,
            0x3a, 0x71, 0x8d, 0x90, 0x85, 0x19, 0x7c, 0xf8, 0x12, 0x75, 0xdc, 0xc9, 0xda, 0x8d,
            0xc9, 0xb6, 0x86, 0x6e, 0x54, 0xf7, 0xf4, 0xbb, 0xa0, 0x13, 0x33, 0x4e, 0x31, 0x87,
            0x2e, 0x86, 0xf5, 0xd4, 0x14, 0x60, 0x81, 0xd2, 0x5a, 0xd2, 0x98, 0xb0, 0xd5, 0xd2,
            0xc3, 0x45, 0x7a, 0x29, 0x5d, 0x8e, 0x65, 0xc0, 0x78, 0x9d, 0xac, 0xee, 0x1c, 0x64,
            0xdb, 0x6b, 0xe8, 0x6a, 0x15, 0x93, 0xa9, 0x97, 0x15, 0xc5, 0xa8, 0x3e, 0x00, 0x67,
        ],
        unreached: &[],
    };

    type H = DefaultHasher;
    type D = <H as Hasher>::Digest;

    /// Multiproof `prove_batch` writes under `Toy` for one tree, which
    /// `formal/HekateTests/Merkle.lean` replays through its walk.
    struct KnownWalk {
        num_leaves: usize,
        arity: MerkleArity,
        indices: &'static [usize],
        queries: usize,
        root: [u8; 32],
        siblings: &'static [u8],
        unreached: &'static [u8],
    }

    /// Polynomial hash modulo 2^64 stretched to 32 bytes, which
    /// `formal/HekateTests/Merkle.lean` computes as `knownHash`.
    #[derive(Clone, Debug)]
    struct Toy(u64);

    impl Hasher for Toy {
        type Digest = [u8; 32];

        fn new() -> Self {
            Self(TOY_SEED)
        }

        fn update(&mut self, data: &[u8]) {
            for &byte in data {
                self.0 = self
                    .0
                    .wrapping_mul(TOY_PRIME)
                    .wrapping_add(u64::from(byte) + 1);
            }
        }

        fn finalize(self) -> [u8; 32] {
            let mut state = self.0;
            let mut out = [0u8; 32];

            for chunk in out.as_chunks_mut::<8>().0 {
                state = state.wrapping_mul(TOY_PRIME).wrapping_add(TOY_STEP);
                *chunk = state.to_le_bytes();
            }

            out
        }

        fn finalize_reset(&mut self) -> [u8; 32] {
            let out = self.clone().finalize();
            self.0 = TOY_SEED;

            out
        }
    }

    fn hash_bytes(data: &[u8]) -> D {
        let mut hasher = H::new();
        hasher.update(&[0u8]);
        hasher.update(data);

        hasher.finalize()
    }

    fn batch_leaves(indices: &[usize], leaf_hashes: &[D]) -> Vec<(usize, D)> {
        let mut distinct = indices.to_vec();
        distinct.sort_unstable();
        distinct.dedup();

        distinct.into_iter().map(|i| (i, leaf_hashes[i])).collect()
    }

    fn filled<D: Digest>(fill: impl Fn(usize) -> u8) -> D {
        let mut digest = D::ZERO;
        for (i, byte) in digest.as_mut().iter_mut().enumerate() {
            *byte = fill(i);
        }

        digest
    }

    fn check_tags<H: Hasher>() {
        let right: H::Digest = filled(|i| 0x80 | i as u8);
        for first in [0x00, 0x02] {
            let mut left: H::Digest = filled(|i| i as u8);
            left.as_mut()[0] = first;

            let payload = [left.as_ref(), right.as_ref()].concat();

            let tagged = |tag: u8| H::digest(&[&payload[..], &[tag][..]].concat());

            // Tag bytes by value:
            // every Merkle root and pinned digest hangs on them.
            assert_eq!(
                hash_node::<H>(&[left, right], MerkleArity::Two),
                tagged(0x01)
            );

            for (tag, byte) in [
                (Tag::PoolLeaf, 0x03),
                (Tag::OuterLeaf, 0x04),
                (Tag::RoundLeaf, 0x05),
            ] {
                assert_eq!(
                    hash_symbol_leaf::<H>([left.as_ref(), right.as_ref()], tag),
                    tagged(byte)
                );
            }

            let quad = [left, right, right, left];
            let preimage = [&payload[..], right.as_ref(), left.as_ref(), &[0x02]].concat();

            assert_eq!(
                hash_node::<H>(&quad, MerkleArity::Four),
                H::digest(&preimage)
            );
        }
    }

    fn check_symbol_leaves<H: Hasher>() {
        let bytes: Vec<u8> = (0..1u32 << 18)
            .map(|i| (i.wrapping_mul(0x9E37_79B9) >> 11) as u8)
            .collect();

        for runs in [
            &[1usize][..],
            &[16, 4],
            &[134],
            &[135],
            &[8, 64, 16, 40],
            &[1023],
            &[1024],
        ] {
            for count in [1usize, 3, 64, 65, 202] {
                let members: Vec<(&[u8], usize)> = runs
                    .iter()
                    .enumerate()
                    .map(|(m, &run)| (&bytes[977 * m..977 * m + count * run], run))
                    .collect();

                let mut leaves = vec![H::Digest::ZERO; count];
                hash_symbol_leaves::<H>(&members, Tag::PoolLeaf, &mut leaves, &mut Vec::new());

                for (j, leaf) in leaves.iter().enumerate() {
                    let parts = members.iter().map(|&(b, run)| &b[j * run..(j + 1) * run]);

                    assert_eq!(
                        *leaf,
                        hash_symbol_leaf::<H>(parts, Tag::PoolLeaf),
                        "runs {runs:?}, {count} leaves, leaf {j}"
                    );
                }
            }
        }
    }

    fn check_layers<H: Hasher>() {
        for arity in [MerkleArity::Two, MerkleArity::Four] {
            for count in [1usize, 2, 3, 64, 65, 129, 1024, 1025, 4097] {
                let leaves: Vec<H::Digest> = (0..count as u32)
                    .map(|i| H::digest(&i.to_le_bytes()))
                    .collect();

                let mut padded = leaves.clone();
                padded.resize(count.next_power_of_two(), H::Digest::ZERO);

                let root = reference_layer::<H>(&padded, 0, arity)[0];
                let tree = MerkleTree::<Block128, H>::new(&leaves, arity);

                assert_eq!(tree.root(), root, "{arity:?}, {count} leaves");

                let span = padded.len();

                assert_eq!(reduce_subtrees::<H>(&mut padded, span, arity), Ok(1));
                assert_eq!(padded[0], root, "{arity:?}, {count} leaves");
            }
        }
    }

    fn check_batch<H: Hasher>() {
        let leaf_hashes: Vec<H::Digest> =
            (0..256u32).map(|i| H::digest(&i.to_le_bytes())).collect();

        for arity in [MerkleArity::Two, MerkleArity::Four] {
            let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, arity);
            let root = tree.root();

            let query = [3usize, 8, 8, 20, 55, 130, 131, 254];
            let proof = tree.prove_batch(&query, query.len()).unwrap();

            let mut distinct = query.to_vec();
            distinct.sort_unstable();
            distinct.dedup();

            let leaves: Vec<(usize, H::Digest)> =
                distinct.iter().map(|&i| (i, leaf_hashes[i])).collect();

            let verify = |proof: &Multiproof| {
                MerkleTree::<Block128, H>::verify_batch(
                    &root,
                    256,
                    query.len(),
                    &leaves,
                    proof,
                    arity,
                )
            };

            assert!(verify(&proof), "{arity:?}");

            let mut flipped = proof.clone();
            flipped.siblings[H::Digest::BYTES] ^= 1;

            assert!(!verify(&flipped), "{arity:?}");

            let mut short = proof.clone();
            short.siblings.pop();

            assert!(!verify(&short), "{arity:?}");
        }
    }

    fn reference_layer<H: Hasher>(
        leaves: &[H::Digest],
        level: usize,
        arity: MerkleArity,
    ) -> Vec<H::Digest> {
        let mut layer = leaves.to_vec();
        while layer.len() > 1 << level {
            layer = match (arity, layer.len()) {
                (MerkleArity::Two, _) | (MerkleArity::Four, 2) => {
                    let pairs = layer.as_chunks::<2>().0.iter();
                    pairs
                        .map(|pair| hash_node::<H>(pair, MerkleArity::Two))
                        .collect()
                }
                (MerkleArity::Four, _) => {
                    let quads = layer.as_chunks::<4>().0.iter();
                    quads
                        .map(|quad| hash_node::<H>(quad, MerkleArity::Four))
                        .collect()
                }
            };
        }

        layer
    }

    fn pruned(leaf_hashes: &[D], floor: usize, arity: MerkleArity) -> MerkleTree<Block128, H> {
        let mut roots = leaf_hashes.to_vec();
        let count = reduce_subtrees::<H>(&mut roots, 1 << floor, arity).unwrap();

        MerkleTree::from_subtree_roots(leaf_hashes.len(), floor, &roots[..count], arity).unwrap()
    }

    fn random_indices(state: &mut u64, count: usize, num_leaves: usize) -> Vec<usize> {
        (0..count)
            .map(|_| {
                *state ^= *state << 13;
                *state ^= *state >> 7;
                *state ^= *state << 17;

                *state as usize % num_leaves
            })
            .collect()
    }

    fn toy_leaves(num_leaves: usize) -> Vec<[u8; 32]> {
        (0..num_leaves).map(|j| Toy::digest(&[j as u8])).collect()
    }

    fn walk_verdict(case: &KnownWalk, siblings: &[u8], unreached: &[u8]) -> bool {
        let leaves = toy_leaves(case.num_leaves);
        let opened: Vec<(usize, [u8; 32])> = case.indices.iter().map(|&i| (i, leaves[i])).collect();

        let proof = Multiproof {
            siblings: siblings.to_vec(),
            unreached: unreached.to_vec(),
        };

        MerkleTree::<Block128, Toy>::verify_batch(
            &case.root,
            case.num_leaves,
            case.queries,
            &opened,
            &proof,
            case.arity,
        )
    }

    #[test]
    fn merkle_tree_basics() {
        let leaves: Vec<D> = (1..=4u8).map(|i| hash_bytes(&[i])).collect();

        let tree = MerkleTree::<Block128, H>::new(&leaves, MerkleArity::Two);
        let root = tree.root();

        assert_ne!(root, D::ZERO);

        let proof = tree.prove(2).unwrap();
        assert_eq!(proof.len(), 2, "Proof length should be log2(num_leaves)");

        let is_valid =
            MerkleTree::<Block128, H>::verify(&root, leaves[2], 2, &proof, MerkleArity::Two);
        assert!(is_valid, "Merkle Proof rejected a valid leaf");

        let is_invalid =
            MerkleTree::<Block128, H>::verify(&root, leaves[0], 2, &proof, MerkleArity::Two);
        assert!(!is_invalid, "Merkle Proof accepted a wrong leaf");

        let aliased = 2 + leaves.len();
        assert!(!MerkleTree::<Block128, H>::verify(
            &root,
            leaves[2],
            aliased,
            &proof,
            MerkleArity::Two
        ));
    }

    #[test]
    fn merkle_odd_leaves() {
        let leaves: Vec<D> = (1..=3u8).map(|i| hash_bytes(&[i])).collect();
        let tree = MerkleTree::<Block128, H>::new(&leaves, MerkleArity::Two);

        assert_eq!(tree.num_leaves(), 4);

        let proof0 = tree.prove(0).unwrap();
        assert!(MerkleTree::<Block128, H>::verify(
            &tree.root(),
            leaves[0],
            0,
            &proof0,
            MerkleArity::Two
        ));

        let proof2 = tree.prove(2).unwrap();
        assert!(MerkleTree::<Block128, H>::verify(
            &tree.root(),
            leaves[2],
            2,
            &proof2,
            MerkleArity::Two
        ));
    }

    #[test]
    fn merkle_empty() {
        let leaves: Vec<D> = vec![];
        let tree = MerkleTree::<Block128, H>::new(&leaves, MerkleArity::Two);
        assert_eq!(tree.root(), D::ZERO);
        assert_eq!(tree.num_leaves, 0);
    }

    #[test]
    fn streaming_build_matches_new() {
        let leaves: Vec<D> = (0..1024u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();

        let tree_ref = MerkleTree::<Block128, H>::new(&leaves, MerkleArity::Two);

        let (mut tree_stream, leaf_offset) =
            MerkleTree::<Block128, H>::allocate_tree(leaves.len(), MerkleArity::Two);
        let leaf_layer = tree_stream.leaves_mut(leaf_offset).unwrap();

        for (i, slot) in leaf_layer.iter_mut().enumerate() {
            if i < leaves.len() {
                slot.write(leaves[i]);
            } else {
                slot.write(D::ZERO);
            }
        }

        tree_stream.build_layers(leaf_offset).unwrap();

        assert_eq!(tree_stream.root(), tree_ref.root());

        for idx in [0usize, 1, 2, 511, 1023] {
            let proof = tree_stream.prove(idx).unwrap();
            assert!(MerkleTree::<Block128, H>::verify(
                &tree_stream.root(),
                leaves[idx],
                idx,
                &proof,
                MerkleArity::Two
            ));
        }
    }

    #[test]
    fn allocate_tree_padding_behavior_matches_new() {
        for n in [3usize, 5, 6] {
            let leaves: Vec<D> = (0..(n as u32))
                .map(|i| hash_bytes(&i.to_le_bytes()))
                .collect();

            let tree_ref = MerkleTree::<Block128, H>::new(&leaves, MerkleArity::Two);

            let (mut tree_stream, leaf_offset) =
                MerkleTree::<Block128, H>::allocate_tree(n, MerkleArity::Two);
            let leaf_layer = tree_stream.leaves_mut(leaf_offset).unwrap();

            for (i, slot) in leaf_layer.iter_mut().enumerate() {
                if i < leaves.len() {
                    slot.write(leaves[i]);
                } else {
                    slot.write(D::ZERO);
                }
            }

            tree_stream.build_layers(leaf_offset).unwrap();

            assert_eq!(tree_stream.num_leaves(), tree_ref.num_leaves());
            assert_eq!(tree_stream.root(), tree_ref.root());

            for (idx, &leaf) in leaves.iter().enumerate() {
                let proof = tree_stream.prove(idx).unwrap();
                assert!(MerkleTree::<Block128, H>::verify(
                    &tree_stream.root(),
                    leaf,
                    idx,
                    &proof,
                    MerkleArity::Two
                ));
            }
        }
    }

    #[test]
    fn prove_rejects_oob_leaf_index() {
        let leaves: Vec<D> = (0..8u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();
        let tree = MerkleTree::<Block128, H>::new(&leaves, MerkleArity::Two);

        assert!(tree.prove(8).is_err());
        assert!(tree.prove(usize::MAX).is_err());
    }

    #[test]
    fn same_leaves_same_root() {
        let leaves: Vec<D> = (0..64u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();

        let t1 = MerkleTree::<Block128, H>::new(&leaves, MerkleArity::Two);
        let t2 = MerkleTree::<Block128, H>::new(&leaves, MerkleArity::Two);

        assert_eq!(t1.root(), t2.root());
    }

    #[test]
    fn different_leaf_changes_root() {
        let mut leaves: Vec<D> = (0..64u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();

        let t1 = MerkleTree::<Block128, H>::new(&leaves, MerkleArity::Two);

        leaves[17] = hash_bytes(b"different");

        let t2 = MerkleTree::<Block128, H>::new(&leaves, MerkleArity::Two);

        assert_ne!(t1.root(), t2.root());
    }

    #[test]
    fn batch_proof_verifies_and_matches_single_paths() {
        let leaf_hashes: Vec<D> = (0..64u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();
        let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, MerkleArity::Two);
        let root = tree.root();

        for query in [
            &[0usize][..],
            &[63],
            &[0, 1],
            &[0, 63],
            &[7, 7, 7],
            &[0, 1, 2, 5, 17, 63],
            &[1, 3, 5, 7, 9, 11, 40, 41],
        ] {
            let proof = tree.prove_batch(query, query.len()).unwrap();
            let leaves = batch_leaves(query, &leaf_hashes);

            assert!(
                MerkleTree::<Block128, H>::verify_batch(
                    &root,
                    64,
                    query.len(),
                    &leaves,
                    &proof,
                    MerkleArity::Two
                ),
                "batch proof rejected for {query:?}"
            );

            for &(idx, leaf) in &leaves {
                let single = tree.prove(idx).unwrap();
                assert!(MerkleTree::<Block128, H>::verify(
                    &root,
                    leaf,
                    idx,
                    &single,
                    MerkleArity::Two
                ));
            }
        }
    }

    #[test]
    fn batch_proof_full_leaf_set_needs_no_siblings() {
        let leaf_hashes: Vec<D> = (0..32u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();
        let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, MerkleArity::Two);

        let all: Vec<usize> = (0..32).collect();
        let proof = tree.prove_batch(&all, all.len()).unwrap();

        assert_eq!(proof, Multiproof::default());

        let leaves = batch_leaves(&all, &leaf_hashes);

        assert!(MerkleTree::<Block128, H>::verify_batch(
            &tree.root(),
            32,
            all.len(),
            &leaves,
            &proof,
            MerkleArity::Two
        ));
    }

    #[test]
    fn batch_proof_single_leaf_sibling_count_is_depth() {
        let leaf_hashes: Vec<D> = (0..64u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();
        let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, MerkleArity::Two);

        let proof = tree.prove_batch(&[42], 1).unwrap();

        assert_eq!(
            proof.siblings.len(),
            6 * D::BYTES,
            "single-leaf octopus is a full path"
        );
        assert_eq!(proof.siblings, tree.prove(42).unwrap().concat());
        assert!(proof.unreached.is_empty());
    }

    #[test]
    fn verify_batch_rejects_tampering() {
        let leaf_hashes: Vec<D> = (0..64u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();

        for arity in [MerkleArity::Two, MerkleArity::Four] {
            let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, arity);
            let root = tree.root();

            let query = [3usize, 8, 8, 20, 55];
            let q = query.len();
            let proof = tree.prove_batch(&query, q).unwrap();
            let leaves = batch_leaves(&query, &leaf_hashes);

            let verify = |root: &D, n: usize, leaves: &[(usize, D)], proof: &Multiproof| {
                MerkleTree::<Block128, H>::verify_batch(root, n, q, leaves, proof, arity)
            };

            assert!(verify(&root, 64, &leaves, &proof), "{arity:?}");

            let mut wrong_leaf = leaves.clone();
            wrong_leaf[1].1 = hash_bytes(b"forged");

            assert!(!verify(&root, 64, &wrong_leaf, &proof), "{arity:?}");

            let mut extra = proof.clone();
            extra.siblings.extend_from_slice(&D::ZERO);

            assert!(
                !verify(&root, 64, &leaves, &extra),
                "{arity:?}: unconsumed extra sibling must reject"
            );

            let mut missing = proof.clone();
            missing.siblings.truncate(proof.siblings.len() - D::BYTES);

            assert!(
                !verify(&root, 64, &leaves, &missing),
                "{arity:?}: missing sibling must reject"
            );

            assert!(
                !verify(&filled::<D>(|_| 9), 64, &leaves, &proof),
                "{arity:?}"
            );

            let unsorted = vec![leaves[2], leaves[0], leaves[1], leaves[3]];

            assert!(
                !verify(&root, 64, &unsorted, &proof),
                "{arity:?}: unsorted leaves must reject"
            );

            let dup = vec![leaves[0], leaves[0], leaves[1]];

            assert!(
                !verify(&root, 64, &dup, &proof),
                "{arity:?}: duplicate leaf indices must reject"
            );

            assert!(
                !verify(&root, 63, &leaves, &proof),
                "{arity:?}: non-power-of-two leaf count must reject"
            );
        }
    }

    #[test]
    fn batch_proof_padded_tree() {
        let leaf_hashes: Vec<D> = (0..5u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();
        let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, MerkleArity::Two);
        let padded = tree.num_leaves();

        assert_eq!(padded, 8);

        let query = [0usize, 4];
        let proof = tree.prove_batch(&query, query.len()).unwrap();
        let padded_hashes: Vec<D> = (0..padded)
            .map(|i| {
                if i < leaf_hashes.len() {
                    leaf_hashes[i]
                } else {
                    D::ZERO
                }
            })
            .collect();

        let leaves = batch_leaves(&query, &padded_hashes);

        assert!(MerkleTree::<Block128, H>::verify_batch(
            &tree.root(),
            padded,
            query.len(),
            &leaves,
            &proof,
            MerkleArity::Two
        ));
    }

    #[test]
    fn prove_batch_rejects_oob_index() {
        let leaf_hashes: Vec<D> = (0..8u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();
        let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, MerkleArity::Two);

        assert!(tree.prove_batch(&[0, 8], 2).is_err());
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic]
    fn root_panics_if_not_built_in_debug() {
        let (tree, _leaf_offset) = MerkleTree::<Block128, H>::allocate_tree(4, MerkleArity::Two);
        let _ = tree.root();
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic]
    fn prove_panics_if_not_built_in_debug() {
        let (tree, _leaf_offset) = MerkleTree::<Block128, H>::allocate_tree(4, MerkleArity::Two);
        let _ = tree.prove(0);
    }

    #[test]
    fn subtree_layers_equal_level_by_level_layers() {
        for count in [1usize, 2, 3, 1023, 1024, 1025, 4096, 70_000] {
            let leaves: Vec<D> = (0..count as u32)
                .map(|i| hash_bytes(&i.to_le_bytes()))
                .collect();

            let tree = MerkleTree::<Block128, H>::new(&leaves, MerkleArity::Two);
            let num_leaves = tree.num_leaves();

            let mut expected = vec![D::ZERO; 2 * num_leaves - 1];
            expected[num_leaves - 1..num_leaves - 1 + count].copy_from_slice(&leaves);

            for i in (0..num_leaves - 1).rev() {
                expected[i] = hash_node::<H>(&expected[2 * i + 1..2 * i + 3], MerkleArity::Two);
            }

            // SAFETY: `new` returns a built tree, every node initialized.
            let built: Vec<D> = tree
                .nodes
                .iter()
                .map(|n| unsafe { n.assume_init() })
                .collect();

            assert_eq!(built, expected, "{count} leaves");
        }
    }

    #[cfg(feature = "blake3")]
    #[test]
    fn blake3_preimages_end_in_their_tags() {
        check_tags::<crate::blake3::Blake3Hasher>();
    }

    #[cfg(feature = "sha2")]
    #[test]
    fn sha256_preimages_end_in_their_tags() {
        check_tags::<crate::sha256::Sha256Hasher>();
    }

    #[cfg(feature = "sha3")]
    #[test]
    fn sha3_preimages_end_in_their_tags() {
        check_tags::<crate::sha3::Sha3_256Hasher>();
    }

    #[cfg(feature = "shake256")]
    #[test]
    fn shake256_preimages_end_in_their_tags() {
        check_tags::<crate::shake256::Shake256Hasher>();
    }

    #[test]
    fn layer_log_is_ceil_log2_capped_at_depth() {
        for (queries, depth, want) in [
            (0, 15, 0),
            (1, 15, 0),
            (2, 15, 1),
            (5, 15, 3),
            (121, 13, 7),
            (153, 16, 8),
            (256, 15, 8),
            (287, 15, 9),
            (513, 15, 10),
            (287, 6, 6),
            (4, 0, 0),
        ] {
            assert_eq!(
                layer_log(queries, depth, MerkleArity::Two),
                want,
                "{queries} queries, depth {depth}"
            );
        }
    }

    #[test]
    fn unreached_section_is_layer_minus_reached_positions() {
        let leaf_hashes: Vec<D> = (0..256u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();
        let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, MerkleArity::Two);

        for query in [
            &[200usize][..],
            &[0, 255],
            &[9, 9, 9, 9, 9],
            &[3, 8, 8, 20, 55, 130, 131, 254],
            &[1, 17, 33, 49, 65, 81, 97, 113, 129, 145, 161, 177, 193],
        ] {
            let level = layer_log(query.len(), 8, MerkleArity::Two);
            let layer = reference_layer::<H>(&leaf_hashes, level, MerkleArity::Two);

            let expected: Vec<u8> = (0..1usize << level)
                .filter(|&p| query.iter().all(|&idx| idx >> (8 - level) != p))
                .flat_map(|p| layer[p])
                .collect();

            let proof = tree.prove_batch(query, query.len()).unwrap();

            assert_eq!(proof.unreached, expected, "{query:?}");
            assert!(MerkleTree::<Block128, H>::verify_batch(
                &tree.root(),
                256,
                query.len(),
                &batch_leaves(query, &leaf_hashes),
                &proof,
                MerkleArity::Two
            ));
        }
    }

    #[test]
    fn layer_at_depth_ships_unopened_leaves() {
        let leaf_hashes: Vec<D> = (0..16u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();
        let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, MerkleArity::Two);

        let query = [2usize, 7, 11].repeat(6);
        let proof = tree.prove_batch(&query, query.len()).unwrap();

        let unopened: Vec<u8> = (0..16)
            .filter(|i| ![2, 7, 11].contains(i))
            .flat_map(|i| leaf_hashes[i])
            .collect();

        assert_eq!(layer_log(query.len(), 4, MerkleArity::Two), 4);
        assert!(proof.siblings.is_empty());
        assert_eq!(proof.unreached, unopened);
        assert!(MerkleTree::<Block128, H>::verify_batch(
            &tree.root(),
            16,
            query.len(),
            &batch_leaves(&query, &leaf_hashes),
            &proof,
            MerkleArity::Two
        ));
    }

    #[test]
    fn verify_batch_rejects_forged_unreached_section() {
        let leaf_hashes: Vec<D> = (0..64u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();

        let query = [3usize, 8, 8, 20, 55];
        let q = query.len();
        let leaves = batch_leaves(&query, &leaf_hashes);

        // The five draws reach 4 of the 8 binary layer
        // nodes and 4 of the 16 four-ary ones.
        for (arity, unreached) in [(MerkleArity::Two, 4), (MerkleArity::Four, 12)] {
            let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, arity);
            let root = tree.root();
            let proof = tree.prove_batch(&query, q).unwrap();

            assert_eq!(proof.unreached.len(), unreached * D::BYTES, "{arity:?}");

            let mut flipped = proof.clone();
            flipped.unreached[2 * D::BYTES] ^= 1;

            let mut extra = proof.clone();
            extra.unreached.extend_from_slice(&D::ZERO);

            let mut missing = proof.clone();
            missing.unreached.truncate(proof.unreached.len() - D::BYTES);

            let mut swapped = proof.clone();
            swapped.unreached[..2 * D::BYTES].rotate_left(D::BYTES);

            for forged in [flipped, extra, missing, swapped] {
                assert!(
                    !MerkleTree::<Block128, H>::verify_batch(&root, 64, q, &leaves, &forged, arity),
                    "{arity:?}"
                );
            }

            // Draw counts whose layer differs from five's at both arities
            for other in [4, 17] {
                assert!(
                    !MerkleTree::<Block128, H>::verify_batch(
                        &root, 64, other, &leaves, &proof, arity
                    ),
                    "{arity:?}, {other} draws"
                );
            }
        }
    }

    #[test]
    fn multiproof_roundtrips_across_depths_and_draw_counts() {
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        for arity in [MerkleArity::Two, MerkleArity::Four] {
            for depth in 0..=9 {
                let num_leaves = 1usize << depth;
                let leaf_hashes: Vec<D> = (0..num_leaves as u32)
                    .map(|i| hash_bytes(&i.to_le_bytes()))
                    .collect();

                let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, arity);
                let root = tree.root();

                for draws in [1usize, 2, 3, 7, 64, 287, 600] {
                    let query = random_indices(&mut state, draws, num_leaves);
                    let level = layer_log(draws, depth, arity);

                    let mut reached: Vec<usize> =
                        query.iter().map(|i| i >> (depth - level)).collect();
                    reached.sort_unstable();
                    reached.dedup();

                    let proof = tree.prove_batch(&query, draws).unwrap();
                    let leaves = batch_leaves(&query, &leaf_hashes);
                    let case = format!("{arity:?}, depth {depth}, {draws} draws");

                    assert_eq!(
                        proof.unreached.len(),
                        ((1 << level) - reached.len()) * D::BYTES,
                        "{case}"
                    );
                    assert!(
                        MerkleTree::<Block128, H>::verify_batch(
                            &root, num_leaves, draws, &leaves, &proof, arity
                        ),
                        "{case}"
                    );

                    let expansion = MerkleTree::<Block128, H>::expand_batch(
                        &root, num_leaves, draws, &leaves, &proof, arity,
                    )
                    .unwrap();

                    let opened: Vec<usize> = expansion.paths().map(|(index, _)| index).collect();
                    let distinct: Vec<usize> = leaves.iter().map(|&(index, _)| index).collect();

                    assert_eq!(opened, distinct, "{case}");
                    assert_eq!(
                        expansion.layer,
                        reference_layer::<H>(&leaf_hashes, level, arity),
                        "{case}"
                    );

                    for (index, path) in expansion.paths() {
                        assert!(
                            MerkleTree::<Block128, H>::verify(
                                &root,
                                leaf_hashes[index],
                                index,
                                path,
                                arity
                            ),
                            "{case}, leaf {index}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn symbol_leaves_concatenate_member_runs_under_their_tag() {
        let wide: Vec<u8> = (0..64u8).collect();
        let narrow: Vec<u8> = (100..116u8).collect();
        let members = [(wide.as_slice(), 16), (narrow.as_slice(), 4)];

        let mut leaves = vec![D::ZERO; 4];
        hash_symbol_leaves::<H>(&members, Tag::PoolLeaf, &mut leaves, &mut Vec::new());

        for (j, leaf) in leaves.iter().enumerate() {
            let mut preimage = wide[16 * j..16 * (j + 1)].to_vec();
            preimage.extend_from_slice(&narrow[4 * j..4 * (j + 1)]);
            preimage.push(Tag::PoolLeaf as u8);

            assert_eq!(*leaf, H::digest(&preimage));
        }

        let parts = [&wide[..16], &narrow[..4]];

        assert_ne!(
            hash_symbol_leaf::<H>(parts, Tag::PoolLeaf),
            hash_symbol_leaf::<H>(parts, Tag::RoundLeaf)
        );
    }

    #[cfg(feature = "blake3")]
    #[test]
    fn blake3_symbol_leaves_match_per_leaf_hash() {
        check_symbol_leaves::<crate::blake3::Blake3Hasher>();
    }

    #[cfg(feature = "sha2")]
    #[test]
    fn sha256_symbol_leaves_match_per_leaf_hash() {
        check_symbol_leaves::<crate::sha256::Sha256Hasher>();
    }

    #[cfg(feature = "sha3")]
    #[test]
    fn sha3_symbol_leaves_match_per_leaf_hash() {
        check_symbol_leaves::<crate::sha3::Sha3_256Hasher>();
    }

    #[cfg(feature = "shake256")]
    #[test]
    fn shake256_symbol_leaves_match_per_leaf_hash() {
        check_symbol_leaves::<crate::shake256::Shake256Hasher>();
    }

    #[cfg(feature = "blake3")]
    #[test]
    fn blake3_tree_root_matches_per_node_hash() {
        check_layers::<crate::blake3::Blake3Hasher>();
    }

    #[cfg(feature = "sha2")]
    #[test]
    fn sha256_tree_root_matches_per_node_hash() {
        check_layers::<crate::sha256::Sha256Hasher>();
    }

    #[cfg(feature = "sha3")]
    #[test]
    fn sha3_tree_root_matches_per_node_hash() {
        check_layers::<crate::sha3::Sha3_256Hasher>();
    }

    #[cfg(feature = "shake256")]
    #[test]
    fn shake256_tree_root_matches_per_node_hash() {
        check_layers::<crate::shake256::Shake256Hasher>();
    }

    #[cfg(feature = "blake3")]
    #[test]
    fn blake3_batch_proof_roundtrips_and_rejects_tampering() {
        check_batch::<crate::blake3::Blake3Hasher>();
    }

    #[cfg(feature = "sha2")]
    #[test]
    fn sha256_batch_proof_roundtrips_and_rejects_tampering() {
        check_batch::<crate::sha256::Sha256Hasher>();
    }

    #[cfg(feature = "sha3")]
    #[test]
    fn sha3_batch_proof_roundtrips_and_rejects_tampering() {
        check_batch::<crate::sha3::Sha3_256Hasher>();
    }

    #[cfg(feature = "shake256")]
    #[test]
    fn shake256_batch_proof_roundtrips_and_rejects_tampering() {
        check_batch::<crate::shake256::Shake256Hasher>();
    }

    #[test]
    fn pruned_tree_root_and_multiproof_match_full_tree() {
        let mut state = 0x9E37_79B9_7F4A_7C15u64;

        // Four-ary floors sit at even heights or at the root of the odd depth 9
        for (arity, depth, floors) in [
            (MerkleArity::Two, 10, [0, 1, 6, 10]),
            (MerkleArity::Four, 10, [0, 2, 6, 10]),
            (MerkleArity::Four, 9, [0, 2, 6, 9]),
        ] {
            let leaf_hashes: Vec<D> = (0..1u32 << depth)
                .map(|i| hash_bytes(&i.to_le_bytes()))
                .collect();

            let full = MerkleTree::<Block128, H>::new(&leaf_hashes, arity);

            for floor in floors {
                let tree = pruned(&leaf_hashes, floor, arity);
                let span = 1 << floor;

                assert_eq!(tree.root(), full.root(), "{arity:?}, floor {floor}");

                for draws in [1usize, 2, 3, 15, 16, 17, 64, 287, 2000] {
                    let query = random_indices(&mut state, draws, leaf_hashes.len());
                    let proof = tree.prove_batch_with(&query, draws, |s, hashes| {
                        hashes.copy_from_slice(&leaf_hashes[s * span..(s + 1) * span]);
                    });

                    assert_eq!(
                        proof,
                        full.prove_batch(&query, draws),
                        "{arity:?}, depth {depth}, floor {floor}, {draws} draws"
                    );
                }
            }
        }
    }

    #[test]
    fn prove_batch_with_rejects_wrong_subtree_hashes() {
        let leaf_hashes: Vec<D> = (0..1024u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();

        let forged = |s: usize, hashes: &mut [D]| {
            hashes.copy_from_slice(&leaf_hashes[64 * s..64 * (s + 1)]);

            if s == 3 {
                hashes[17].as_mut()[0] ^= 1;
            }
        };

        for arity in [MerkleArity::Two, MerkleArity::Four] {
            let full = MerkleTree::<Block128, H>::new(&leaf_hashes, arity);
            let tree = pruned(&leaf_hashes, 6, arity);

            assert_eq!(
                tree.prove_batch_with(&[64 * 3 + 5], 1, forged),
                Err(Error::SubtreeMismatch { subtree: 3 })
            );
            assert_eq!(
                tree.prove_batch_with(&[5], 17, forged),
                Err(Error::SubtreeMismatch { subtree: 3 })
            );
            assert_eq!(
                tree.prove_batch_with(&[5], 1, forged),
                full.prove_batch(&[5], 1)
            );
        }
    }

    #[test]
    fn pruned_tree_rejects_prove_and_prove_batch() {
        let leaf_hashes: Vec<D> = (0..64u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();

        for arity in [MerkleArity::Two, MerkleArity::Four] {
            let tree = pruned(&leaf_hashes, 2, arity);

            assert_eq!(tree.prove(5), Err(Error::Pruned { floor: 2 }));
            assert_eq!(
                tree.prove_batch(&[5, 9], 2),
                Err(Error::Pruned { floor: 2 })
            );
        }
    }

    #[test]
    fn arity_decode() {
        assert_eq!(MerkleArity::try_from(1), Ok(MerkleArity::Two));
        assert_eq!(MerkleArity::try_from(2), Ok(MerkleArity::Four));

        for log in [0, 3, u32::MAX] {
            assert_eq!(
                MerkleArity::try_from(log),
                Err(Error::UnsupportedArity { log })
            );
        }
    }

    #[test]
    fn four_ary_layer() {
        // (queries, depth, layer): 130 queries clear 128 bits at rate 1/4, 86 at
        // rate 1/8; odd distance to the depth moves the layer one level down.
        for (queries, depth, want) in [
            (0, 15, 0),
            (1, 15, 0),
            (2, 16, 2),
            (2, 15, 1),
            (130, 18, 8),
            (130, 17, 9),
            (86, 18, 8),
            (86, 17, 7),
            (513, 9, 9),
            (4, 0, 0),
        ] {
            assert_eq!(
                layer_log(queries, depth, MerkleArity::Four),
                want,
                "{queries} queries, depth {depth}"
            );
        }
    }

    #[test]
    fn four_ary_paths() {
        for depth in 0..=9usize {
            let leaf_hashes: Vec<D> = (0..1u32 << depth)
                .map(|i| hash_bytes(&i.to_le_bytes()))
                .collect();

            let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, MerkleArity::Four);
            let root = tree.root();

            let verify = |leaf: D, index: usize, path: &[D]| {
                MerkleTree::<Block128, H>::verify(&root, leaf, index, path, MerkleArity::Four)
            };

            for (index, &leaf) in leaf_hashes.iter().enumerate() {
                let path = tree.prove(index).unwrap();

                assert_eq!(path.len(), path_digests(depth, 0, MerkleArity::Four));
                assert!(verify(leaf, index, &path), "depth {depth}, leaf {index}");
                assert!(!verify(hash_bytes(b"forged"), index, &path));
                assert!(
                    !verify(leaf, index + (1 << depth), &path),
                    "depth {depth}, leaf {index}"
                );

                if let Some((_, short)) = path.split_last() {
                    assert!(!verify(leaf, index, short), "depth {depth}, leaf {index}");
                }
            }
        }
    }

    #[test]
    fn expand_refusals() {
        let leaf_hashes: Vec<D> = (0..256u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();
        let query = [3usize, 8, 8, 20, 55, 130, 131, 254];
        let leaves = batch_leaves(&query, &leaf_hashes);

        for arity in [MerkleArity::Two, MerkleArity::Four] {
            let tree = MerkleTree::<Block128, H>::new(&leaf_hashes, arity);
            let root = tree.root();
            let proof = tree.prove_batch(&query, query.len()).unwrap();

            let mut sibling = proof.clone();
            sibling.siblings[0] ^= 1;

            let mut unreached = proof.clone();
            unreached.unreached[0] ^= 1;

            let mut leaf = leaves.clone();
            leaf[2].1 = hash_bytes(b"forged");

            let mut position = leaves.clone();
            position[2].0 += 1;

            let expand = |leaves: &[(usize, D)], proof: &Multiproof| {
                MerkleTree::<Block128, H>::expand_batch(
                    &root,
                    256,
                    query.len(),
                    leaves,
                    proof,
                    arity,
                )
            };

            assert!(expand(&leaves, &proof).is_some(), "{arity:?}");

            for (leaves, proof) in [
                (&leaves, &sibling),
                (&leaves, &unreached),
                (&leaf, &proof),
                (&position, &proof),
            ] {
                let accepted = MerkleTree::<Block128, H>::verify_batch(
                    &root,
                    256,
                    query.len(),
                    leaves,
                    proof,
                    arity,
                );

                assert!(!accepted, "{arity:?}");
                assert!(expand(leaves, proof).is_none(), "{arity:?}");
            }
        }
    }

    #[test]
    fn four_ary_odd_floor() {
        let leaf_hashes: Vec<D> = (0..64u32).map(|i| hash_bytes(&i.to_le_bytes())).collect();
        let mut roots = leaf_hashes.clone();
        let count = reduce_subtrees::<H>(&mut roots, 2, MerkleArity::Four).unwrap();

        let tree = MerkleTree::<Block128, H>::from_subtree_roots(
            64,
            1,
            &roots[..count],
            MerkleArity::Four,
        );

        assert_eq!(
            tree.err(),
            Some(Error::SubtreeTiling {
                num_leaves: 64,
                floor: 1,
                roots: 32,
            })
        );
    }

    #[test]
    fn layer_past_depth_has_no_path() {
        for arity in [MerkleArity::Two, MerkleArity::Four] {
            assert_eq!(path_digests(3, 5, arity), 0, "{arity:?}");
        }
    }

    #[test]
    fn subtrees_must_tile_leaves() {
        let mut leaves = [D::ZERO; 6];
        for span in [4, 3] {
            assert_eq!(
                reduce_subtrees::<H>(&mut leaves, span, MerkleArity::Two),
                Err(Error::SubtreeWidth { leaves: 6, span })
            );
        }
    }

    #[test]
    fn walk_known_answers() {
        for case in [&BINARY16, &QUAD32, &QUAD16, &QUAD32_CLIMB] {
            let tree = MerkleTree::<Block128, Toy>::new(&toy_leaves(case.num_leaves), case.arity);
            let proof = tree.prove_batch(case.indices, case.queries).unwrap();

            assert_eq!(tree.root(), case.root);
            assert_eq!(proof.siblings, case.siblings);
            assert_eq!(proof.unreached, case.unreached);
            assert!(walk_verdict(case, case.siblings, case.unreached));
        }

        let mut changed = BINARY16.siblings.to_vec();
        changed[64] = changed[64].wrapping_add(1);

        let short = &QUAD32.unreached[..QUAD32.unreached.len() - 32];
        let extra = [QUAD16.siblings, &[0u8; 32]].concat();

        let mut changed_top = QUAD32_CLIMB.siblings.to_vec();
        changed_top[192] = changed_top[192].wrapping_add(1);

        assert!(!walk_verdict(&BINARY16, &changed, BINARY16.unreached));
        assert!(!walk_verdict(&QUAD32, QUAD32.siblings, short));
        assert!(!walk_verdict(&QUAD16, &extra, QUAD16.unreached));
        assert!(!walk_verdict(
            &QUAD32_CLIMB,
            &changed_top,
            QUAD32_CLIMB.unreached
        ));
    }
}
