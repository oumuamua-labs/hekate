// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! A table commits physical columns and its constraints
//! read virtual ones, which a `VirtualExpander` derives,
//! each physical column read as its tower bits or whole.
//!
//! # Examples
//!
//! ```
//! use hekate_core::trace::ColumnType;
//! use hekate_program::expander::VirtualExpander;
//!
//! // The Keccak chiplet's 28 committed columns, 25 lanes and a round
//! // word read as bits, the lanes again whole, and two control bits
//! let expander = VirtualExpander::new()
//!     .expand_bits(25, ColumnType::B64)
//!     .expand_bits(1, ColumnType::B32)
//!     .reuse_pass_through(0, 25)
//!     .control_bits(2)
//!     .build()?;
//!
//! assert_eq!(expander.virtual_layout().len(), 25 * 64 + 32 + 25 + 2);
//! # Ok::<(), hekate_core::errors::Error>(())
//! ```

use alloc::vec;
use alloc::vec::Vec;
use core::iter::repeat_n;
use core::ops::Range;
use hekate_core::errors::Error;
use hekate_core::fold::PolyKind;
use hekate_core::poly::PolyVariant;
use hekate_core::trace::{ColumnType, Trace, TraceColumn, TraceCompatibleField};
use hekate_math::{Bit, Block8, Block16, Block32, Block64, Flat, HardwareField, TowerField};

use crate::fold_pool::UnitWeights;
use crate::linearized::{LinearMap, MAX_BYTES, width_error};

/// Planes of the ring blind, the uniform column that
/// blinded tables add once they read some column as bits.
pub const RING_BLIND_BITS: usize = 128;

/// Degree of the eval sumcheck's round polynomials.
pub const EVAL_SUMCHECK_DEGREE: usize = 2;

/// Bits of a code symbol: the width a unit packs into.
const BITS: usize = 128;

/// One packing entry, its physical columns and how constraints read them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExpansionEntry {
    /// The next `count` `storage` columns, each read as its tower bits.
    ExpandBits { count: usize, storage: ColumnType },

    /// The next `count` `storage` columns, each read whole.
    PassThrough { count: usize, storage: ColumnType },

    /// The next `count` `Bit` columns, each read whole.
    ControlBits { count: usize },

    /// `count` earlier `storage` columns from `phy_col_start`, read whole again.
    ReusePassThrough {
        phy_col_start: usize,
        count: usize,
        storage: ColumnType,
    },

    /// `count` earlier `storage` columns from `phy_col_start`, read as bits again.
    ReuseExpandBits {
        phy_col_start: usize,
        count: usize,
        storage: ColumnType,
    },
}

/// Physical-to-virtual column mapping rule.
#[derive(Clone, Copy, Debug)]
enum EntryKind {
    /// N physical columns to N × bit_width virtual Bit columns.
    ExpandBits { count: usize, storage: ColumnType },

    /// N physical columns to N virtual columns of the same type.
    PassThrough { count: usize, storage: ColumnType },

    /// N physical Bit columns to N virtual Bit columns.
    ControlBits { count: usize },
}

impl EntryKind {
    fn count(&self) -> usize {
        match self {
            Self::ExpandBits { count, .. }
            | Self::PassThrough { count, .. }
            | Self::ControlBits { count } => *count,
        }
    }

    fn storage(&self) -> ColumnType {
        match self {
            Self::ExpandBits { storage, .. } | Self::PassThrough { storage, .. } => *storage,
            Self::ControlBits { .. } => ColumnType::Bit,
        }
    }
}

/// Pre-computed expansion entry
/// with frozen byte/column offsets.
#[derive(Clone, Copy, Debug)]
struct CompiledEntry {
    /// Physical column index,
    /// relative to `phy_start_idx`.
    phy_col_start: usize,

    /// Byte offset in the committed row.
    byte_offset: usize,
    virt_start: usize,
    kind: EntryKind,

    /// True if this entry reuses physical
    /// columns declared by a prior entry.
    reuse: bool,
}

/// Binding of whole unit `unit` to `width` planes of ring unit
/// `ring` from `first` on: `c = Σ_v π_v c[first + v]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlaneBinding {
    /// Unit of the whole read.
    pub unit: usize,

    /// Unit holding the column's planes.
    pub ring: usize,

    /// Position of the first plane among the claims of `ring`.
    pub first: usize,

    /// Count of planes bound, the column's width in bits.
    pub width: usize,
}

/// Plane binding in claim indices, as the outer statement reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimBinding {
    /// Claim of the whole read.
    pub whole: usize,

    /// Claim of the first plane, the rest following in order.
    pub first: usize,

    /// Count of plane claims.
    pub width: usize,
}

/// Claims of the columns one block packs over `field`:
/// claim `m` at bit `m·w` of each cell, `w` the field's
/// width. A unit over GF(2^128) is one whole column.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unit {
    /// Field `K` of the unit, named by its column type.
    pub field: ColumnType,

    /// Indices of the claims the unit packs, lowest bit position first.
    pub claims: Vec<usize>,

    /// Marks a unit that also ships
    /// each claim at the next row.
    pub next: bool,
}

enum UnitOp {
    Ring(usize, usize),
    Whole(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Home {
    Column(usize),
    Helper(usize),
    Fixed(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    Trace(usize),
    Helper(usize),
    Fixed(usize),
    Bound,
}

/// Physical source of one virtual column: the whole
/// column, or tower bit `bit` of its `planes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ColumnRead {
    Whole(usize),
    Plane {
        column: usize,
        bit: usize,
        planes: usize,
    },
}

impl ColumnRead {
    pub(crate) fn column(self) -> usize {
        match self {
            ColumnRead::Whole(column) | ColumnRead::Plane { column, .. } => column,
        }
    }
}

/// Packing of one table, mapping the physical columns it commits,
/// entry by entry, to the virtual columns its constraints read.
#[derive(Clone, Debug)]
pub struct VirtualExpander {
    entries: Vec<CompiledEntry>,
    fresh: Vec<usize>,
    num_virtual: usize,
    num_physical: usize,
    physical_row_bytes: usize,
    virtual_layout: Vec<ColumnType>,
    error: Option<Error>,
}

impl VirtualExpander {
    /// Starts the packing with no entries.
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            fresh: Vec::new(),
            num_virtual: 0,
            num_physical: 0,
            physical_row_bytes: 0,
            virtual_layout: Vec::new(),
            error: None,
        }
    }

    /// Finishes the packing, failing with the first error its calls recorded.
    pub fn build(self) -> Result<Self, Error> {
        match self.error {
            Some(e) => Err(e),
            None => Ok(self),
        }
    }

    /// Adds `count` physical `storage` columns (`B8` to `B64`) read as tower bits.
    /// Each gives one virtual `Bit` column per bit, lowest bit first.
    pub fn expand_bits(mut self, count: usize, storage: ColumnType) -> Self {
        if self.error.is_some() {
            return self;
        }

        let bits_per = match expand_bit_width(storage) {
            Ok(v) => v,
            Err(e) => {
                self.error = Some(e);
                return self;
            }
        };

        let byte_offset = self.physical_row_bytes;
        let phy_col_start = self.num_physical;
        let virt_start = self.num_virtual;

        self.push_entry(CompiledEntry {
            phy_col_start,
            byte_offset,
            virt_start,
            kind: EntryKind::ExpandBits { count, storage },
            reuse: false,
        });

        let virt_count = count * bits_per;
        self.virtual_layout
            .extend(repeat_n(ColumnType::Bit, virt_count));

        self.num_virtual += virt_count;
        self.num_physical += count;
        self.physical_row_bytes += count * storage.byte_size();

        self
    }

    /// Adds `count` physical `storage` columns that constraints read whole.
    pub fn pass_through(mut self, count: usize, storage: ColumnType) -> Self {
        if self.error.is_some() {
            return self;
        }

        let byte_offset = self.physical_row_bytes;
        let phy_col_start = self.num_physical;
        let virt_start = self.num_virtual;

        self.push_entry(CompiledEntry {
            phy_col_start,
            byte_offset,
            virt_start,
            kind: EntryKind::PassThrough { count, storage },
            reuse: false,
        });

        self.virtual_layout.extend(repeat_n(storage, count));

        self.num_virtual += count;
        self.num_physical += count;
        self.physical_row_bytes += count * storage.byte_size();

        self
    }

    /// Adds `count` physical `Bit` columns that constraints read whole.
    pub fn control_bits(mut self, count: usize) -> Self {
        if self.error.is_some() {
            return self;
        }

        let byte_offset = self.physical_row_bytes;
        let phy_col_start = self.num_physical;
        let virt_start = self.num_virtual;

        self.push_entry(CompiledEntry {
            phy_col_start,
            byte_offset,
            virt_start,
            kind: EntryKind::ControlBits { count },
            reuse: false,
        });

        self.virtual_layout.extend(repeat_n(ColumnType::Bit, count));

        self.num_virtual += count;
        self.num_physical += count;
        self.physical_row_bytes += count;

        self
    }

    /// Lets constraints read `count` columns from `phy_col_start` whole without
    /// committing them again, refusing columns that no single entry added.
    pub fn reuse_pass_through(mut self, phy_col_start: usize, count: usize) -> Self {
        if self.error.is_some() {
            return self;
        }

        let end = match phy_col_start.checked_add(count) {
            Some(end) if end <= self.num_physical => end,
            _ => {
                self.error = Some(Error::Protocol {
                    protocol: "virtual_expand",
                    message: "reuse_pass_through: range exceeds declared physical columns",
                });

                return self;
            }
        };

        let (byte_offset, storage) = match self.find_phy_source(phy_col_start, end) {
            Ok(v) => v,
            Err(e) => {
                self.error = Some(e);
                return self;
            }
        };

        self.push_entry(CompiledEntry {
            phy_col_start,
            byte_offset,
            virt_start: self.num_virtual,
            kind: EntryKind::PassThrough { count, storage },
            reuse: true,
        });

        self.virtual_layout.extend(repeat_n(storage, count));

        self.num_virtual += count;

        self
    }

    /// Lets constraints read `count` columns from `phy_col_start` as tower bits
    /// without committing them again, bit order and types as in `expand_bits`.
    pub fn reuse_expand_bits(mut self, phy_col_start: usize, count: usize) -> Self {
        if self.error.is_some() {
            return self;
        }

        let end = match phy_col_start.checked_add(count) {
            Some(end) if end <= self.num_physical => end,
            _ => {
                self.error = Some(Error::Protocol {
                    protocol: "virtual_expand",
                    message: "reuse_expand_bits: range exceeds declared physical columns",
                });

                return self;
            }
        };

        let (byte_offset, storage) = match self.find_phy_source(phy_col_start, end) {
            Ok(v) => v,
            Err(e) => {
                self.error = Some(e);
                return self;
            }
        };

        let bits_per = match expand_bit_width(storage) {
            Ok(v) => v,
            Err(e) => {
                self.error = Some(e);
                return self;
            }
        };

        self.push_entry(CompiledEntry {
            phy_col_start,
            byte_offset,
            virt_start: self.num_virtual,
            kind: EntryKind::ExpandBits { count, storage },
            reuse: true,
        });

        let virt_count = count * bits_per;

        self.virtual_layout
            .extend(repeat_n(ColumnType::Bit, virt_count));

        self.num_virtual += virt_count;

        self
    }

    /// Appends the entries of `other`, its columns numbered after this one's.
    pub fn append(mut self, other: &VirtualExpander) -> Self {
        if self.error.is_some() {
            return self;
        }

        if let Some(e) = &other.error {
            self.error = Some(*e);
            return self;
        }

        let phy_shift = self.num_physical;
        let byte_shift = self.physical_row_bytes;
        let virt_shift = self.num_virtual;

        for entry in &other.entries {
            self.push_entry(CompiledEntry {
                phy_col_start: entry.phy_col_start + phy_shift,
                byte_offset: entry.byte_offset + byte_shift,
                virt_start: entry.virt_start + virt_shift,
                kind: entry.kind,
                reuse: entry.reuse,
            });
        }

        self.virtual_layout.extend_from_slice(&other.virtual_layout);

        self.num_virtual += other.num_virtual;
        self.num_physical += other.num_physical;
        self.physical_row_bytes += other.physical_row_bytes;

        self
    }

    /// Counts the virtual columns that constraints read.
    #[inline]
    pub fn num_virtual_columns(&self) -> usize {
        self.num_virtual
    }

    /// Counts the physical columns that the table commits.
    #[inline]
    pub fn num_physical_columns(&self) -> usize {
        self.num_physical
    }

    /// Gives the byte length of one physical row.
    #[inline]
    pub fn physical_row_bytes(&self) -> usize {
        self.physical_row_bytes
    }

    /// Lists the type of each virtual column, in order.
    #[inline]
    pub fn virtual_layout(&self) -> &[ColumnType] {
        &self.virtual_layout
    }

    /// Refuses entries that leave columns uncovered, run
    /// past the layout or store another type; uncovered
    /// columns enter no master fold, and nothing binds their cells.
    pub(crate) fn check_layout(&self, layout: &[ColumnType]) -> Result<(), Error> {
        unit_ops(layout, Some(&self.expansion_entries()), |_| {})
    }

    /// Parses one physical row's bytes into its virtual row, appended to `res`.
    pub fn parse_row<F: TraceCompatibleField>(
        &self,
        bytes: &[u8],
        res: &mut Vec<Flat<F>>,
    ) -> Result<(), Error> {
        if bytes.len() != self.physical_row_bytes {
            return Err(Error::Protocol {
                protocol: "virtual_expand",
                message: "parse_row: byte slice length mismatch",
            });
        }

        res.reserve(self.num_virtual);

        for entry in &self.entries {
            let off = entry.byte_offset;
            match entry.kind {
                EntryKind::ExpandBits { count, storage } => {
                    let bsz = storage.byte_size();
                    let bits = expand_bit_width(storage)?;

                    for i in 0..count {
                        let start = off + i * bsz;
                        for bit_idx in 0..bits {
                            let bit = parse_tower_bit(storage, &bytes[start..start + bsz], bit_idx);
                            res.push(Flat::from_raw(F::from(Bit::from(bit))));
                        }
                    }
                }
                EntryKind::PassThrough { count, storage } => {
                    let bsz = storage.byte_size();
                    for i in 0..count {
                        let start = off + i * bsz;
                        res.push(storage.parse_from_bytes(&bytes[start..start + bsz]));
                    }
                }
                EntryKind::ControlBits { count } => {
                    for i in 0..count {
                        res.push(Flat::from_raw(F::from(Bit::from(bytes[off + i] & 1))));
                    }
                }
            }
        }

        Ok(())
    }

    /// Builds one borrowed `PolyVariant` per virtual column over `trace`,
    /// the expander's physical columns starting at `phy_start_idx`.
    pub fn expand_variants<'a, F, T: Trace + ?Sized>(
        &self,
        trace: &'a T,
        phy_start_idx: usize,
    ) -> Result<Vec<PolyVariant<'a, F>>, Error>
    where
        F: TraceCompatibleField,
    {
        let columns = trace.columns();

        let mut variants = Vec::with_capacity(self.num_virtual);
        for entry in &self.entries {
            let base = phy_start_idx + entry.phy_col_start;
            match entry.kind {
                EntryKind::ExpandBits { count, storage } => {
                    let bits = expand_bit_width(storage)?;
                    for i in 0..count {
                        let col = columns.get(base + i).ok_or(Error::Protocol {
                            protocol: "virtual_expand",
                            message: "missing physical column for ExpandBits",
                        })?;

                        for bit_idx in 0..bits {
                            variants.push(expand_packed_bit(col, storage, bit_idx)?);
                        }
                    }
                }
                EntryKind::PassThrough { count, storage } => {
                    for i in 0..count {
                        let col = columns.get(base + i).ok_or(Error::Protocol {
                            protocol: "virtual_expand",
                            message: "missing physical column for PassThrough",
                        })?;

                        variants.push(expand_pass_through(col, storage)?);
                    }
                }
                EntryKind::ControlBits { count } => {
                    for i in 0..count {
                        let col = columns.get(base + i).ok_or(Error::Protocol {
                            protocol: "virtual_expand",
                            message: "missing physical column for ControlBits",
                        })?;

                        let data = col.as_bit_slice().ok_or(Error::Protocol {
                            protocol: "virtual_expand",
                            message: "control column must be Bit",
                        })?;

                        variants.push(PolyVariant::BitSlice(data));
                    }
                }
            }
        }

        Ok(variants)
    }

    /// Lists the entries in order, as the wire format and `program_id` read them.
    pub fn expansion_entries(&self) -> Vec<ExpansionEntry> {
        self.entries
            .iter()
            .map(|e| match (e.kind, e.reuse) {
                (EntryKind::PassThrough { count, storage }, true) => {
                    ExpansionEntry::ReusePassThrough {
                        phy_col_start: e.phy_col_start,
                        count,
                        storage,
                    }
                }
                (EntryKind::ExpandBits { count, storage }, true) => {
                    ExpansionEntry::ReuseExpandBits {
                        phy_col_start: e.phy_col_start,
                        count,
                        storage,
                    }
                }
                (EntryKind::ExpandBits { count, storage }, false) => {
                    ExpansionEntry::ExpandBits { count, storage }
                }
                (EntryKind::PassThrough { count, storage }, false) => {
                    ExpansionEntry::PassThrough { count, storage }
                }
                (EntryKind::ControlBits { count }, _) => ExpansionEntry::ControlBits { count },
            })
            .collect()
    }

    pub(crate) fn column_read(&self, virt: usize) -> Option<ColumnRead> {
        let after = self
            .entries
            .partition_point(|entry| entry.virt_start <= virt);

        let entry = self.entries.get(after.checked_sub(1)?)?;
        let offset = virt - entry.virt_start;

        match entry.kind {
            EntryKind::ExpandBits { count, storage } => {
                let planes = storage.byte_size() * 8;

                (offset < count * planes).then_some(ColumnRead::Plane {
                    column: entry.phy_col_start + offset / planes,
                    bit: offset % planes,
                    planes,
                })
            }
            EntryKind::PassThrough { count, .. } | EntryKind::ControlBits { count } => {
                (offset < count).then_some(ColumnRead::Whole(entry.phy_col_start + offset))
            }
        }
    }

    fn push_entry(&mut self, entry: CompiledEntry) {
        if !entry.reuse {
            self.fresh.push(self.entries.len());
        }

        self.entries.push(entry);
    }

    // Fresh entries tile the physical columns in order, their
    // ends never descending; reuse entries point backward.
    fn find_phy_source(&self, start: usize, end: usize) -> Result<(usize, ColumnType), Error> {
        let fresh_end =
            |&at: &usize| self.entries[at].phy_col_start + self.entries[at].kind.count();

        let source = self
            .fresh
            .get(self.fresh.partition_point(|at| fresh_end(at) < end))
            .map(|&at| &self.entries[at]);

        match source {
            Some(entry) if entry.phy_col_start <= start => {
                let storage = entry.kind.storage();

                Ok((
                    entry.byte_offset + (start - entry.phy_col_start) * storage.byte_size(),
                    storage,
                ))
            }
            _ => Err(Error::Protocol {
                protocol: "virtual_expand",
                message: "reuse: source columns not found in any single fresh entry",
            }),
        }
    }
}

impl Default for VirtualExpander {
    fn default() -> Self {
        Self::new()
    }
}

/// Blocks of one table's fixed polynomial: its pinned
/// physical columns, ascending, then its rank clock columns.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct FixedBlocks {
    /// Indices of the pinned physical columns, strictly ascending.
    pub columns: Vec<usize>,

    /// Count of rank clock columns.
    pub clocks: usize,
}

/// Map of the claimed virtual evals and the committed columns onto
/// units: a bit-expanded column's planes join a GF(2) unit, and
/// a column read only whole joins a unit over its own field.
#[derive(Clone)]
pub struct RingSwitchPlan {
    /// Length of `units`.
    pub num_units: usize,

    /// Units, data first, then blinds, rank clocks, `h` and its blinds.
    pub units: Vec<Unit>,

    /// Code field type of each physical column, the blinds last.
    pub phys_rs: Vec<ColumnType>,

    /// Count of blind columns, the ring blind included.
    pub blind_cols: usize,

    /// Count of committed `h` planes.
    pub h_cols: usize,

    /// Count of blinds in the helper polynomial.
    pub h_blinds: usize,

    layout: Vec<ColumnType>,
    entries: Option<Vec<ExpansionEntry>>,
    next_read: Vec<bool>,
    next_slots: Vec<Option<usize>>,
    num_next: usize,
    num_blind: usize,
    num_claims: usize,
    expands: bool,

    fixed: FixedBlocks,
    fixed_claims: Vec<bool>,
    places: Vec<Place>,
    blocks: Vec<Vec<(usize, usize)>>,
    bindings: Vec<PlaneBinding>,
}

impl RingSwitchPlan {
    /// Builds the plan that keeps each physical column in its own trace block.
    pub fn new(
        layout: &[ColumnType],
        entries: Option<&[ExpansionEntry]>,
        num_blind: usize,
        num_h: usize,
        next_read: &[bool],
    ) -> Result<Self, Error> {
        let fixed = FixedBlocks::default();

        Self::build(layout, entries, num_blind, num_h, next_read, false, fixed)
    }

    /// Builds the plan with `fixed` moved to the table's fixed polynomial,
    /// refusing columns outside the layout or out of ascending order.
    pub fn with_fixed(
        layout: &[ColumnType],
        entries: Option<&[ExpansionEntry]>,
        num_blind: usize,
        num_h: usize,
        next_read: &[bool],
        fixed: FixedBlocks,
    ) -> Result<Self, Error> {
        Self::build(layout, entries, num_blind, num_h, next_read, false, fixed)
    }

    /// Packs aligned bit planes, and the columns read only whole
    /// and once by field, into shared blocks; base mode checks
    /// no bindings. Zero knowledge only: errs on fixed blocks.
    pub fn pooled(&self) -> Result<Self, Error> {
        if self.fixed_blocks() > 0 {
            return Err(Error::Protocol {
                protocol: "ring_switch_plan",
                message: "fixed blocks have no pooled form",
            });
        }

        Self::build(
            &self.layout,
            self.entries.as_deref(),
            self.num_blind,
            self.h_cols,
            &self.next_read,
            true,
            FixedBlocks::default(),
        )
    }

    /// Tests whether any unit's field is narrower than GF(2^128).
    pub fn has_subfield_units(&self) -> bool {
        self.units.iter().any(|u| u.field != ColumnType::B128)
    }

    /// Tests whether any column is read as bits.
    pub fn expands_bits(&self) -> bool {
        self.expands
    }

    /// Tests whether the plan carries the ring blind column.
    pub fn has_ring_blind(&self) -> bool {
        self.blind_cols > self.num_blind
    }

    /// Counts the blind columns read whole, the ring blind left out.
    pub fn whole_blinds(&self) -> usize {
        self.num_blind
    }

    /// Counts the current-row claims, which the next-row claims follow.
    pub fn total_claims(&self) -> usize {
        self.num_claims
    }

    /// Counts the next-row claims the plan ships.
    pub fn next_claims(&self) -> usize {
        self.num_next
    }

    /// Gives each claim its index among the shipped
    /// next-row claims, `None` where its unit ships none.
    pub fn next_slots(&self) -> &[Option<usize>] {
        &self.next_slots
    }

    /// Lists the polynomial and plan block that commit each unit, noise
    /// not counted; `None` for a whole unit bound to its column's planes.
    pub fn unit_blocks(&self) -> Vec<Option<(PolyKind, usize)>> {
        self.places
            .iter()
            .map(|place| match *place {
                Place::Trace(block) => Some((PolyKind::Trace, block)),
                Place::Helper(slot) => Some((PolyKind::Helper, slot)),
                Place::Fixed(slot) => Some((PolyKind::Fixed, slot)),
                Place::Bound => None,
            })
            .collect()
    }

    /// Sums the bytes of one row, its columns at code field width plus `h` planes.
    pub fn row_bytes(&self) -> usize {
        let trace: usize = self.phys_rs.iter().map(|ct| ct.byte_size()).sum();

        trace + self.h_cols * ColumnType::B128.byte_size()
    }

    /// Counts the plan blocks of the table's trace polynomials.
    pub fn trace_blocks(&self) -> usize {
        self.blocks.len()
    }

    /// Counts the blocks of the table's fixed polynomial:
    /// its pinned columns, then its rank clocks.
    pub fn fixed_blocks(&self) -> usize {
        self.fixed.columns.len() + self.fixed.clocks
    }

    /// Lists the physical columns the fixed polynomial holds.
    pub fn fixed_columns(&self) -> &[usize] {
        &self.fixed.columns
    }

    /// Lists each trace block's columns, each with the bit its cells start at.
    pub fn blocks(&self) -> &[Vec<(usize, usize)>] {
        &self.blocks
    }

    /// Lists the plane bindings in claim indices.
    pub fn binding_claims(&self) -> Vec<ClaimBinding> {
        self.bindings
            .iter()
            .map(|b| ClaimBinding {
                whole: self.units[b.unit].claims[0],
                first: self.units[b.ring].claims[b.first],
                width: b.width,
            })
            .collect()
    }

    /// Counts the binding rows, two where the whole read ships its next-row claim.
    pub fn binding_rows(&self) -> usize {
        self.bindings
            .iter()
            .map(|b| 1 + usize::from(self.next_slots[self.units[b.unit].claims[0]].is_some()))
            .sum()
    }

    /// Finds the first rank clock's claim, the clocks
    /// following it in turn; `None` without clocks.
    pub fn first_clock_claim(&self) -> Option<usize> {
        let h_first = self.num_claims - self.h_cols - self.h_blinds;

        (self.fixed.clocks > 0).then(|| h_first - self.fixed.clocks)
    }

    /// Tests whether the fixed polynomial commits `claim`.
    pub fn fixed_claim(&self, claim: usize) -> bool {
        self.fixed_claims.get(claim).copied().unwrap_or(false)
    }

    fn build(
        layout: &[ColumnType],
        entries: Option<&[ExpansionEntry]>,
        num_blind: usize,
        num_h: usize,
        next_read: &[bool],
        pack: bool,
        fixed: FixedBlocks,
    ) -> Result<Self, Error> {
        let num_data = layout.len();

        let mut ops = Vec::new();
        unit_ops(layout, entries, |op| ops.push(op))?;

        let mut rings = vec![0usize; num_data];
        let mut reads = vec![0usize; num_data];

        for op in &ops {
            match *op {
                UnitOp::Ring(p, _) => rings[p] += 1,
                UnitOp::Whole(p) => reads[p] += 1,
            }
        }

        let mut fixed_slot = vec![None; num_data];
        for (slot, &p) in fixed.columns.iter().enumerate() {
            let ascending = slot == 0 || fixed.columns[slot - 1] < p;

            if p >= num_data || !ascending {
                return Err(Error::Protocol {
                    protocol: "ring_switch_plan",
                    message: "fixed columns outside the layout or out of ascending order",
                });
            }

            fixed_slot[p] = Some(slot);
        }

        let expands = rings.iter().any(|&n| n > 0);
        let ring_blind = expands && num_blind > 0;
        let blind_cols = num_blind + usize::from(ring_blind);
        let num_phys = num_data + blind_cols;

        let mut b = UnitBuilder {
            units: Vec::new(),
            homes: Vec::new(),
            whole_of: vec![Vec::new(); num_data],
            slots: vec![None; num_phys],
            open: None,
            open_fields: [None; 8],
            claim: 0,
        };

        for op in ops {
            match op {
                UnitOp::Ring(p, width) => b.planes(p, width, pack && rings[p] <= 1),
                UnitOp::Whole(p) if rings[p] > 0 || layout[p] == ColumnType::B128 => b.whole(p),
                UnitOp::Whole(p) => b.member(p, layout[p], pack && reads[p] == 1),
            }
        }

        for home in &mut b.homes {
            if let Home::Column(p) = *home
                && let Some(slot) = fixed_slot[p]
            {
                *home = Home::Fixed(slot);
            }
        }

        if next_read.len() != b.claim {
            return Err(Error::Protocol {
                protocol: "ring_switch_plan",
                message: "next-row reads do not cover the virtual columns",
            });
        }

        for k in 0..num_blind {
            b.push(ColumnType::B128, 1, Home::Column(num_data + k));
        }

        // A uniform L-valued unit
        if ring_blind {
            b.push(
                ColumnType::Bit,
                RING_BLIND_BITS,
                Home::Column(num_data + num_blind),
            );
        }

        for k in 0..fixed.clocks {
            b.push(ColumnType::B128, 1, Home::Fixed(fixed.columns.len() + k));
        }

        let h_blinds = match num_h > 0 {
            true => num_blind,
            false => 0,
        };

        for k in 0..num_h {
            b.push(ColumnType::B128, 1, Home::Helper(h_blinds + k));
        }

        for j in 0..h_blinds {
            b.push(ColumnType::B128, 1, Home::Helper(j));
        }

        let unbound = b.units.iter().zip(&b.homes).any(|(unit, home)| {
            matches!(*home, Home::Column(p) if p < num_data
                && unit.field == ColumnType::B128
                && rings[p] == 0
                && layout[p] != ColumnType::B128)
        });

        if unbound {
            return Err(Error::Protocol {
                protocol: "ring_switch_plan",
                message: "narrow column is read whole outside a unit over its field",
            });
        }

        let mut block_of = vec![0usize; num_phys];
        let mut blocks: Vec<Vec<(usize, usize)>> = Vec::new();
        let mut unit_block = vec![None; b.units.len()];

        for p in (num_data..num_phys).chain(0..num_data) {
            if fixed_slot.get(p).is_some_and(Option::is_some) {
                continue;
            }

            let (block, first) = match b.slots[p] {
                Some((unit, first, _)) => (*unit_block[unit].get_or_insert(blocks.len()), first),
                None => (blocks.len(), 0),
            };

            if block == blocks.len() {
                blocks.push(Vec::new());
            }

            blocks[block].push((p, first));

            block_of[p] = block;
        }

        let mut bindings = Vec::new();
        for p in (0..num_data).filter(|&p| fixed_slot[p].is_none()) {
            if let (Some((ring, first, width)), true) = (b.slots[p], blocks[block_of[p]].len() > 1)
            {
                for &unit in &b.whole_of[p] {
                    bindings.push(PlaneBinding {
                        unit,
                        ring,
                        first,
                        width,
                    });
                }
            }
        }

        let mut next: Vec<bool> = b
            .units
            .iter()
            .zip(&b.homes)
            .map(|(unit, home)| match *home {
                Home::Column(p) if p < num_data => unit.claims.iter().any(|&c| next_read[c]),
                Home::Fixed(_) => unit.claims.iter().any(|&c| next_read.get(c) == Some(&true)),
                _ => true,
            })
            .collect();

        // A bound whole read binds its next-row claims through its planes
        for binding in &bindings {
            if next[binding.unit] {
                next[binding.ring] = true;
            }
        }

        let mut next_slots = vec![None; b.claim];
        for (unit, next) in b.units.iter_mut().zip(next) {
            unit.next = next;

            if next {
                for &c in &unit.claims {
                    next_slots[c] = Some(0);
                }
            }
        }

        let mut num_next = 0;
        for slot in next_slots.iter_mut().flatten() {
            *slot = num_next;
            num_next += 1;
        }

        let places = b
            .units
            .iter()
            .zip(&b.homes)
            .map(|(unit, home)| match *home {
                Home::Helper(slot) => Place::Helper(slot),
                Home::Fixed(slot) => Place::Fixed(slot),
                Home::Column(p) => {
                    match unit.field == ColumnType::B128 && blocks[block_of[p]].len() > 1 {
                        true => Place::Bound,
                        false => Place::Trace(block_of[p]),
                    }
                }
            })
            .collect();

        let mut fixed_claims = vec![false; b.claim];
        for (unit, home) in b.units.iter().zip(&b.homes) {
            if matches!(home, Home::Fixed(_)) {
                for &c in &unit.claims {
                    fixed_claims[c] = true;
                }
            }
        }

        let phys_rs = layout
            .iter()
            .map(|ct| ct.rs_field())
            .chain(repeat_n(ColumnType::B128, blind_cols))
            .collect();

        Ok(Self {
            num_units: b.units.len(),
            units: b.units,
            phys_rs,
            blind_cols,
            h_cols: num_h,
            h_blinds,
            layout: layout.to_vec(),
            entries: entries.map(<[ExpansionEntry]>::to_vec),
            next_read: next_read.to_vec(),
            next_slots,
            num_next,
            num_blind,
            num_claims: b.claim,
            expands,
            fixed,
            fixed_claims,
            places,
            blocks,
            bindings,
        })
    }
}

/// `φ_K` per subfield `K` that [`ring_target`] reads,
/// tabulated on first use and indexed by the claims'
/// raw bits: variable-time, for public claims only.
pub struct RingMaps<'a, F> {
    r_mix: &'a [F],
    fields: Vec<(ColumnType, LinearMap<F, F>)>,
    basis: Vec<Flat<F>>,
}

impl<'a, F: TowerField + HardwareField + From<u128>> RingMaps<'a, F> {
    /// Starts the maps at the mixing challenges `r''`, with no field tabulated.
    pub fn new(r_mix: &'a [F]) -> Self {
        Self {
            r_mix,
            fields: Vec::new(),
            basis: (0..BITS)
                .map(|v| F::from(1u128 << v).to_hardware())
                .collect(),
        }
    }

    fn tabulate(&mut self, plan: &RingSwitchPlan) -> Result<(), Error> {
        let zero = Flat::from_raw(F::ZERO);
        for unit in &plan.units {
            if unit.field == ColumnType::B128
                || self.fields.iter().any(|(field, _)| *field == unit.field)
            {
                continue;
            }

            let coeffs: Vec<Flat<F>> = field_coeffs(unit.field, self.r_mix)
                .iter()
                .map(|m| m.to_hardware())
                .collect();

            let map = LinearMap::new(|x: Flat<F>| {
                let mut tower = [0u8; MAX_BYTES];
                let mut acc = zero;

                x.to_tower()
                    .serialize(&mut tower[..F::BITS / 8])
                    .map_err(|()| width_error())?;

                for (u, &m) in coeffs.iter().enumerate() {
                    if (tower[u / 8] >> (u % 8)) & 1 == 1 {
                        acc += m;
                    }
                }

                Ok(acc)
            })?;

            self.fields.push((unit.field, map));
        }

        Ok(())
    }
}

struct UnitBuilder {
    units: Vec<Unit>,
    homes: Vec<Home>,
    whole_of: Vec<Vec<usize>>,
    slots: Vec<Option<(usize, usize, usize)>>,
    open: Option<usize>,
    open_fields: [Option<usize>; 8],
    claim: usize,
}

impl UnitBuilder {
    fn push(&mut self, field: ColumnType, claims: usize, home: Home) -> usize {
        self.homes.push(home);
        self.units.push(Unit {
            field,
            claims: (self.claim..self.claim + claims).collect(),
            next: true,
        });

        self.claim += claims;

        self.units.len() - 1
    }

    fn planes(&mut self, p: usize, width: usize, packable: bool) {
        let unit = match self.open {
            Some(u)
                if packable
                    && self.units[u].claims.len().is_multiple_of(width)
                    && self.units[u].claims.len() + width <= BITS =>
            {
                u
            }
            _ => self.push(ColumnType::Bit, 0, Home::Column(p)),
        };

        let first = self.units[unit].claims.len();

        self.units[unit]
            .claims
            .extend(self.claim..self.claim + width);

        self.claim += width;

        self.open = match packable {
            true => {
                self.slots[p] = Some((unit, first, width));

                Some(unit)
            }
            false => None,
        };
    }

    fn whole(&mut self, p: usize) {
        self.open = None;

        let unit = self.push(ColumnType::B128, 1, Home::Column(p));

        self.whole_of[p].push(unit);
    }

    fn member(&mut self, p: usize, field: ColumnType, packable: bool) {
        self.open = None;

        let width = field_bits(field);
        let slot = width.trailing_zeros() as usize;

        let unit = match self.open_fields[slot] {
            Some(u) if packable && (self.units[u].claims.len() + 1) * width <= BITS => u,
            _ => self.push(field, 0, Home::Column(p)),
        };

        let first = self.units[unit].claims.len() * width;

        self.units[unit].claims.push(self.claim);

        self.claim += 1;

        if packable {
            self.slots[p] = Some((unit, first, width));
            self.open_fields[slot] = Some(unit);
        }
    }
}

fn expand_bit_width(storage: ColumnType) -> Result<usize, Error> {
    match storage {
        ColumnType::B8 => Ok(8),
        ColumnType::B16 => Ok(16),
        ColumnType::B32 => Ok(32),
        ColumnType::B64 => Ok(64),
        _ => Err(Error::Protocol {
            protocol: "virtual_expand",
            message: "ExpandBits requires B8/B16/B32/B64",
        }),
    }
}

/// Tower-basis bit extraction from LE bytes.
fn parse_tower_bit(storage: ColumnType, bytes: &[u8], bit_idx: usize) -> u8 {
    match storage {
        ColumnType::B8 => Flat::from_raw(Block8(bytes[0])).tower_bit(bit_idx),
        ColumnType::B16 => {
            let mut arr = [0u8; 2];
            arr.copy_from_slice(bytes);

            Flat::from_raw(Block16(u16::from_le_bytes(arr))).tower_bit(bit_idx)
        }
        ColumnType::B32 => {
            let mut arr = [0u8; 4];
            arr.copy_from_slice(bytes);

            Flat::from_raw(Block32(u32::from_le_bytes(arr))).tower_bit(bit_idx)
        }
        ColumnType::B64 => {
            let mut arr = [0u8; 8];
            arr.copy_from_slice(bytes);

            Flat::from_raw(Block64(u64::from_le_bytes(arr))).tower_bit(bit_idx)
        }
        _ => unreachable!(),
    }
}

fn expand_packed_bit<F: TraceCompatibleField>(
    col: &'_ TraceColumn,
    storage: ColumnType,
    bit_idx: usize,
) -> Result<PolyVariant<'_, F>, Error> {
    match storage {
        ColumnType::B8 => {
            let data = col.as_b8_slice().ok_or(Error::Protocol {
                protocol: "virtual_expand",
                message: "ExpandBits B8: column type mismatch",
            })?;

            Ok(PolyVariant::PackedBitB8 { data, bit_idx })
        }
        ColumnType::B16 => {
            let data = col.as_b16_slice().ok_or(Error::Protocol {
                protocol: "virtual_expand",
                message: "ExpandBits B16: column type mismatch",
            })?;

            Ok(PolyVariant::PackedBitB16 { data, bit_idx })
        }
        ColumnType::B32 => {
            let data = col.as_b32_slice().ok_or(Error::Protocol {
                protocol: "virtual_expand",
                message: "ExpandBits B32: column type mismatch",
            })?;

            Ok(PolyVariant::PackedBitB32 { data, bit_idx })
        }
        ColumnType::B64 => {
            let data = col.as_b64_slice().ok_or(Error::Protocol {
                protocol: "virtual_expand",
                message: "ExpandBits B64: column type mismatch",
            })?;

            Ok(PolyVariant::PackedBitB64 { data, bit_idx })
        }
        _ => unreachable!(),
    }
}

fn expand_pass_through<F: TraceCompatibleField>(
    col: &TraceColumn,
    storage: ColumnType,
) -> Result<PolyVariant<'_, F>, Error> {
    match storage {
        ColumnType::Bit => {
            let data = col.as_bit_slice().ok_or(Error::Protocol {
                protocol: "virtual_expand",
                message: "PassThrough Bit: column type mismatch",
            })?;

            Ok(PolyVariant::BitSlice(data))
        }
        ColumnType::B8 => {
            let data = col.as_b8_slice().ok_or(Error::Protocol {
                protocol: "virtual_expand",
                message: "PassThrough B8: column type mismatch",
            })?;

            Ok(PolyVariant::B8Slice(data))
        }
        ColumnType::B16 => {
            let data = col.as_b16_slice().ok_or(Error::Protocol {
                protocol: "virtual_expand",
                message: "PassThrough B16: column type mismatch",
            })?;

            Ok(PolyVariant::B16Slice(data))
        }
        ColumnType::B32 => {
            let data = col.as_b32_slice().ok_or(Error::Protocol {
                protocol: "virtual_expand",
                message: "PassThrough B32: column type mismatch",
            })?;

            Ok(PolyVariant::B32Slice(data))
        }
        ColumnType::B64 => {
            let data = col.as_b64_slice().ok_or(Error::Protocol {
                protocol: "virtual_expand",
                message: "PassThrough B64: column type mismatch",
            })?;

            Ok(PolyVariant::B64Slice(data))
        }
        ColumnType::B128 => {
            let data = col.as_b128_slice().ok_or(Error::Protocol {
                protocol: "virtual_expand",
                message: "PassThrough B128: column type mismatch",
            })?;

            Ok(PolyVariant::B128Slice(data))
        }
    }
}

/// Tabulates `eq(r, x)` over the hypercube, `r[0]` on the lowest index bit.
pub fn eq_tensor_b<F: TowerField>(r: &[F]) -> Vec<F> {
    let mut t = vec![F::ONE];
    for &ri in r {
        let len = t.len();
        let mut nt = Vec::with_capacity(len * 2);

        for &v in &t {
            nt.push(v * (F::ONE + ri));
        }

        for &v in &t {
            nt.push(v * ri);
        }

        t = nt;
    }

    t
}

/// Computes the `m_u` with `φ_K(x) = Σ_u m_u·bit_u(x)` over the
/// tower bits, `K` the field of `field`: `eq(r'', ⌊u/w⌋)·π_{u mod w}`
/// on the first `log2(F::BITS/w)` coordinates of `r''`.
pub fn field_coeffs<F: TowerField + From<u128>>(field: ColumnType, r_mix: &[F]) -> Vec<F> {
    let width = field_bits(field);
    let eq = eq_tensor_b(&r_mix[..mix_vars::<F>(field)]);

    (0..F::BITS)
        .map(|u| eq[u / width] * F::from(1u128 << (u % width)))
        .collect()
}

/// Reconstructs the sumcheck's initial claim from the claimed
/// virtual evals, in the tower basis: under its layout weight
/// `a` a unit over `K` adds `a·Σ_m π_{m·w}·φ_K(c_m)`.
pub fn ring_target<F: TowerField + HardwareField + From<u128>>(
    plan: &RingSwitchPlan,
    weights: &UnitWeights<F>,
    claims: &[Flat<F>],
    maps: &mut RingMaps<'_, F>,
) -> Result<F, Error> {
    maps.tabulate(plan)?;

    let zero = Flat::from_raw(F::ZERO);

    let half = plan.total_claims();
    let slots = plan.next_slots();

    let mut target = zero;
    for (unit, &unit_weight) in plan.units.iter().zip(&weights.units) {
        let width = field_bits(unit.field);
        let map = maps
            .fields
            .iter()
            .find(|(field, _)| *field == unit.field)
            .map(|(_, map)| map);

        let image = |claim: Flat<F>| match map {
            Some(map) => map.apply(claim),
            None => Ok(claim),
        };

        let mut value = zero;
        let mut next = zero;

        for (m, &c) in unit.claims.iter().enumerate() {
            let basis = maps.basis[m * width];

            value += basis * image(claims[c])?;

            if let Some(slot) = slots[c] {
                next += basis * image(claims[half + slot])?;
            }
        }

        target += unit_weight * (value + weights.shift * next);
    }

    Ok(target.to_tower())
}

/// Computes per claim `(field, a_c)` with `ring_target = Σ_c a_c·φ_K(c_c)`,
/// `K` the field of the claim's unit, `φ` the identity on GF(2^128).
pub fn claim_weights<F: TowerField + HardwareField + From<u128>>(
    plan: &RingSwitchPlan,
    unit_weights: &UnitWeights<F>,
) -> Vec<(ColumnType, Flat<F>)> {
    let basis: Vec<Flat<F>> = (0..BITS)
        .map(|v| F::from(1u128 << v).to_hardware())
        .collect();

    let half = plan.total_claims();
    let slots = plan.next_slots();

    let zero = (ColumnType::B128, Flat::from_raw(F::ZERO));

    let mut weights = vec![zero; half + plan.next_claims()];
    for (unit, &unit_weight) in plan.units.iter().zip(&unit_weights.units) {
        let width = field_bits(unit.field);
        let next_weight = unit_weight * unit_weights.shift;

        for (m, &c) in unit.claims.iter().enumerate() {
            let basis = basis[m * width];

            weights[c] = (unit.field, unit_weight * basis);

            if let Some(slot) = slots[c] {
                weights[half + slot] = (unit.field, next_weight * basis);
            }
        }
    }

    weights
}

/// Gives the bit width of the field the column type names, 1 for `Bit`.
pub fn field_bits(field: ColumnType) -> usize {
    match field {
        ColumnType::Bit => 1,
        ColumnType::B8 => 8,
        ColumnType::B16 => 16,
        ColumnType::B32 => 32,
        ColumnType::B64 => 64,
        ColumnType::B128 => BITS,
    }
}

fn unit_ops(
    layout: &[ColumnType],
    entries: Option<&[ExpansionEntry]>,
    mut op: impl FnMut(UnitOp),
) -> Result<(), Error> {
    let num_phys = layout.len();

    let Some(entries) = entries else {
        (0..num_phys).map(UnitOp::Whole).for_each(op);
        return Ok(());
    };

    let covers = |start: usize, count: usize, storage: ColumnType| -> Result<Range<usize>, Error> {
        let end = start
            .checked_add(count)
            .filter(|&end| end <= num_phys)
            .ok_or(Error::Protocol {
                protocol: "ring_switch_plan",
                message: "expansion entry exceeds the physical column layout",
            })?;

        if layout[start..end].iter().any(|&ct| ct != storage) {
            return Err(Error::Protocol {
                protocol: "ring_switch_plan",
                message: "expansion entry storage differs from the column layout",
            });
        }

        Ok(start..end)
    };

    let mut running = 0usize;
    for e in entries {
        match *e {
            ExpansionEntry::ExpandBits { count, storage } => {
                let bits = expand_bit_width(storage)?;
                let cols = covers(running, count, storage)?;

                running = cols.end;

                cols.map(|p| UnitOp::Ring(p, bits)).for_each(&mut op);
            }
            ExpansionEntry::PassThrough { count, storage } => {
                let cols = covers(running, count, storage)?;

                running = cols.end;

                cols.map(UnitOp::Whole).for_each(&mut op);
            }
            ExpansionEntry::ControlBits { count } => {
                let cols = covers(running, count, ColumnType::Bit)?;

                running = cols.end;

                cols.map(UnitOp::Whole).for_each(&mut op);
            }
            ExpansionEntry::ReusePassThrough {
                phy_col_start,
                count,
                storage,
            } => {
                covers(phy_col_start, count, storage)?
                    .map(UnitOp::Whole)
                    .for_each(&mut op);
            }
            ExpansionEntry::ReuseExpandBits {
                phy_col_start,
                count,
                storage,
            } => {
                let bits = expand_bit_width(storage)?;
                let cols = covers(phy_col_start, count, storage)?;

                cols.map(|p| UnitOp::Ring(p, bits)).for_each(&mut op);
            }
        }
    }

    if running != num_phys {
        return Err(Error::Protocol {
            protocol: "ring_switch_plan",
            message: "expansion entries do not cover the physical column layout",
        });
    }

    Ok(())
}

fn mix_vars<F: TowerField>(field: ColumnType) -> usize {
    (F::BITS / field_bits(field)).trailing_zeros() as usize
}

#[cfg(test)]
mod tests {
    use super::*;
    use hekate_core::trace::TraceBuilder;
    use hekate_math::{Block128, Block256, TowerField};

    struct Listed {
        expander: VirtualExpander,
        fresh: Vec<(Range<usize>, usize, ColumnType)>,
        reads: Vec<ColumnRead>,
    }

    impl Listed {
        fn new() -> Self {
            Self {
                expander: VirtualExpander::new(),
                fresh: Vec::new(),
                reads: Vec::new(),
            }
        }

        fn fresh(mut self, kind: EntryKind) -> Self {
            let (start, bytes) = self.next();

            self.fresh
                .push((start..start + kind.count(), bytes, kind.storage()));

            self.list(start, kind);

            self.expander = match kind {
                EntryKind::ExpandBits { count, storage } => {
                    self.expander.expand_bits(count, storage)
                }
                EntryKind::PassThrough { count, storage } => {
                    self.expander.pass_through(count, storage)
                }
                EntryKind::ControlBits { count } => self.expander.control_bits(count),
            };

            self
        }

        fn reuse(mut self, start: usize, kind: EntryKind) -> Self {
            self.list(start, kind);

            self.expander = match kind {
                EntryKind::ExpandBits { count, .. } => {
                    self.expander.reuse_expand_bits(start, count)
                }
                EntryKind::PassThrough { count, .. } | EntryKind::ControlBits { count } => {
                    self.expander.reuse_pass_through(start, count)
                }
            };

            self
        }

        fn append(mut self, other: &Listed) -> Self {
            let (columns, bytes) = self.next();

            self.fresh
                .extend(other.fresh.iter().map(|(cols, at, storage)| {
                    (
                        cols.start + columns..cols.end + columns,
                        at + bytes,
                        *storage,
                    )
                }));

            self.reads
                .extend(other.reads.iter().map(|read| match *read {
                    ColumnRead::Whole(column) => ColumnRead::Whole(column + columns),
                    ColumnRead::Plane {
                        column,
                        bit,
                        planes,
                    } => ColumnRead::Plane {
                        column: column + columns,
                        bit,
                        planes,
                    },
                }));

            self.expander = self.expander.append(&other.expander);

            self
        }

        fn next(&self) -> (usize, usize) {
            self.fresh.last().map_or((0, 0), |(cols, bytes, storage)| {
                (cols.end, bytes + cols.len() * storage.byte_size())
            })
        }

        fn list(&mut self, start: usize, kind: EntryKind) {
            for column in start..start + kind.count() {
                match kind {
                    EntryKind::ExpandBits { storage, .. } => {
                        let planes = field_bits(storage);

                        self.reads.extend((0..planes).map(|bit| ColumnRead::Plane {
                            column,
                            bit,
                            planes,
                        }));
                    }
                    EntryKind::PassThrough { .. } | EntryKind::ControlBits { .. } => {
                        self.reads.push(ColumnRead::Whole(column));
                    }
                }
            }
        }

        fn source(&self, start: usize, end: usize) -> Option<(usize, ColumnType)> {
            self.fresh
                .iter()
                .find(|(cols, _, _)| cols.start <= start && end <= cols.end)
                .map(|(cols, bytes, storage)| {
                    (bytes + (start - cols.start) * storage.byte_size(), *storage)
                })
        }
    }

    fn keccak_expander() -> VirtualExpander {
        VirtualExpander::new()
            .expand_bits(25, ColumnType::B64)
            .expand_bits(1, ColumnType::B64)
            .reuse_pass_through(0, 25)
            .control_bits(2)
            .build()
            .unwrap()
    }

    fn keccak_physical_layout() -> Vec<ColumnType> {
        let mut layout = vec![ColumnType::B64; 26];
        layout.extend(repeat_n(ColumnType::Bit, 2));

        layout
    }

    fn xorshift(seed: u128) -> impl FnMut() -> Block128 {
        let mut state = seed;
        move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;

            Block128(state)
        }
    }

    /// `Σ_m π_{m·w}·φ_K(c_m)` for one unit over `field`.
    fn unit_batch(field: ColumnType, claims: &[Block128], r_mix: &[Block128]) -> Block128 {
        let width = field_bits(field);

        let mut acc = Block128::ZERO;
        for (j, &m) in eq_tensor_b(&r_mix[..mix_vars::<Block128>(field)])
            .iter()
            .enumerate()
        {
            let mut shat = 0u128;
            for (k, c) in claims.iter().enumerate() {
                shat |= chunk(c.0, j, width) << (k * width);
            }

            acc += m * Block128(shat);
        }

        acc
    }

    /// [`ring_target`] in the tower basis, each unit's
    /// claim chunks transposed by [`unit_batch`].
    fn ring_target_transposed<F>(
        plan: &RingSwitchPlan,
        weights: &UnitWeights<Block128>,
        claims: &[Flat<F>],
        r_mix: &[Block128],
    ) -> Block128
    where
        F: HardwareField + Into<Block128>,
    {
        let half = plan.total_claims();
        let slots = plan.next_slots();

        let tower = |c: usize| -> Block128 { claims[c].to_tower().into() };

        let mut values: Vec<Block128> = Vec::with_capacity(BITS);
        let mut target = Block128::ZERO;

        for (unit, unit_weight) in plan.units.iter().zip(&weights.units) {
            values.clear();
            values.extend(unit.claims.iter().map(|&c| tower(c)));

            let mut batch = unit_batch(unit.field, &values, r_mix);

            if unit.next {
                values.clear();
                values.extend(unit.claims.iter().map(|&c| tower(half + slots[c].unwrap())));

                batch += weights.shift.to_tower() * unit_batch(unit.field, &values, r_mix);
            }

            target += unit_weight.to_tower() * batch;
        }

        target
    }

    fn chunk(x: u128, j: usize, width: usize) -> u128 {
        match width {
            BITS => x,
            _ => (x >> (j * width)) & ((1u128 << width) - 1),
        }
    }

    fn subfield_batch_binds<F: TowerField + From<u128>>(
        next: &mut impl FnMut() -> Block128,
        element: impl Fn(Block128, Block128) -> F,
        bit: impl Fn(F, usize) -> bool,
    ) {
        let rows = 8;
        let r_mix: Vec<F> = (0..mix_vars::<F>(ColumnType::Bit))
            .map(|_| element(next(), next()))
            .collect();

        let pi = |index: usize| F::from(1u128 << index);

        for field in [
            ColumnType::Bit,
            ColumnType::B8,
            ColumnType::B16,
            ColumnType::B32,
            ColumnType::B64,
        ] {
            let width = field_bits(field);
            let mask = (1u128 << width) - 1;
            let members = BITS / width - 1;
            let coeffs = field_coeffs(field, &r_mix);

            let phi = |x: F| {
                coeffs
                    .iter()
                    .enumerate()
                    .filter(|&(u, _)| bit(x, u))
                    .fold(F::ZERO, |acc, (_, &m)| acc + m)
            };

            let weights: Vec<F> = (0..rows).map(|_| element(next(), next())).collect();
            let columns: Vec<Vec<F>> = (0..members)
                .map(|_| (0..rows).map(|_| F::from(next().0 & mask)).collect())
                .collect();

            let block: Vec<F> = (0..rows)
                .map(|x| {
                    columns
                        .iter()
                        .enumerate()
                        .fold(F::ZERO, |acc, (m, column)| acc + pi(m * width) * column[x])
                })
                .collect();

            let target = columns
                .iter()
                .enumerate()
                .fold(F::ZERO, |acc, (m, column)| {
                    let claim = weights
                        .iter()
                        .zip(column)
                        .fold(F::ZERO, |acc, (&w, &c)| acc + w * c);

                    acc + pi(m * width) * phi(claim)
                });

            let batched = |block: &[F]| {
                weights
                    .iter()
                    .zip(block)
                    .fold(F::ZERO, |acc, (&w, &f)| acc + phi(w) * f)
            };

            assert_eq!(batched(&block), target, "{field:?}, {} bits", F::BITS);

            let padded: Vec<F> = block
                .iter()
                .map(|&f| f + pi(members * width) * F::from((next().0 & mask) | 1))
                .collect();

            assert_ne!(
                batched(&padded),
                target,
                "{field:?} padded, {} bits",
                F::BITS
            );
        }
    }

    fn listings() -> [Listed; 2] {
        let pass = |count, storage| EntryKind::PassThrough { count, storage };
        let expand = |count, storage| EntryKind::ExpandBits { count, storage };
        let bits = |count| EntryKind::ControlBits { count };

        // Zero-count entries before and between 2 B16, 3 Bit and 2 B64
        // columns, then each reuse kind, one of no columns past the last.
        let listed = || {
            Listed::new()
                .fresh(pass(0, ColumnType::B32))
                .fresh(expand(2, ColumnType::B16))
                .fresh(bits(3))
                .fresh(pass(0, ColumnType::B64))
                .fresh(pass(2, ColumnType::B64))
                .reuse(0, pass(2, ColumnType::B16))
                .reuse(6, expand(1, ColumnType::B64))
                .reuse(7, pass(0, ColumnType::B64))
                .reuse(3, pass(2, ColumnType::Bit))
                .fresh(expand(1, ColumnType::B8))
                .reuse(7, expand(1, ColumnType::B8))
        };

        let joined = Listed::new()
            .fresh(bits(2))
            .reuse(1, pass(1, ColumnType::Bit))
            .append(&listed());

        [listed(), joined]
    }

    #[test]
    fn ram_layout() {
        let e = VirtualExpander::new()
            .expand_bits(2, ColumnType::B32)
            .pass_through(13, ColumnType::B32)
            .pass_through(1, ColumnType::B128)
            .control_bits(4)
            .build()
            .unwrap();

        assert_eq!(e.num_virtual_columns(), 82);
        assert_eq!(e.num_physical_columns(), 20);
        assert_eq!(e.physical_row_bytes(), 80);

        let layout = e.virtual_layout();

        assert_eq!(layout.len(), 82);
        assert!(layout[..64].iter().all(|&t| t == ColumnType::Bit));
        assert!(layout[64..77].iter().all(|&t| t == ColumnType::B32));
        assert_eq!(layout[77], ColumnType::B128);
        assert!(layout[78..82].iter().all(|&t| t == ColumnType::Bit));
    }

    #[test]
    fn keccak_layout() {
        let e = VirtualExpander::new()
            .expand_bits(25, ColumnType::B64)
            .expand_bits(1, ColumnType::B64)
            .reuse_pass_through(0, 25)
            .control_bits(2)
            .build()
            .unwrap();

        assert_eq!(e.num_virtual_columns(), 1691);
        assert_eq!(e.num_physical_columns(), 28);
        assert_eq!(e.physical_row_bytes(), 210);

        let layout = e.virtual_layout();

        assert_eq!(layout.len(), 1691);
        assert!(layout[..1600].iter().all(|&t| t == ColumnType::Bit));
        assert!(layout[1600..1664].iter().all(|&t| t == ColumnType::Bit));
        assert!(layout[1664..1689].iter().all(|&t| t == ColumnType::B64));
        assert!(layout[1689..1691].iter().all(|&t| t == ColumnType::Bit));
    }

    #[test]
    fn ring_switch_plan_rejects_uncovered_columns() {
        let expander = keccak_expander();
        let entries = expander.expansion_entries();
        let reads = vec![true; expander.num_virtual_columns()];

        let mut layout = keccak_physical_layout();

        assert_eq!(expander.num_physical_columns(), layout.len());
        assert!(RingSwitchPlan::new(&layout, Some(&entries), 0, 0, &reads).is_ok());

        layout.push(ColumnType::B64);

        assert!(RingSwitchPlan::new(&layout, Some(&entries), 0, 0, &reads).is_err());
    }

    #[test]
    fn ring_switch_plan_folds_every_committed_column() {
        let expander = keccak_expander();
        let entries = expander.expansion_entries();
        let reads = vec![true; expander.num_virtual_columns()];
        let layout = keccak_physical_layout();

        let plan = RingSwitchPlan::new(&layout, Some(&entries), 2, 0, &reads).unwrap();
        let blocks = plan.unit_blocks();

        for p in 0..plan.phys_rs.len() {
            assert!(
                blocks.contains(&Some((PolyKind::Trace, p))),
                "committed column {p} enters no unit"
            );
        }
    }

    #[test]
    fn h_units_and_blinds_trail_ring_blind() {
        let layout = [ColumnType::B32, ColumnType::B64];
        let expander = VirtualExpander::new()
            .expand_bits(1, ColumnType::B32)
            .pass_through(1, ColumnType::B64)
            .build()
            .unwrap();

        let entries = expander.expansion_entries();
        let reads = vec![true; expander.num_virtual_columns()];

        let bare = RingSwitchPlan::new(&layout, Some(&entries), 1, 0, &reads).unwrap();
        let plan = RingSwitchPlan::new(&layout, Some(&entries), 1, 2, &reads).unwrap();
        let tail = plan.num_units - 3;

        assert_eq!((plan.h_cols, plan.h_blinds), (2, 1));
        assert_eq!((bare.h_cols, bare.h_blinds), (0, 0));
        assert_eq!(plan.phys_rs, bare.phys_rs);
        assert_eq!(plan.total_claims(), bare.total_claims() + 2 + 1);
        assert!(
            plan.units[tail..]
                .iter()
                .all(|u| u.field == ColumnType::B128 && u.claims.len() == 1)
        );
        assert_eq!(plan.units[tail - 1].field, ColumnType::Bit);
        assert_eq!(plan.units[tail - 1].claims.len(), RING_BLIND_BITS);
        assert_eq!(plan.row_bytes(), bare.row_bytes() + 32);

        let n = plan.phys_rs.len();
        let blocks = plan.unit_blocks();

        assert_eq!(
            &blocks[tail..],
            &[
                Some((PolyKind::Helper, 1)),
                Some((PolyKind::Helper, 2)),
                Some((PolyKind::Helper, 0))
            ]
        );
        assert_eq!(blocks[tail - 1], Some((PolyKind::Trace, 1)));
        assert!(
            blocks[..tail]
                .iter()
                .all(|b| matches!(b, Some((PolyKind::Trace, block)) if (0..n).contains(block)))
        );
    }

    #[test]
    fn blinded_ring_plan_ends_in_ring_blind_unit() {
        let expander = keccak_expander();
        let entries = expander.expansion_entries();
        let reads = vec![true; expander.num_virtual_columns()];
        let layout = keccak_physical_layout();

        let raw = RingSwitchPlan::new(&layout, Some(&entries), 0, 0, &reads).unwrap();
        let blinded = RingSwitchPlan::new(&layout, Some(&entries), 2, 0, &reads).unwrap();
        let whole_only =
            RingSwitchPlan::new(&[ColumnType::B32; 3], None, 2, 0, &[true; 3]).unwrap();

        assert_eq!(raw.blind_cols, 0);
        assert_eq!(raw.phys_rs.len(), layout.len());

        assert_eq!(blinded.blind_cols, 3);
        assert_eq!(blinded.whole_blinds(), 2);
        assert_eq!(blinded.phys_rs.len(), layout.len() + 3);
        assert_eq!(
            blinded.units.last().map(|u| (u.field, u.claims.len())),
            Some((ColumnType::Bit, RING_BLIND_BITS))
        );
        assert_eq!(
            blinded.total_claims(),
            raw.total_claims() + 2 + RING_BLIND_BITS
        );

        assert_eq!(whole_only.blind_cols, 2);
        assert_eq!(whole_only.whole_blinds(), 2);
        assert_eq!(
            whole_only.units.last().map(|u| (u.field, u.claims.len())),
            Some((ColumnType::B128, 1))
        );

        assert_eq!(
            blinded.unit_blocks().last(),
            Some(&Some((PolyKind::Trace, blinded.whole_blinds())))
        );
    }

    #[test]
    fn reuse_partial_range() {
        let e = VirtualExpander::new()
            .expand_bits(10, ColumnType::B32)
            .reuse_pass_through(3, 4)
            .build()
            .unwrap();

        assert_eq!(e.num_virtual_columns(), 324);
        assert_eq!(e.num_physical_columns(), 10);
        assert_eq!(e.physical_row_bytes(), 40);

        let layout = e.virtual_layout();

        assert_eq!(layout[320..324].len(), 4);
        assert!(layout[320..324].iter().all(|&t| t == ColumnType::B32));
    }

    #[test]
    fn reuse_exceeds_declared() {
        let result = VirtualExpander::new()
            .expand_bits(5, ColumnType::B32)
            .reuse_pass_through(3, 5)
            .build();

        assert!(result.is_err());
    }

    #[test]
    fn reuse_expand_bits_from_pass_through() {
        let e = VirtualExpander::new()
            .pass_through(4, ColumnType::B64)
            .reuse_expand_bits(0, 4)
            .build()
            .unwrap();

        assert_eq!(e.num_physical_columns(), 4);
        assert_eq!(e.physical_row_bytes(), 32);
        assert_eq!(e.num_virtual_columns(), 4 + 256);

        let layout = e.virtual_layout();

        assert!(layout[0..4].iter().all(|&t| t == ColumnType::B64));
        assert!(layout[4..260].iter().all(|&t| t == ColumnType::Bit));
    }

    #[test]
    fn reuse_expand_bits_exceeds_declared() {
        let result = VirtualExpander::new()
            .pass_through(4, ColumnType::B64)
            .reuse_expand_bits(2, 4)
            .build();

        assert!(result.is_err());
    }

    #[test]
    fn reuse_expand_bits_rejects_b128_source() {
        let result = VirtualExpander::new()
            .pass_through(1, ColumnType::B128)
            .reuse_expand_bits(0, 1)
            .build();

        assert!(result.is_err());
    }

    #[test]
    fn expand_rejects_bit() {
        let result = VirtualExpander::new()
            .expand_bits(1, ColumnType::Bit)
            .build();

        assert!(result.is_err());
    }

    #[test]
    fn expand_rejects_b128() {
        let result = VirtualExpander::new()
            .expand_bits(1, ColumnType::B128)
            .build();

        assert!(result.is_err());
    }

    #[test]
    fn empty_expander() {
        let e = VirtualExpander::new();
        assert_eq!(e.num_virtual_columns(), 0);
        assert_eq!(e.num_physical_columns(), 0);
        assert_eq!(e.physical_row_bytes(), 0);
        assert!(e.virtual_layout().is_empty());
    }

    #[test]
    fn parse_row_b32_roundtrip() {
        let expander = VirtualExpander::new()
            .expand_bits(1, ColumnType::B32)
            .pass_through(1, ColumnType::B32)
            .control_bits(1)
            .build()
            .unwrap();

        let val: u32 = 0xDEAD_BEEF;
        let pass_val: u32 = 0x1234_5678;

        let mut bytes = Vec::new();
        bytes.extend_from_slice(&val.to_le_bytes());
        bytes.extend_from_slice(&pass_val.to_le_bytes());
        bytes.push(1);

        let mut res: Vec<Flat<Block128>> = Vec::new();
        expander.parse_row(&bytes, &mut res).unwrap();

        assert_eq!(res.len(), 34);

        for (bit_idx, elem) in res.iter().enumerate().take(32) {
            let expected = Flat::from_raw(Block32(val)).tower_bit(bit_idx);
            let got = elem.tower_bit(0);
            assert_eq!(got, expected, "bit {bit_idx} mismatch");
        }

        let pass = res[32];
        assert_eq!(
            pass,
            <Block128 as hekate_math::FlatPromote<Block32>>::promote_flat(Flat::from_raw(Block32(
                pass_val
            )))
        );

        let ctrl = res[33].tower_bit(0);
        assert_eq!(ctrl, 1);
    }

    #[test]
    fn expand_variants_b32() {
        let expander = VirtualExpander::new()
            .expand_bits(1, ColumnType::B32)
            .pass_through(1, ColumnType::B32)
            .control_bits(1)
            .build()
            .unwrap();

        let layout = [ColumnType::B32, ColumnType::B32, ColumnType::Bit];
        let num_vars = 2;

        let mut tb = TraceBuilder::new(&layout, num_vars).unwrap();
        tb.set_b32(0, 0, Block32(0xAAAA_BBBB)).unwrap();
        tb.set_b32(1, 0, Block32(0x1111_2222)).unwrap();
        tb.set_bit(2, 0, Bit::ONE).unwrap();

        let trace = tb.build();

        let variants: Vec<PolyVariant<'_, Block128>> = expander.expand_variants(&trace, 0).unwrap();

        assert_eq!(variants.len(), 34);

        for (i, v) in variants.iter().enumerate().take(32) {
            assert!(matches!(v, PolyVariant::PackedBitB32 { bit_idx, .. } if *bit_idx == i));
        }

        assert!(matches!(variants[32], PolyVariant::B32Slice(_)));
        assert!(matches!(variants[33], PolyVariant::BitSlice(_)));
    }

    #[test]
    fn claim_weights_reproduce_ring_target() {
        let layout = [
            ColumnType::B32,
            ColumnType::B32,
            ColumnType::B64,
            ColumnType::Bit,
        ];

        let expander = VirtualExpander::new()
            .expand_bits(2, ColumnType::B32)
            .pass_through(1, ColumnType::B64)
            .control_bits(1)
            .build()
            .unwrap();

        let entries = expander.expansion_entries();
        let reads: Vec<bool> = (0..expander.num_virtual_columns())
            .map(|c| c % 4 == 1)
            .collect();

        let mut next = xorshift(0x9e37_79b9_7f4a_7c15_0123_4567_89ab_cdef);
        for num_h in [0, 2] {
            let plan = RingSwitchPlan::new(&layout, Some(&entries), 2, num_h, &reads).unwrap();

            let claims: Vec<Block128> = (0..plan.total_claims() + plan.next_claims())
                .map(|_| next())
                .collect();

            let weights = UnitWeights {
                units: (0..plan.num_units).map(|_| next().to_hardware()).collect(),
                shift: next().to_hardware(),
            };

            let r_mix: Vec<Block128> = (0..7).map(|_| next()).collect();
            let flat: Vec<Flat<Block128>> = claims.iter().map(|c| c.to_hardware()).collect();
            let target = ring_target(&plan, &weights, &flat, &mut RingMaps::new(&r_mix)).unwrap();

            let mut sum = Block128::ZERO;
            for ((field, weight), claim) in claim_weights(&plan, &weights).into_iter().zip(&claims)
            {
                sum += weight.to_tower() * unit_batch(field, &[*claim], &r_mix);
            }

            assert_eq!(sum, target, "{num_h} h columns");
        }
    }

    #[test]
    fn tabulated_ring_target_equals_transposed() {
        let layout = [
            ColumnType::B8,
            ColumnType::B16,
            ColumnType::B32,
            ColumnType::B64,
            ColumnType::B64,
            ColumnType::Bit,
        ];

        let expander = VirtualExpander::new()
            .expand_bits(1, ColumnType::B8)
            .expand_bits(1, ColumnType::B16)
            .expand_bits(1, ColumnType::B32)
            .expand_bits(1, ColumnType::B64)
            .pass_through(1, ColumnType::B64)
            .control_bits(1)
            .build()
            .unwrap();

        let entries = expander.expansion_entries();
        let columns = expander.num_virtual_columns();

        let mut next = xorshift(0x2545_f491_4f6c_dd1d_9e37_79b9_7f4a_7c15);

        let cases = [
            (0, 0, None),
            (2, 1, Some(1)),
            (1, 3, None),
            (1, 3, Some(5)),
            (2, 3, Some(2)),
        ];

        for (num_blind, num_h, stride) in cases {
            let reads: Vec<bool> = (0..columns)
                .map(|c| stride.is_some_and(|s| c % s == 0))
                .collect();

            let plan =
                RingSwitchPlan::new(&layout, Some(&entries), num_blind, num_h, &reads).unwrap();

            for plan in [plan.pooled().unwrap(), plan] {
                let claims: Vec<Flat<Block128>> = (0..plan.total_claims() + plan.next_claims())
                    .map(|_| next().to_hardware())
                    .collect();

                let weights = UnitWeights {
                    units: (0..plan.num_units).map(|_| next().to_hardware()).collect(),
                    shift: next().to_hardware(),
                };

                let r_mix: Vec<Block128> = (0..7).map(|_| next()).collect();

                assert_eq!(
                    ring_target(&plan, &weights, &claims, &mut RingMaps::new(&r_mix)).unwrap(),
                    ring_target_transposed(&plan, &weights, &claims, &r_mix)
                );
            }
        }
    }

    #[test]
    fn whole_columns_pack_by_field() {
        let layout = [
            ColumnType::B32,
            ColumnType::Bit,
            ColumnType::B32,
            ColumnType::B8,
            ColumnType::Bit,
        ];

        let units = |plan: &RingSwitchPlan| -> Vec<(ColumnType, Vec<usize>)> {
            plan.units
                .iter()
                .map(|u| (u.field, u.claims.clone()))
                .collect()
        };

        let plan = RingSwitchPlan::new(&layout, None, 1, 0, &[true; 5]).unwrap();

        assert_eq!(plan.trace_blocks(), 6);
        assert_eq!(
            units(&plan),
            [
                (ColumnType::B32, vec![0]),
                (ColumnType::Bit, vec![1]),
                (ColumnType::B32, vec![2]),
                (ColumnType::B8, vec![3]),
                (ColumnType::Bit, vec![4]),
                (ColumnType::B128, vec![5]),
            ]
        );

        let pooled = plan.pooled().unwrap();

        assert_eq!(pooled.trace_blocks(), 4);
        assert_eq!(
            units(&pooled),
            [
                (ColumnType::B32, vec![0, 2]),
                (ColumnType::Bit, vec![1, 4]),
                (ColumnType::B8, vec![3]),
                (ColumnType::B128, vec![5]),
            ]
        );
        assert!(pooled.binding_claims().is_empty());
        assert!(pooled.blocks().contains(&vec![(0, 0), (2, 32)]));
        assert!(pooled.blocks().contains(&vec![(1, 0), (4, 1)]));
    }

    #[test]
    fn pooled_keccak_pairs_lanes_and_packs_control_bits() {
        let expander = keccak_expander();
        let entries = expander.expansion_entries();
        let reads = vec![true; expander.num_virtual_columns()];
        let plan =
            RingSwitchPlan::new(&keccak_physical_layout(), Some(&entries), 1, 0, &reads).unwrap();

        assert_eq!(plan.trace_blocks(), 30);

        let lanes: Vec<ClaimBinding> = (0..25)
            .map(|l| ClaimBinding {
                whole: 1664 + l,
                first: 64 * l,
                width: 64,
            })
            .collect();

        let pooled = plan.pooled().unwrap();

        assert_eq!(pooled.trace_blocks(), 16);
        assert_eq!(pooled.binding_claims(), lanes);
        assert!(
            pooled
                .units
                .iter()
                .any(|u| u.field == ColumnType::Bit && u.claims == [1689, 1690])
        );
    }

    #[test]
    fn entry_storage_differing_from_layout_rejected() {
        use ColumnType::{B8, B16, B32, B64, B128};
        use ExpansionEntry::*;

        let cases = [
            (B32, vec![ControlBits { count: 1 }]),
            (
                B32,
                vec![ExpandBits {
                    count: 1,
                    storage: B64,
                }],
            ),
            (
                B128,
                vec![PassThrough {
                    count: 1,
                    storage: B32,
                }],
            ),
            (
                B16,
                vec![
                    PassThrough {
                        count: 1,
                        storage: B16,
                    },
                    ReuseExpandBits {
                        phy_col_start: 0,
                        count: 1,
                        storage: B8,
                    },
                ],
            ),
            (
                B16,
                vec![
                    ExpandBits {
                        count: 1,
                        storage: B16,
                    },
                    ReusePassThrough {
                        phy_col_start: 0,
                        count: 1,
                        storage: B32,
                    },
                ],
            ),
        ];

        for (declared, entries) in cases {
            let plan = RingSwitchPlan::new(&[declared], Some(&entries), 0, 0, &[]);

            assert!(
                matches!(
                    plan,
                    Err(Error::Protocol {
                        message: "expansion entry storage differs from the column layout",
                        ..
                    })
                ),
                "{declared:?} under {entries:?}"
            );
        }
    }

    #[test]
    fn ring_maps_shared_across_plans_match_fresh() {
        let whole = RingSwitchPlan::new(
            &[ColumnType::B64, ColumnType::B16],
            None,
            0,
            0,
            &[true, false],
        )
        .unwrap();

        let expander = VirtualExpander::new()
            .expand_bits(1, ColumnType::B32)
            .build()
            .unwrap();

        let planes = RingSwitchPlan::new(
            &[ColumnType::B32],
            Some(&expander.expansion_entries()),
            0,
            0,
            &[true; 32],
        )
        .unwrap();

        let mut next = xorshift(0x5eed_0f0f_1234_5678_9abc_def0_2468_ace0);
        let r_mix: Vec<Block128> = (0..7).map(|_| next()).collect();

        let mut shared = RingMaps::new(&r_mix);
        for plan in [&whole, &planes, &whole] {
            let claims: Vec<Flat<Block128>> = (0..plan.total_claims() + plan.next_claims())
                .map(|_| next().to_hardware())
                .collect();

            let weights = UnitWeights {
                units: (0..plan.num_units).map(|_| next().to_hardware()).collect(),
                shift: next().to_hardware(),
            };

            assert_eq!(
                ring_target(plan, &weights, &claims, &mut shared).unwrap(),
                ring_target(plan, &weights, &claims, &mut RingMaps::new(&r_mix)).unwrap()
            );
        }
    }

    #[test]
    fn next_half_ships_only_for_units_read_at_next_row() {
        let plan =
            RingSwitchPlan::new(&[ColumnType::B32; 3], None, 1, 2, &[false, true, false]).unwrap();

        let next: Vec<bool> = plan.units.iter().map(|u| u.next).collect();

        assert_eq!(next, [false, true, false, true, true, true, true]);
        assert_eq!(plan.next_claims(), 5);
        assert_eq!(
            plan.next_slots(),
            [None, Some(0), None, Some(1), Some(2), Some(3), Some(4)]
        );
    }

    #[test]
    fn pooled_unit_ships_next_half_for_any_member_read() {
        let plan =
            RingSwitchPlan::new(&[ColumnType::B32; 3], None, 0, 0, &[false, true, false]).unwrap();
        let pooled = plan.pooled().unwrap();

        assert_eq!(plan.next_claims(), 1);
        assert_eq!(pooled.next_claims(), 3);
        assert_eq!(pooled.next_slots(), [Some(0), Some(1), Some(2)]);
    }

    #[test]
    fn binding_ties_next_half_of_whole_read_to_planes() {
        let expander = keccak_expander();
        let entries = expander.expansion_entries();

        let mut reads = vec![false; expander.num_virtual_columns()];
        reads[1664] = true;

        let plan =
            RingSwitchPlan::new(&keccak_physical_layout(), Some(&entries), 0, 0, &reads).unwrap();
        let pooled = plan.pooled().unwrap();
        let slots = pooled.next_slots();

        assert!(slots[1664].is_some());

        for binding in pooled.binding_claims() {
            if slots[binding.whole].is_some() {
                assert!((0..binding.width).all(|m| slots[binding.first + m].is_some()));
            }
        }

        assert!(slots[1666].is_none());
    }

    #[test]
    fn next_reads_not_covering_virtual_columns_rejected() {
        assert!(RingSwitchPlan::new(&[ColumnType::B32; 3], None, 0, 0, &[true; 2]).is_err());
    }

    #[test]
    fn tower_bits_below_width_form_subfield() {
        let mut next = xorshift(0x5eed_0601);
        for width in [8, 16, 32, 64] {
            let mask = (1u128 << width) - 1;
            for _ in 0..64 {
                let product = Block128(next().0 & mask) * Block128(next().0 & mask);
                assert_eq!(product.0 & !mask, 0, "width {width}");
            }
        }

        let pi = |bit: usize| match bit < BITS {
            true => Block256::new(Block128(1 << bit), Block128::ZERO),
            false => Block256::new(Block128::ZERO, Block128(1 << (bit - BITS))),
        };

        for width in [8, 16, 32, 64, 128] {
            for v in 0..Block256::BITS / width {
                for j in 0..width {
                    assert_eq!(
                        pi(v * width + j),
                        pi(v * width) * pi(j),
                        "width {width}, coordinate {v}, bit {j}"
                    );
                }
            }
        }
    }

    #[test]
    fn subfield_batch_binds_block_to_member_claims() {
        let mut next = xorshift(0x5eed_0701);

        subfield_batch_binds(&mut next, |lo, _| lo, |x: Block128, u| (x.0 >> u) & 1 == 1);
        subfield_batch_binds(&mut next, Block256::new, |x: Block256, u| {
            (x.0[u / BITS] >> (u % BITS)) & 1 == 1
        });
    }

    #[test]
    fn column_reads_match_listing() {
        for listed in listings() {
            assert!(listed.expander.error.is_none());
            assert_eq!(listed.expander.num_virtual_columns(), listed.reads.len());

            for virt in 0..listed.reads.len() + 2 {
                assert_eq!(
                    listed.expander.column_read(virt),
                    listed.reads.get(virt).copied()
                );
            }
        }
    }

    #[test]
    fn reuse_sources_match_fresh_ranges() {
        for listed in listings() {
            let columns = listed.expander.num_physical_columns();
            for start in 0..columns + 2 {
                for end in start..columns + 2 {
                    assert_eq!(
                        listed.expander.find_phy_source(start, end).ok(),
                        listed.source(start, end)
                    );
                }
            }
        }
    }

    #[test]
    fn reuse_past_address_width_rejected() {
        let declared = || VirtualExpander::new().pass_through(2, ColumnType::B32);

        assert!(matches!(
            declared().reuse_pass_through(usize::MAX, 2).build(),
            Err(Error::Protocol {
                message: "reuse_pass_through: range exceeds declared physical columns",
                ..
            })
        ));
        assert!(matches!(
            declared().reuse_expand_bits(usize::MAX, 2).build(),
            Err(Error::Protocol {
                message: "reuse_expand_bits: range exceeds declared physical columns",
                ..
            })
        ));
    }

    #[test]
    fn pooled_blocks_group_scattered_members() {
        let layout = [
            ColumnType::B32,
            ColumnType::Bit,
            ColumnType::B64,
            ColumnType::B32,
            ColumnType::Bit,
            ColumnType::B128,
            ColumnType::B64,
            ColumnType::B32,
            ColumnType::B32,
            ColumnType::B32,
        ];

        let pooled = RingSwitchPlan::new(&layout, None, 1, 0, &[true; 10])
            .unwrap()
            .pooled()
            .unwrap();

        // Blind column 10 leads. Each packed unit's block opens at
        // its first column and lists its members in column order;
        // column 9 opens a second B32 unit once the first holds 128 bits.
        assert_eq!(
            pooled.blocks(),
            [
                vec![(10, 0)],
                vec![(0, 0), (3, 32), (7, 64), (8, 96)],
                vec![(1, 0), (4, 1)],
                vec![(2, 0), (6, 64)],
                vec![(5, 0)],
                vec![(9, 0)],
            ]
        );
    }

    #[test]
    fn fixed_claims_match_unit_scan() {
        let expander = VirtualExpander::new()
            .expand_bits(1, ColumnType::B8)
            .pass_through(3, ColumnType::B32)
            .control_bits(2)
            .build()
            .unwrap();

        let layout = [
            ColumnType::B8,
            ColumnType::B32,
            ColumnType::B32,
            ColumnType::B32,
            ColumnType::Bit,
            ColumnType::Bit,
        ];

        // Fixed claims per case: the 8 planes of column 0 with
        // columns 2 and 5 and 2 clocks, then one per column or clock.
        let cases = [
            (vec![], 0, 0),
            (vec![0, 2, 5], 2, 12),
            (vec![1, 3], 0, 2),
            (vec![], 3, 3),
        ];

        for (columns, clocks, fixed_claims) in cases {
            let plan = RingSwitchPlan::with_fixed(
                &layout,
                Some(&expander.expansion_entries()),
                0,
                2,
                &[false; 13],
                FixedBlocks { columns, clocks },
            )
            .unwrap();

            let claims = plan.total_claims();

            assert_eq!(
                (0..claims).filter(|&c| plan.fixed_claim(c)).count(),
                fixed_claims
            );

            for claim in 0..claims + 2 {
                let scanned = plan.units.iter().zip(plan.unit_blocks()).any(|(unit, at)| {
                    matches!(at, Some((PolyKind::Fixed, _))) && unit.claims.contains(&claim)
                });

                assert_eq!(plan.fixed_claim(claim), scanned);
            }
        }
    }

    #[test]
    fn pooled_block_keeps_column_order() {
        let layout = [ColumnType::B8; 3];
        let entries = [
            ExpansionEntry::PassThrough {
                count: 1,
                storage: ColumnType::B8,
            },
            ExpansionEntry::ExpandBits {
                count: 2,
                storage: ColumnType::B8,
            },
            ExpansionEntry::ReuseExpandBits {
                phy_col_start: 0,
                count: 1,
                storage: ColumnType::B8,
            },
        ];

        let pooled = RingSwitchPlan::new(&layout, Some(&entries), 0, 0, &[false; 1 + 3 * 8])
            .unwrap()
            .pooled()
            .unwrap();

        // (column, bit): columns 1 and 2 open
        // the unit, column 0 joins at bit 16.
        assert_eq!(pooled.blocks(), [vec![(0, 16), (1, 0), (2, 8)]]);
    }

    #[test]
    fn fresh_builders_stop_after_error() {
        let declared = VirtualExpander::new().pass_through(1, ColumnType::B32);
        let widths = (
            declared.num_physical_columns(),
            declared.num_virtual_columns(),
        );

        let failed = declared
            .expand_bits(1, ColumnType::B128)
            .pass_through(2, ColumnType::B32)
            .control_bits(3);

        assert_eq!(
            (failed.num_physical_columns(), failed.num_virtual_columns()),
            widths
        );
        assert!(matches!(
            failed.build(),
            Err(Error::Protocol {
                message: "ExpandBits requires B8/B16/B32/B64",
                ..
            })
        ));
    }
}
