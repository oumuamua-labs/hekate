// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! A `Circuit` records a program in one pass and compiles it into
//! a `CircuitProgram`, deriving offsets, bus endpoints, kernel hints
//! and the expander. Public inputs exist only through `publish`.
//!
//! # Examples
//!
//! ```
//! use hekate_math::{Block256, TowerField};
//! use hekate_program::circuit::{Circuit, Col};
//! use hekate_program::{FixedShape, define_columns};
//!
//! type F = Block256;
//!
//! define_columns! {
//!     Checksum {
//!         WORD: B32,
//!         ACC: B32,
//!         ACTIVE: Bit,
//!     }
//! }
//!
//! # fn main() -> hekate_core::errors::Result<()> {
//! // One row per word and one for the result, padded to a power of two
//! let words: usize = 5;
//! let mut cx = Circuit::<F>::new("XorChecksum", (words + 1).next_power_of_two())?;
//!
//! let cols = cx.schema(&Checksum::build_layout());
//! let word = cols.at(Checksum::WORD);
//! let acc = cols.at(Checksum::ACC);
//! let active = cols.at(Checksum::ACTIVE);
//!
//! let cs = cx.cs();
//!
//! // Cell readers on this row and on the next one
//! let col = |c: Col| cs.col(c.index());
//! let next = |c: Col| cs.next(c.index());
//!
//! // On active rows the next ACC is ACC + WORD, and + is XOR in a binary field
//! cs.constrain_named("xor_step", col(active) * (next(acc) + col(acc) + col(word)));
//!
//! // ACTIVE is fixed by the program: 1 on the first words rows
//! cx.fix(
//!     active,
//!     FixedShape::Cadence {
//!         stride: 1,
//!         count: words,
//!         origin: 0,
//!         values: vec![F::ONE],
//!     },
//! );
//!
//! // The accumulator starts at zero
//! cx.boundary(acc, 0, F::ZERO);
//!
//! // The checksum, ACC on the row after the last word, is public
//! cx.publish(acc, words);
//!
//! let program = cx.compile()?;
//! # let _ = program;
//! # Ok(())
//! # }
//! ```

use alloc::string::String;
use alloc::vec::Vec;
use core::ops::Range;
use hekate_core::errors;
use hekate_core::trace::ColumnType;
use hekate_math::{HardwareField, TowerField};

use crate::chiplet::ChipletDef;
use crate::constraint::builder::ConstraintSystem;
use crate::constraint::{BoundaryConstraint, BoundaryTarget, ConstraintAst};
use crate::digest::{self, ProgramId};
use crate::expander::{ColumnRead, VirtualExpander};
use crate::outer::TableStatics;
use crate::permutation::{
    PermutationCheckSpec, RankTable, Service, Source, TableHeight, validate_bus_set,
    validate_bus_tags, validate_fixed_selectors, validate_ordered_emits,
};
use crate::{Air, FixedColumn, FixedShape, InlineKernelHint, Program, validate_fixed_columns};

/// Virtual column handle issued by `Circuit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Col(usize);

impl Col {
    #[inline(always)]
    pub fn index(self) -> usize {
        self.0
    }
}

/// Contiguous run of virtual columns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ColRange {
    start: usize,
    count: usize,
}

impl ColRange {
    pub fn at(self, i: usize) -> Col {
        assert!(i < self.count, "ColRange::at out of range");
        Col(self.start + i)
    }

    #[inline(always)]
    pub fn start(self) -> usize {
        self.start
    }

    #[inline(always)]
    pub fn len(self) -> usize {
        self.count
    }

    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.count == 0
    }

    pub fn iter(self) -> impl Iterator<Item = Col> {
        (self.start..self.start + self.count).map(Col)
    }
}

/// Handle to a bit-expanded physical column group.
#[derive(Clone, Copy, Debug)]
pub struct Packed {
    phys_start: usize,
    count: usize,
    bits_per: usize,
    bits: ColRange,
}

impl Packed {
    /// Bit columns of the group's `i`-th physical column.
    ///
    /// # Panics
    /// `i >= count`.
    pub fn bits(&self, i: usize) -> ColRange {
        assert!(i < self.count, "Packed::bits out of range");
        ColRange {
            start: self.bits.start + i * self.bits_per,
            count: self.bits_per,
        }
    }
}

/// Contiguous run of committed columns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PhysRange {
    start: usize,
    count: usize,
}

impl PhysRange {
    /// Columns `[start, start + count)` of this run.
    pub fn slice(self, start: usize, count: usize) -> PhysRange {
        assert!(
            start
                .checked_add(count)
                .is_some_and(|end| end <= self.count),
            "PhysRange::slice out of range"
        );

        PhysRange {
            start: self.start + start,
            count,
        }
    }

    #[inline(always)]
    pub fn len(self) -> usize {
        self.count
    }

    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.count == 0
    }
}

impl From<&Packed> for PhysRange {
    fn from(packed: &Packed) -> Self {
        PhysRange {
            start: packed.phys_start,
            count: packed.count,
        }
    }
}

/// Handle to an inline-mounted chiplet.
#[derive(Clone, Copy, Debug)]
pub struct Mounted {
    offset: usize,
    num_columns: usize,
    physical: PhysRange,
}

impl Mounted {
    /// Gives the host column of the chiplet's column `local`.
    ///
    /// # Panics
    /// `local >= num_columns()`.
    pub fn col(&self, local: usize) -> Col {
        assert!(local < self.num_columns, "Mounted::col out of range");
        Col(self.offset + local)
    }

    #[inline(always)]
    pub fn offset(&self) -> usize {
        self.offset
    }

    #[inline(always)]
    pub fn num_columns(&self) -> usize {
        self.num_columns
    }

    /// The chiplet's committed columns, in its `column_layout()` order.
    /// A reuse view must slice them within one expander entry.
    #[inline(always)]
    pub fn physical(&self) -> PhysRange {
        self.physical
    }
}

/// The recorder of one program, its main table's
/// declarations and the chiplets it mounts and attaches.
pub struct Circuit<F: TowerField> {
    name: String,
    num_rows: usize,
    cs: ConstraintSystem<F>,
    physical: Vec<ColumnType>,
    expander: VirtualExpander,
    pending_run: Option<(ColumnType, usize)>,
    num_virtual: usize,
    fixed: Vec<FixedColumn<F>>,
    boundaries: Vec<BoundaryConstraint<F>>,
    buses: Vec<(String, PermutationCheckSpec)>,
    num_public_inputs: usize,
    inline_chiplets: Vec<ChipletDef<F>>,
    inline_hints: Vec<InlineKernelHint>,
    chiplet_defs: Vec<ChipletDef<F>>,
    namespaces: Vec<(String, Range<usize>)>,
}

impl<F: TowerField + HardwareField> Circuit<F> {
    /// Starts recording program `name` with `num_rows` rows.
    ///
    /// # Errors
    /// `num_rows` not a power of two.
    pub fn new(name: &str, num_rows: usize) -> errors::Result<Self> {
        if !num_rows.is_power_of_two() {
            return Err(errors::Error::Protocol {
                protocol: "circuit",
                message: "num_rows must be a power of two",
            });
        }

        Ok(Self {
            name: String::from(name),
            num_rows,
            cs: ConstraintSystem::new(),
            physical: Vec::new(),
            expander: VirtualExpander::new(),
            pending_run: None,
            num_virtual: 0,
            fixed: Vec::new(),
            boundaries: Vec::new(),
            buses: Vec::new(),
            num_public_inputs: 0,
            inline_chiplets: Vec::new(),
            inline_hints: Vec::new(),
            chiplet_defs: Vec::new(),
            namespaces: Vec::new(),
        })
    }

    #[inline(always)]
    pub fn num_rows(&self) -> usize {
        self.num_rows
    }

    /// Gives the constraint system, whose `col` and `next` take `Col::index`.
    pub fn cs(&self) -> &ConstraintSystem<F> {
        &self.cs
    }

    pub fn column(&mut self, ty: ColumnType) -> Col {
        self.columns(1, ty).at(0)
    }

    /// Records a `define_columns!` layout 1:1, physical to
    /// virtual. Index the range with the schema's own constants.
    pub fn schema(&mut self, layout: &[ColumnType]) -> ColRange {
        let start = self.num_virtual;

        for &ty in layout {
            self.column(ty);
        }

        ColRange {
            start,
            count: layout.len(),
        }
    }

    pub fn columns(&mut self, count: usize, ty: ColumnType) -> ColRange {
        let start = self.num_virtual;

        self.physical.extend(core::iter::repeat_n(ty, count));

        self.num_virtual += count;

        match self.pending_run.take() {
            Some((run_ty, run_count)) if run_ty == ty => {
                self.pending_run = Some((ty, run_count + count));
            }
            prior => {
                self.flush_run(prior);

                self.pending_run = Some((ty, count));
            }
        }

        ColRange { start, count }
    }

    /// Commits `count` `storage` columns that constraints see
    /// whole, as one expander entry, which `columns` merges
    /// with adjacent runs of its type and `program_id` hashes.
    pub fn pass_through(&mut self, count: usize, storage: ColumnType) -> ColRange {
        self.flush_pending();

        let cols = ColRange {
            start: self.num_virtual,
            count,
        };

        self.physical.extend(core::iter::repeat_n(storage, count));

        self.num_virtual += count;

        let expander = core::mem::take(&mut self.expander);

        self.expander = expander.pass_through(count, storage);

        cols
    }

    /// Commits `count` `storage` columns (`B8` to `B64`) that
    /// constraints see as bits, `bits(i).at(k)` being bit `k` of
    /// column `i`, and `reuse_pass_through` shows them whole too.
    pub fn expand_bits(&mut self, count: usize, storage: ColumnType) -> Packed {
        self.flush_pending();

        let phys_start = self.physical.len();
        let bits_per = storage.byte_size() * 8;
        let bits = ColRange {
            start: self.num_virtual,
            count: count * bits_per,
        };

        self.physical.extend(core::iter::repeat_n(storage, count));

        self.num_virtual += bits.count;

        let expander = core::mem::take(&mut self.expander);

        self.expander = expander.expand_bits(count, storage);

        Packed {
            phys_start,
            count,
            bits_per,
            bits,
        }
    }

    /// Lets constraints read committed columns `src` whole
    /// without committing them again, `src` being the `Packed`
    /// of `expand_bits` or a slice of `Mounted::physical()`.
    pub fn reuse_pass_through(&mut self, src: impl Into<PhysRange>) -> ColRange {
        let src = src.into();

        self.flush_pending();

        let view = ColRange {
            start: self.num_virtual,
            count: src.count,
        };

        self.num_virtual += src.count;

        let expander = core::mem::take(&mut self.expander);

        self.expander = expander.reuse_pass_through(src.start, src.count);

        view
    }

    /// Lets constraints read committed columns `src` as bits
    /// without committing them again. Bit numbering and the
    /// `B8` to `B64` limit are those of `expand_bits`.
    pub fn reuse_expand_bits(&mut self, src: impl Into<PhysRange>) -> Packed {
        let src = src.into();

        self.flush_pending();

        let bits_per = self
            .physical
            .get(src.start)
            .map_or(0, |storage| storage.byte_size() * 8);

        let bits = ColRange {
            start: self.num_virtual,
            count: src.count * bits_per,
        };

        self.num_virtual += bits.count;

        let expander = core::mem::take(&mut self.expander);

        self.expander = expander.reuse_expand_bits(src.start, src.count);

        Packed {
            phys_start: src.start,
            count: src.count,
            bits_per,
            bits,
        }
    }

    /// Finds the committed columns behind `cols`, a range
    /// of declared columns or of a whole-column view.
    pub fn physical(&self, cols: ColRange) -> errors::Result<PhysRange> {
        let pending = self.pending_run.map_or(0, |(_, count)| count);
        let flushed = self.num_virtual - pending;
        let tail = self.physical.len() - pending;

        let whole = |virt: usize| match virt {
            v if v >= self.num_virtual => None,
            v if v >= flushed => Some(tail + (v - flushed)),
            v => match self.expander.column_read(v) {
                Some(ColumnRead::Whole(column)) => Some(column),
                Some(ColumnRead::Plane { .. }) | None => None,
            },
        };

        let start = whole(cols.start)
            .filter(|&start| (1..cols.count).all(|i| whole(cols.start + i) == Some(start + i)));

        match start {
            Some(start) => Ok(PhysRange {
                start,
                count: cols.count,
            }),
            None => Err(errors::Error::Protocol {
                protocol: "circuit",
                message: "columns are not one run of whole committed columns",
            }),
        }
    }

    /// Pins `col` to `shape`, whose MLE the verifier evaluates for itself.
    pub fn fix(&mut self, col: Col, shape: FixedShape<F>) {
        self.fixed.push(FixedColumn {
            col_idx: col.index(),
            shape,
        });
    }

    /// Pins `col` at `row` to the constant `value`.
    /// A public input enters through `publish` alone.
    pub fn boundary(&mut self, col: Col, row: usize, value: F) {
        self.boundaries.push(BoundaryConstraint {
            col_idx: col.index(),
            row_idx: row,
            target: BoundaryTarget::Constant(value),
        });
    }

    /// Adds this table's request endpoint of `service`.
    pub fn call(&mut self, service: &Service, values: &[Col], selector: Col) -> errors::Result<()> {
        let cols: Vec<usize> = values.iter().map(|c| c.index()).collect();
        let spec = service.request(&cols, selector.index())?;

        self.buses.push((String::from(service.bus_id), spec));

        Ok(())
    }

    /// Adds a raw bus endpoint, for the positional, paired
    /// or waivered shapes that `Service` does not model.
    pub fn bus(&mut self, bus_id: &str, spec: PermutationCheckSpec) {
        self.buses.push((String::from(bus_id), spec));
    }

    /// Mounts a chiplet inline, merging its artifacts and bus
    /// endpoints into this table at offsets the engine computes.
    pub fn mount(&mut self, def: ChipletDef<F>) -> Mounted {
        self.mount_inner(def, true)
    }

    /// Mounts a chiplet used as the program's own
    /// trace, whose declared bus has no partner here.
    pub fn mount_unlinked(&mut self, def: ChipletDef<F>) -> Mounted {
        self.mount_inner(def, false)
    }

    /// Attaches a chiplet as its own table, with its own trace and ZeroCheck.
    pub fn attach(&mut self, def: ChipletDef<F>) {
        self.chiplet_defs.push(def);
    }

    /// Attaches `defs` as independent tables and renames every
    /// bus but `external` to `"{namespace}::{id}"`, which
    /// keeps two groups sharing a bus id from trading tokens.
    pub fn attach_namespaced(
        &mut self,
        namespace: &str,
        defs: Vec<ChipletDef<F>>,
        external: &[&str],
    ) -> errors::Result<()> {
        if namespace.is_empty()
            || namespace.contains(':')
            || self.namespaces.iter().any(|(n, _)| n == namespace)
        {
            return Err(errors::Error::Protocol {
                protocol: "circuit",
                message: "namespace is empty, holds ':' or is already attached",
            });
        }

        let unknown = external.iter().any(|&id| {
            !defs
                .iter()
                .any(|def| def.permutation_checks().iter().any(|(bus, _)| bus == id))
        });

        if unknown {
            return Err(errors::Error::Protocol {
                protocol: "circuit",
                message: "external bus id names no bus of the attached tables",
            });
        }

        let exempt: Vec<String> = external.iter().map(|&id| String::from(id)).collect();
        let start = self.chiplet_defs.len();

        for mut def in defs {
            def.prefix_bus_ids(namespace, &exempt);
            self.chiplet_defs.push(def);
        }

        self.namespaces
            .push((String::from(namespace), start..self.chiplet_defs.len()));

        Ok(())
    }

    /// Pins `col` at `row` to a fresh public input slot and returns it.
    /// Whether the AIR determines the cell is the audited circuit's burden.
    pub fn publish(&mut self, col: Col, row: usize) -> usize {
        let slot = self.next_slot();

        self.boundaries.push(BoundaryConstraint::with_public_input(
            col.index(),
            row,
            slot,
        ));

        slot
    }

    /// Derives the program artifacts, running every
    /// structural validator on the recording.
    pub fn compile(mut self) -> errors::Result<CircuitProgram<F>> {
        self.flush_pending();

        let expander = self.expander.build()?;
        let width = self.num_virtual;
        let num_vars = self.num_rows.trailing_zeros() as usize;

        if expander.num_virtual_columns() != width {
            return Err(errors::Error::Protocol {
                protocol: "circuit",
                message: "expander virtual width diverged from declared columns",
            });
        }

        let one_to_one = expander.num_virtual_columns() == expander.num_physical_columns();

        let ast = self.cs.build();

        for (bus_id, spec) in &self.buses {
            spec.validate_clock_stitching(bus_id)?;

            for (source, _) in &spec.sources {
                validate_source_range(source, width)?;
            }
        }

        validate_fixed_selectors(&self.buses, &self.fixed)?;

        for bc in &self.boundaries {
            if bc.col_idx >= width || bc.row_idx >= self.num_rows {
                return Err(errors::Error::Protocol {
                    protocol: "circuit",
                    message: "boundary constraint outside the trace",
                });
            }
        }

        for bc in &self.boundaries {
            if let BoundaryTarget::PublicInput(slot) = bc.target
                && slot >= self.num_public_inputs
            {
                return Err(errors::Error::Protocol {
                    protocol: "circuit",
                    message: "boundary public input slot out of range",
                });
            }
        }

        let chiplet_specs: Vec<Vec<(String, PermutationCheckSpec)>> = self
            .chiplet_defs
            .iter()
            .map(|cd| cd.permutation_checks())
            .collect();

        for (namespace, group) in &self.namespaces {
            let mut prefix = namespace.clone();
            prefix.push_str("::");

            let outside = chiplet_specs
                .iter()
                .enumerate()
                .filter(|(i, _)| !group.contains(i))
                .flat_map(|(_, specs)| specs)
                .chain(&self.buses)
                .any(|(id, _)| id.starts_with(&prefix));

            if outside {
                return Err(errors::Error::Protocol {
                    protocol: "circuit",
                    message: "bus outside a namespace carries its prefix",
                });
            }
        }

        let endpoints = self
            .buses
            .iter()
            .chain(chiplet_specs.iter().flatten())
            .map(|(id, s)| (id.as_str(), s));

        validate_bus_set(endpoints.clone())?;
        validate_bus_tags::<F>(endpoints)?;

        let mut rank_tables = Vec::with_capacity(1 + self.chiplet_defs.len());

        rank_tables.push(RankTable {
            specs: &self.buses,
            fixed: &self.fixed,
            height: TableHeight::Main(num_vars),
        });

        for (def, specs) in self.chiplet_defs.iter().zip(&chiplet_specs) {
            rank_tables.push(RankTable {
                specs,
                fixed: def.pins(),
                height: TableHeight::Chiplet(None),
            });
        }

        validate_ordered_emits(&rank_tables)?;

        let table = ChipletDef::from_parts(
            self.name,
            ast,
            self.physical,
            self.boundaries,
            self.fixed,
            (!one_to_one).then_some(expander),
            self.buses,
        );

        validate_fixed_columns(table.pins(), table.virtual_column_layout(), Some(num_vars))?;

        Ok(CircuitProgram {
            table,
            num_public_inputs: self.num_public_inputs,
            inline_chiplets: self.inline_chiplets,
            inline_kernels: self.inline_hints,
            chiplet_defs: self.chiplet_defs,
            #[cfg(feature = "std")]
            id: std::sync::OnceLock::new(),
        })
    }

    fn mount_inner(&mut self, def: ChipletDef<F>, link: bool) -> Mounted {
        self.flush_pending();

        let chiplet_idx = self.inline_chiplets.len();
        let offset = self.num_virtual;
        let num_columns = Air::<F>::num_columns(&def);

        let physical = PhysRange {
            start: self.physical.len(),
            count: def.column_layout().len(),
        };

        let mut ast = def.constraint_ast();
        ast.arena.shift_cells(offset);

        self.inline_hints.push(InlineKernelHint {
            chiplet_idx,
            root_offset: self.cs.num_roots(),
            column_offset: offset,
        });

        self.cs.merge_ast(ast);

        for mut fc in Air::<F>::fixed_columns(&def) {
            fc.col_idx += offset;

            self.fixed.push(fc);
        }

        for mut bc in def.boundary_constraints() {
            bc.col_idx += offset;

            self.boundaries.push(bc);
        }

        match def.virtual_expander() {
            Some(e) => {
                let expander = core::mem::take(&mut self.expander);

                self.expander = expander.append(e);

                self.physical.extend_from_slice(def.column_layout());

                self.num_virtual += num_columns;
            }
            None => {
                self.schema(def.column_layout());
            }
        }

        if link {
            for (bus_id, mut spec) in def.permutation_checks() {
                spec.shift_column_indices(offset);
                self.buses.push((bus_id, spec));
            }
        }

        self.inline_chiplets.push(def);

        Mounted {
            offset,
            num_columns,
            physical,
        }
    }

    fn next_slot(&mut self) -> usize {
        let slot = self.num_public_inputs;
        self.num_public_inputs += 1;

        slot
    }

    fn flush_pending(&mut self) {
        let prior = self.pending_run.take();
        self.flush_run(prior);
    }

    fn flush_run(&mut self, run: Option<(ColumnType, usize)>) {
        let Some((ty, count)) = run else {
            return;
        };

        let expander = core::mem::take(&mut self.expander);

        self.expander = match ty {
            ColumnType::Bit => expander.control_bits(count),
            _ => expander.pass_through(count, ty),
        };
    }
}

/// A `Circuit`'s compiled program.
#[derive(Clone)]
pub struct CircuitProgram<F: TowerField> {
    table: ChipletDef<F>,
    num_public_inputs: usize,
    inline_chiplets: Vec<ChipletDef<F>>,
    inline_kernels: Vec<InlineKernelHint>,
    chiplet_defs: Vec<ChipletDef<F>>,

    /// Memo of `compute_id`;
    /// whatever mutates a field above must reset it.
    #[cfg(feature = "std")]
    id: std::sync::OnceLock<ProgramId>,
}

impl<F: TowerField> CircuitProgram<F> {
    /// [`digest::program_id`] of this program, hashed on the first call and kept.
    #[cfg(feature = "std")]
    pub fn program_id(&self) -> ProgramId {
        *self.id.get_or_init(|| self.compute_id())
    }

    /// [`digest::program_id`] of this program, hashed on every call.
    #[cfg(not(feature = "std"))]
    pub fn program_id(&self) -> ProgramId {
        self.compute_id()
    }

    /// Borrowed view of what the `Air` getters clone.
    pub fn statics(&self) -> TableStatics<'_, F> {
        self.table.statics()
    }

    fn compute_id(&self) -> ProgramId {
        digest::program_id_from_parts(
            &self.table,
            self.num_public_inputs,
            &self.chiplet_defs,
            &self.inline_chiplets,
            &self.inline_kernels,
        )
    }
}

impl<F: TowerField> Air<F> for CircuitProgram<F> {
    fn name(&self) -> String {
        self.table.name()
    }

    fn boundary_constraints(&self) -> Vec<BoundaryConstraint<F>> {
        self.table.boundary_constraints()
    }

    fn column_layout(&self) -> &[ColumnType] {
        self.table.column_layout()
    }

    fn permutation_checks(&self) -> Vec<(String, PermutationCheckSpec)> {
        self.table.permutation_checks()
    }

    fn fixed_columns(&self) -> Vec<FixedColumn<F>> {
        self.table.fixed_columns()
    }

    fn virtual_expander(&self) -> Option<&VirtualExpander> {
        self.table.virtual_expander()
    }

    fn constraint_ast(&self) -> ConstraintAst<F> {
        self.table.constraint_ast()
    }

    fn inline_chiplets(&self) -> errors::Result<Vec<ChipletDef<F>>> {
        Ok(self.inline_chiplets.clone())
    }

    fn inline_chiplet_kernels(&self) -> Vec<InlineKernelHint> {
        self.inline_kernels.clone()
    }
}

impl<F: TowerField> Program<F> for CircuitProgram<F> {
    fn num_public_inputs(&self) -> usize {
        self.num_public_inputs
    }

    fn chiplet_defs(&self) -> errors::Result<Vec<ChipletDef<F>>> {
        Ok(self.chiplet_defs.clone())
    }
}

fn validate_source_range(source: &Source, width: usize) -> errors::Result<()> {
    let out_of_range = match source {
        Source::Column(idx) | Source::PhaseColumn(idx) => *idx >= width,
        Source::Columns(indices) => indices.iter().any(|&idx| idx >= width),
        Source::RowIndexLeBytes(_)
        | Source::RowIndexByte(_)
        | Source::Const(_)
        | Source::EmitRank(_) => false,
    };

    if out_of_range {
        return Err(errors::Error::Protocol {
            protocol: "circuit",
            message: "bus source column out of range",
        });
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::constraint::ConstraintArena;
    use crate::digest::{program_id, program_id_hex};
    use crate::permutation::{BusKind, EMIT_RANK_LABEL, ServiceSlot, Side, Source};
    use crate::{CadenceSegment, ProgramCell};
    use alloc::string::ToString;
    use alloc::vec;
    use hekate_math::{Block128, Block256};

    type F = Block256;

    #[derive(Clone)]
    struct MiniChiplet;

    impl Air<F> for MiniChiplet {
        fn name(&self) -> String {
            "MiniChiplet".to_string()
        }

        fn num_columns(&self) -> usize {
            2
        }

        fn boundary_constraints(&self) -> Vec<BoundaryConstraint<F>> {
            vec![BoundaryConstraint::with_constant(0, 0, F::ZERO)]
        }

        fn column_layout(&self) -> &[ColumnType] {
            &[ColumnType::B32, ColumnType::Bit]
        }

        fn permutation_checks(&self) -> Vec<(String, PermutationCheckSpec)> {
            vec![(
                "mini_bus".to_string(),
                PermutationCheckSpec::new(
                    vec![
                        (Source::Column(0), b"k_v"),
                        (Source::RowIndexLeBytes(4), b"k_clk"),
                    ],
                    Some(1),
                ),
            )]
        }

        fn fixed_columns(&self) -> Vec<FixedColumn<F>> {
            vec![FixedColumn::prefix(1, 1)]
        }

        fn constraint_ast(&self) -> ConstraintAst<F> {
            let cs = ConstraintSystem::<F>::new();
            cs.assert_boolean(cs.col(1));

            cs.build()
        }
    }

    #[derive(Clone)]
    struct Server {
        calls: usize,
        spec: PermutationCheckSpec,
    }

    impl Air<F> for Server {
        fn name(&self) -> String {
            "Server".to_string()
        }

        fn num_columns(&self) -> usize {
            3
        }

        fn column_layout(&self) -> &[ColumnType] {
            &[ColumnType::B32, ColumnType::Bit, ColumnType::B32]
        }

        fn permutation_checks(&self) -> Vec<(String, PermutationCheckSpec)> {
            vec![("svc".to_string(), self.spec.clone())]
        }

        fn fixed_columns(&self) -> Vec<FixedColumn<F>> {
            vec![FixedColumn {
                col_idx: 1,
                shape: two_emit_calls(self.calls),
            }]
        }

        fn constraint_ast(&self) -> ConstraintAst<F> {
            ConstraintSystem::<F>::new().build()
        }
    }

    fn mini_def() -> ChipletDef<F> {
        ChipletDef::from_air(&MiniChiplet).unwrap()
    }

    fn clocked_spec(key_col: usize, selector: usize) -> PermutationCheckSpec {
        PermutationCheckSpec::new(
            vec![
                (Source::Column(key_col), b"k_v"),
                (Source::RowIndexLeBytes(4), b"k_clk"),
            ],
            Some(selector),
        )
    }

    fn ordered_service() -> Service {
        Service {
            bus_id: "svc",
            kind: BusKind::Permutation,
            slots: vec![ServiceSlot::Value(b"k_v"), ServiceSlot::EmitRank],
        }
    }

    fn two_emit_calls(calls: usize) -> FixedShape<F> {
        FixedShape::Cadence {
            stride: 4,
            count: calls,
            origin: 0,
            values: vec![F::ONE, F::ZERO, F::ZERO, F::ONE],
        }
    }

    fn ordered_host(server: Server) -> errors::Result<CircuitProgram<F>> {
        let mut cx = Circuit::<F>::new("ordered_host", 16)?;

        let value = cx.column(ColumnType::B32);
        let sel = cx.column(ColumnType::Bit);

        cx.fix(sel, two_emit_calls(2));
        cx.call(&ordered_service(), &[value], sel)?;
        cx.attach(ChipletDef::from_air(&server)?);

        cx.compile()
    }

    fn rejected_by(res: errors::Result<CircuitProgram<F>>, prefix: &str) -> bool {
        matches!(res, Err(errors::Error::Protocol { message, .. }) if message.starts_with(prefix))
    }

    fn wide(seed: u128) -> F {
        let lo = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835);

        F::new(Block128(lo), Block128(!lo))
    }

    fn fixture_ast(seed: u128) -> ConstraintAst<F> {
        let mut arena = ConstraintArena::new();

        let a = arena.cell(ProgramCell::current(0));
        let b = arena.cell(ProgramCell::next(1));
        let k = arena.constant(wide(seed));
        let s = arena.scale(wide(seed + 1), a);
        let m = arena.mul(a, b);
        let p = arena.add(k, s);
        let sum = arena.sum(vec![p, m, b]);

        ConstraintAst {
            arena,
            roots: vec![sum, m],
            labels: vec![None, None],
        }
    }

    fn every_fixed_shape(seed: u128) -> Vec<FixedColumn<F>> {
        let shapes = [
            FixedShape::LastRow,
            FixedShape::FirstRow,
            FixedShape::Custom(vec![true, false, true, true]),
            FixedShape::Periodic {
                period: 2,
                values: vec![wide(seed), wide(seed + 1)],
            },
            FixedShape::Sparse(vec![(1, wide(seed + 2)), (6, wide(seed + 3))]),
            FixedShape::Dense(vec![wide(seed + 4), F::ZERO, F::ONE, wide(seed + 5)]),
            FixedShape::Cadence {
                stride: 4,
                count: 2,
                origin: 1,
                values: vec![F::ONE, F::ZERO, wide(seed + 6), F::ONE],
            },
            FixedShape::Segments(vec![
                CadenceSegment {
                    stride: 2,
                    count: 1,
                    origin: 0,
                    values: vec![F::ONE, wide(seed + 7)],
                },
                CadenceSegment {
                    stride: 4,
                    count: 1,
                    origin: 8,
                    values: vec![wide(seed + 8), F::ZERO, F::ONE, F::ZERO],
                },
            ]),
        ];

        shapes
            .into_iter()
            .enumerate()
            .map(|(col_idx, shape)| FixedColumn { col_idx, shape })
            .collect()
    }

    fn fixture_specs() -> Vec<(String, PermutationCheckSpec)> {
        let request = PermutationCheckSpec {
            kind: BusKind::Permutation,
            sources: vec![
                (Source::Column(0), b"k_a"),
                (Source::Columns(vec![1, 2]), b"k_b"),
                (Source::RowIndexLeBytes(4), b"k_clk"),
                (Source::Const(0x5eed), b"k_tag"),
                (Source::RowIndexByte(1), b"k_byte"),
                (Source::PhaseColumn(3), b"k_phase"),
                (Source::EmitRank(Side::Request), EMIT_RANK_LABEL),
            ],
            selector: Some(4),
            recv_selector: Some(5),
            clock_waiver: Some("see digest fixture: never proven".to_string()),
        };

        let lookup = PermutationCheckSpec::new_lookup(vec![(Source::Column(1), b"k_rom")], None);

        vec![
            ("fixture_bus".to_string(), request),
            ("fixture_rom".to_string(), lookup),
        ]
    }

    fn fixture_table(name: &str, seed: u128, packed: bool) -> ChipletDef<F> {
        let layout = vec![
            ColumnType::B32,
            ColumnType::B64,
            ColumnType::Bit,
            ColumnType::Bit,
        ];

        let expander = packed.then(|| {
            VirtualExpander::new()
                .expand_bits(1, ColumnType::B32)
                .pass_through(1, ColumnType::B64)
                .control_bits(2)
                .build()
                .unwrap()
        });

        ChipletDef::from_parts(
            name.to_string(),
            fixture_ast(seed),
            layout,
            vec![
                BoundaryConstraint::with_constant(0, 3, wide(seed + 9)),
                BoundaryConstraint::with_public_input(1, 0, 0),
            ],
            every_fixed_shape(seed),
            expander,
            fixture_specs(),
        )
    }

    fn digest_fixture(packed: bool) -> CircuitProgram<F> {
        CircuitProgram {
            table: fixture_table("digest_fixture", 1, packed),
            num_public_inputs: 1,
            inline_chiplets: vec![fixture_table("inline", 40, false)],
            inline_kernels: vec![InlineKernelHint {
                chiplet_idx: 0,
                root_offset: 2,
                column_offset: 5,
            }],
            chiplet_defs: vec![
                fixture_table("plain", 20, false),
                fixture_table("packed", 30, true),
            ],
            #[cfg(feature = "std")]
            id: std::sync::OnceLock::new(),
        }
    }

    #[test]
    fn mount_matches_manual_shift() {
        let mut cx = Circuit::<F>::new("mini_host", 16).unwrap();
        let host_key = cx.column(ColumnType::B32);

        let cs = cx.cs();
        cs.constrain(cs.col(host_key.index()) * cs.col(host_key.index()));

        let mounted = cx.mount(mini_def());

        assert_eq!(mounted.offset(), 1);

        let program = cx.compile().unwrap();

        assert_eq!(
            program.column_layout(),
            &[ColumnType::B32, ColumnType::B32, ColumnType::Bit]
        );

        let hints = program.inline_chiplet_kernels();

        assert_eq!(hints.len(), 1);
        assert_eq!(hints[0].chiplet_idx, 0);
        assert_eq!(hints[0].root_offset, 1);
        assert_eq!(hints[0].column_offset, 1);

        let mut manual = {
            let cs = ConstraintSystem::<F>::new();
            cs.constrain(cs.col(0) * cs.col(0));

            cs.build()
        };

        let mut chiplet_ast = Air::<F>::constraint_ast(&MiniChiplet);
        chiplet_ast.arena.shift_cells(1);

        manual.merge(chiplet_ast);

        assert_eq!(
            program.constraint_ast().to_constraints(),
            manual.to_constraints()
        );

        let specs = program.permutation_checks();

        assert_eq!(specs.len(), 1);
        assert_eq!(specs[0].1.selector, Some(2));
        assert_eq!(specs[0].1.sources[0].0, Source::Column(1));

        let pins = program.fixed_columns();

        assert_eq!(pins.len(), 1);
        assert_eq!(pins[0].col_idx, 2);

        let boundaries = program.boundary_constraints();

        assert_eq!(boundaries.len(), 1);
        assert_eq!(boundaries[0].col_idx, 1);
    }

    #[test]
    fn mount_unlinked_keeps_columns_and_drops_endpoint() {
        let mut cx = Circuit::<F>::new("isolated_host", 16).unwrap();
        let mounted = cx.mount_unlinked(mini_def());

        let program = cx.compile().unwrap();

        assert_eq!(mounted.offset(), 0);
        assert_eq!(program.num_columns(), 2);
        assert!(program.permutation_checks().is_empty());
        assert_eq!(program.fixed_columns().len(), 1);
    }

    #[test]
    fn plain_columns_elide_expander() {
        let mut cx = Circuit::<F>::new("plain", 16).unwrap();
        cx.columns(3, ColumnType::B64);
        cx.column(ColumnType::Bit);

        let program = cx.compile().unwrap();

        assert!(program.virtual_expander().is_none());
        assert_eq!(program.num_columns(), 4);
        assert_eq!(program.column_layout(), program.virtual_column_layout());
    }

    #[test]
    fn publish_assigns_sequential_slots() {
        let mut cx = Circuit::<F>::new("slots", 16).unwrap();
        let val = cx.column(ColumnType::B32);

        let s0 = cx.publish(val, 3);
        let s1 = cx.publish(val, 5);

        assert_eq!((s0, s1), (0, 1));

        let program = cx.compile().unwrap();

        assert_eq!(program.num_public_inputs(), 2);

        let boundaries = program.boundary_constraints();
        assert_eq!(boundaries.len(), 2);
        assert_eq!(boundaries[0].target, BoundaryTarget::PublicInput(0));
        assert_eq!(boundaries[1].target, BoundaryTarget::PublicInput(1));
    }

    #[test]
    fn compile_rejects_witness_bus_selector() {
        let mut cx = Circuit::<F>::new("discipline", 16).unwrap();
        let key = cx.column(ColumnType::B32);
        let sel = cx.column(ColumnType::Bit);

        cx.bus("lone_bus", clocked_spec(key.index(), sel.index()));

        assert!(cx.compile().is_err());
    }

    #[test]
    fn compile_keeps_pinned_selector_unrooted() {
        let mut cx = Circuit::<F>::new("pinned", 16).unwrap();
        let key = cx.column(ColumnType::B32);
        let sel = cx.column(ColumnType::Bit);

        cx.fix(sel, FixedShape::Sparse(vec![(0, F::ONE)]));
        cx.bus("lone_bus", clocked_spec(key.index(), sel.index()));

        assert!(cx.compile().unwrap().constraint_ast().roots.is_empty());
    }

    #[test]
    fn compile_rejects_out_of_range_bus_source() {
        let mut cx = Circuit::<F>::new("oor", 16).unwrap();
        let sel = cx.column(ColumnType::Bit);

        cx.bus("bad_bus", clocked_spec(99, sel.index()));

        assert!(cx.compile().is_err());
    }

    #[test]
    fn mounted_expander_is_kept_and_offset() {
        let expander_def = {
            #[derive(Clone)]
            struct Packed {
                expander: VirtualExpander,
            }

            impl Air<F> for Packed {
                fn num_columns(&self) -> usize {
                    self.expander.num_virtual_columns()
                }

                fn column_layout(&self) -> &[ColumnType] {
                    &[ColumnType::B32, ColumnType::Bit]
                }

                fn virtual_expander(&self) -> Option<&VirtualExpander> {
                    Some(&self.expander)
                }

                fn constraint_ast(&self) -> ConstraintAst<F> {
                    ConstraintSystem::<F>::new().build()
                }
            }

            ChipletDef::from_air(&Packed {
                expander: VirtualExpander::new()
                    .expand_bits(1, ColumnType::B32)
                    .control_bits(1)
                    .build()
                    .unwrap(),
            })
            .unwrap()
        };

        let mut cx = Circuit::<F>::new("packed_host", 16).unwrap();

        let host = cx.column(ColumnType::B64);
        let mounted = cx.mount(expander_def);

        assert_eq!(host.index(), 0);
        assert_eq!(mounted.offset(), 1);
        assert_eq!(mounted.num_columns(), 33);

        let program = cx.compile().unwrap();

        assert!(program.virtual_expander().is_some());
        assert_eq!(program.num_columns(), 34);
        assert_eq!(program.virtual_column_layout()[0], ColumnType::B64);
        assert_eq!(program.virtual_column_layout()[1], ColumnType::Bit);
        assert_eq!(program.virtual_column_layout()[33], ColumnType::Bit);
    }

    #[test]
    fn mount_keeps_nested_inline_chiplets_on_def() {
        let inner = {
            let mut cx = Circuit::<F>::new("inner", 16).unwrap();
            let own = cx.column(ColumnType::B32);

            let cs = cx.cs();
            cs.constrain(cs.col(own.index()) * cs.col(own.index()));

            cx.mount(mini_def());
            cx.compile().unwrap()
        };

        let def = ChipletDef::from_air(&inner).unwrap();
        let nested_hints = vec![InlineKernelHint {
            chiplet_idx: 0,
            root_offset: 1,
            column_offset: 1,
        }];

        assert_eq!(def.inline_chiplet_kernels(), nested_hints);

        let bare = ChipletDef::<F>::from_wire(
            Air::<F>::name(&def),
            Air::<F>::num_columns(&def),
            def.constraint_ast(),
            def.column_layout().to_vec(),
            def.virtual_column_layout(),
            def.boundary_constraints(),
            Air::<F>::fixed_columns(&def),
            def.virtual_expander().cloned(),
            def.permutation_checks(),
            Vec::new(),
            Vec::new(),
        )
        .unwrap();

        let outer = |mounted_def: ChipletDef<F>| {
            let mut cx = Circuit::<F>::new("outer", 16).unwrap();
            let own = cx.column(ColumnType::B64);

            let cs = cx.cs();
            cs.constrain(cs.col(own.index()) * cs.col(own.index()));

            let mounted = cx.mount(mounted_def);

            (mounted, cx.compile().unwrap())
        };

        let (mounted, program) = outer(def);

        assert_eq!(mounted.physical(), PhysRange { start: 1, count: 3 });
        assert_eq!(
            program.inline_chiplet_kernels(),
            vec![InlineKernelHint {
                chiplet_idx: 0,
                root_offset: 1,
                column_offset: 1,
            }]
        );

        let inline_defs = Air::<F>::inline_chiplets(&program).unwrap();

        assert_eq!(inline_defs.len(), 1);
        assert_eq!(inline_defs[0].inline_hints(), nested_hints);

        let mut mini_ast = Air::<F>::constraint_ast(&MiniChiplet);
        mini_ast.arena.shift_cells(2);

        assert_eq!(
            program.constraint_ast().to_constraints()[2..],
            mini_ast.to_constraints()[..]
        );

        assert_eq!(
            program_id::<F, _>(&program).unwrap(),
            program_id::<F, _>(&outer(bare).1).unwrap()
        );

        let resnapshot = ChipletDef::from_air(&program).unwrap();

        assert_eq!(resnapshot.inline_defs()[0].inline_hints(), nested_hints);
    }

    #[test]
    fn reuse_views_match_hand_built_expander() {
        let mut cx = Circuit::<F>::new("views", 16).unwrap();

        let lanes = cx.pass_through(3, ColumnType::B64);

        cx.pass_through(2, ColumnType::B64);

        let flags = cx.schema(&[ColumnType::B16, ColumnType::B32]);
        let mounted = cx.mount(mini_def());

        let lane_bits = cx.reuse_expand_bits(cx.physical(lanes).unwrap().slice(1, 2));

        cx.reuse_expand_bits(cx.physical(flags).unwrap().slice(1, 1));
        cx.reuse_expand_bits(mounted.physical().slice(0, 1));
        cx.reuse_pass_through(&lane_bits);

        let program = cx.compile().unwrap();

        let hand = VirtualExpander::new()
            .pass_through(3, ColumnType::B64)
            .pass_through(2, ColumnType::B64)
            .pass_through(1, ColumnType::B16)
            .pass_through(1, ColumnType::B32)
            .pass_through(1, ColumnType::B32)
            .control_bits(1)
            .reuse_expand_bits(1, 2)
            .reuse_expand_bits(6, 1)
            .reuse_expand_bits(7, 1)
            .reuse_pass_through(1, 2)
            .build()
            .unwrap();

        let built = program.virtual_expander().unwrap();

        assert_eq!(built.expansion_entries(), hand.expansion_entries());
        assert_eq!(built.virtual_layout(), hand.virtual_layout());
        assert_eq!(program.column_layout().len(), hand.num_physical_columns());
    }

    #[test]
    fn physical_maps_whole_columns_only() {
        let mut cx = Circuit::<F>::new("physical", 16).unwrap();

        let packed = cx.expand_bits(1, ColumnType::B32);
        let pending = cx.columns(2, ColumnType::B64);

        assert_eq!(
            cx.physical(pending).unwrap(),
            PhysRange { start: 1, count: 2 }
        );

        assert!(cx.physical(packed.bits(0)).is_err());

        let view = cx.reuse_pass_through(&packed);

        assert_eq!(cx.physical(view).unwrap(), PhysRange { start: 0, count: 1 });
    }

    #[test]
    fn reuse_rejects_range_across_expander_entries() {
        let across_schema = {
            let mut cx = Circuit::<F>::new("across_schema", 16).unwrap();
            let flags = cx.schema(&[ColumnType::B16, ColumnType::B32]);

            cx.reuse_pass_through(cx.physical(flags).unwrap());
            cx.compile().err()
        };

        let across_mount = {
            let mut cx = Circuit::<F>::new("across_mount", 16).unwrap();
            let mounted = cx.mount(mini_def());

            cx.reuse_pass_through(mounted.physical());
            cx.compile().err()
        };

        let rejected = Some(errors::Error::Protocol {
            protocol: "virtual_expand",
            message: "reuse: source columns not found in any single fresh entry",
        });

        assert_eq!(across_schema, rejected);
        assert_eq!(across_mount, rejected);
    }

    #[test]
    fn compile_balances_ordered_bus_sides() {
        let responder = |calls| Server {
            calls,
            spec: ordered_service().respond(&[0], 1).unwrap(),
        };

        ordered_host(responder(2)).unwrap();

        assert!(rejected_by(
            ordered_host(responder(3)),
            "ordered bus sides emit different counts"
        ));
    }

    #[test]
    fn compile_rejects_witness_clock_on_ordered_bus() {
        let spec = PermutationCheckSpec::new(
            vec![(Source::Column(0), b"k_v"), (Source::Column(2), b"k_clk")],
            Some(1),
        )
        .with_clock_waiver("see circuit.rs: waived to reach the ordered-bus check");

        assert!(rejected_by(
            ordered_host(Server { calls: 2, spec }),
            "ordered bus endpoint has no EmitRank source"
        ));
    }

    #[test]
    fn program_id_binds_the_rank_side() {
        let program = |first, second| {
            let mut cx = Circuit::<F>::new("sides", 16).unwrap();

            let value = cx.column(ColumnType::B32);
            let sel = cx.column(ColumnType::Bit);

            cx.fix(sel, two_emit_calls(2));

            for side in [first, second] {
                cx.bus(
                    "svc",
                    PermutationCheckSpec::new(
                        vec![
                            (Source::Column(value.index()), b"k_v"),
                            (Source::EmitRank(side), EMIT_RANK_LABEL),
                        ],
                        Some(sel.index()),
                    ),
                );
            }

            program_id::<F, _>(&cx.compile().unwrap()).unwrap()
        };

        assert_ne!(
            program(Side::Request, Side::Response),
            program(Side::Response, Side::Request)
        );
    }

    #[test]
    fn attach_namespaced_renames_all_but_external_buses() {
        let server = Server {
            calls: 2,
            spec: ordered_service().respond(&[0], 1).unwrap(),
        };

        let mut cx = Circuit::<F>::new("namespaced", 16).unwrap();

        let value = cx.column(ColumnType::B32);
        let sel = cx.column(ColumnType::Bit);

        cx.fix(sel, two_emit_calls(2));
        cx.call(&ordered_service(), &[value], sel).unwrap();

        let defs = vec![ChipletDef::from_air(&server).unwrap(), mini_def()];

        cx.attach_namespaced("grp", defs, &["svc"]).unwrap();

        let ids: Vec<String> = cx
            .compile()
            .unwrap()
            .chiplet_defs()
            .unwrap()
            .iter()
            .flat_map(|def| def.permutation_checks())
            .map(|(id, _)| id)
            .collect();

        assert_eq!(ids, ["svc", "grp::mini_bus"]);
    }

    #[test]
    fn attach_namespaced_rejects_empty_and_reused_namespaces() {
        let mut cx = Circuit::<F>::new("twice", 16).unwrap();

        cx.attach_namespaced("grp", vec![mini_def()], &[]).unwrap();

        assert!(cx.attach_namespaced("grp", vec![mini_def()], &[]).is_err());
        assert!(cx.attach_namespaced("", vec![mini_def()], &[]).is_err());
    }

    #[test]
    fn attach_namespaced_rejects_nested_namespaces_and_unknown_external_ids() {
        let mut cx = Circuit::<F>::new("nested", 16).unwrap();

        assert_eq!(
            cx.attach_namespaced("a::b", vec![mini_def()], &[]).err(),
            Some(errors::Error::Protocol {
                protocol: "circuit",
                message: "namespace is empty, holds ':' or is already attached",
            })
        );
        assert_eq!(
            cx.attach_namespaced("grp", vec![mini_def()], &["svc"])
                .err(),
            Some(errors::Error::Protocol {
                protocol: "circuit",
                message: "external bus id names no bus of the attached tables",
            })
        );
    }

    #[test]
    fn bus_outside_namespace_cannot_carry_its_prefix() {
        let mut cx = Circuit::<F>::new("prefixed", 16).unwrap();

        let value = cx.column(ColumnType::B32);
        let sel = cx.column(ColumnType::Bit);

        cx.fix(sel, two_emit_calls(2));
        cx.bus("grp::mini_bus", clocked_spec(value.index(), sel.index()));

        cx.attach_namespaced("grp", vec![mini_def()], &[]).unwrap();

        assert_eq!(
            cx.compile().err(),
            Some(errors::Error::Protocol {
                protocol: "circuit",
                message: "bus outside a namespace carries its prefix",
            })
        );
    }

    #[test]
    fn program_id_matches_recorded_ids() {
        let recorded = match hekate_crypto::default_hasher_name() {
            "hekate_crypto::blake3::Blake3Hasher" => [
                "8d70847b0e25c3a49171941b42a6c4e14ff598bda6b6ff12261db5d8bd00fd8c",
                "975ef2a5553cb69ad20c96aa58087ef84ea4036f1eb419d2a2a1bd8d0bd23e3c",
            ],
            "hekate_crypto::sha256::Sha256Hasher" => [
                "0d9db26c44795e6399c71289f721467c8a448de6100286303577f7d906b61aaa",
                "626c2a1ab02f52142a0fac1c4df31dd5fd365e965c1fca49db0ada1bf3390bf2",
            ],
            "hekate_crypto::sha3::Sha3_256Hasher" => [
                "15c39c5fdf70661b460ff689d692a6007c7276465e02da320a804c00b34ea6bd",
                "fca651dc274b1856aea4dc2d816a95a807c15ba431233427deac3d6fbff5f219",
            ],
            "hekate_crypto::shake256::Shake256Hasher" => [
                "df8c5d0f7a93903a9c5774d0dcc8d4bc23e7ca391bf97d41d84c100b08a0bcb9a66ee2aaa5a4cf0a082fcdc427bfcc84cb1878184ac89c4d97dff742600eb603",
                "12d6e961ab5bce9b956113b154297fd5268d83906e2cc98231cd2fbbebfabf7e7567940644fd9eb26080188653b44f113a137cf3fbee59dbd0cfe7515cc7731f",
            ],
            other => panic!("no recorded ids for {other}"),
        };

        let ids =
            [true, false].map(|packed| program_id_hex::<F, _>(&digest_fixture(packed)).unwrap());

        assert_eq!(ids, recorded);
    }

    #[cfg(feature = "std")]
    #[test]
    fn cached_program_id_matches_digest() {
        for packed in [true, false] {
            let program = digest_fixture(packed);
            let unfilled = program.clone();
            let expected = program_id::<F, _>(&program).unwrap();

            assert_eq!(program.id.get(), None);
            assert_eq!(program.program_id(), expected);
            assert_eq!(program.id.get(), Some(&expected));

            let filled = program.clone();

            assert_eq!(filled.id.get(), Some(&expected));
            assert_eq!(filled.program_id(), expected);
            assert_eq!(unfilled.program_id(), expected);
        }
    }
}
