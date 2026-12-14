// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! A verifier pins a program by its id, the hash of one byte stream that writes
//! every table's layout, constraints, boundaries, buses and fixed columns.
//!
//! # Examples
//!
//! ```
//! # use hekate_core::trace::ColumnType;
//! # use hekate_math::Block256 as F;
//! # use hekate_program::circuit::Circuit;
//! # fn main() -> hekate_core::errors::Result<()> {
//! # let mut cx = Circuit::<F>::new("Tiny", 8)?;
//! # cx.schema(&[ColumnType::B32]);
//! # let program = cx.compile()?;
//! // The id a verifier pins for this program
//! let id = hekate_program::digest::program_id(&program)?;
//! assert_eq!(id, program.program_id());
//! # Ok(())
//! # }
//! ```

use crate::chiplet::ChipletDef;
use crate::constraint::{BoundaryTarget, ConstraintAst, ConstraintExpr, ExprId};
use crate::expander::ExpansionEntry;
use crate::permutation::{BusKind, PermutationCheckSpec, Side, Source};
use crate::{Air, FixedColumn, FixedShape, InlineKernelHint, Program};
use alloc::string::String;
use alloc::vec::Vec;
use hekate_core::errors;
use hekate_core::trace::ColumnType;
use hekate_crypto::{DefaultHasher, Hasher};
use hekate_math::TowerField;

/// Receiver of each full chunk `Absorb` buffers.
trait Sink {
    /// Takes a full chunk out of `buf`,
    /// or leaves it to keep the whole stream.
    fn flush(&mut self, buf: &mut Vec<u8>);
}

/// Chunk size only:
/// the byte stream, hence the digest, is independent of it.
const FLUSH_BYTES: usize = 64 * 1024;

/// A program's structural id, as wide as the build's policy hash.
pub type ProgramId = <DefaultHasher as Hasher>::Digest;

/// Hashes with the build's policy hash, as the transcript does.
struct Hashing(DefaultHasher);

impl Sink for Hashing {
    fn flush(&mut self, buf: &mut Vec<u8>) {
        self.0.update(buf.as_slice());
        buf.clear();
    }
}

/// Sink keeping the whole stream, for `program_preimage`.
struct Keeping;

impl Sink for Keeping {
    fn flush(&mut self, _: &mut Vec<u8>) {}
}

/// Buffers the canonical stream and hands each full chunk to its sink.
struct Absorb<S> {
    sink: S,
    buf: Vec<u8>,
}

impl Absorb<Hashing> {
    fn new() -> Self {
        Self {
            sink: Hashing(DefaultHasher::new()),
            buf: Vec::with_capacity(FLUSH_BYTES + 64),
        }
    }

    fn finalize(mut self) -> ProgramId {
        self.sink.0.update(&self.buf);

        self.sink.0.finalize()
    }
}

impl<S: Sink> Absorb<S> {
    fn update(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
        self.flush_if_full();
    }

    fn update_field<F: TowerField>(&mut self, v: &F) {
        let start = self.buf.len();

        self.buf.resize(start + v.serialized_size(), 0);

        v.serialize(&mut self.buf[start..])
            .expect("tail is serialized_size bytes long");

        self.flush_if_full();
    }

    fn flush_if_full(&mut self) {
        if self.buf.len() >= FLUSH_BYTES {
            self.sink.flush(&mut self.buf);
        }
    }
}

/// Deterministic structural ID. Witness-independent,
/// num_rows-independent. Same program shape -> same ID.
pub fn program_id<F: TowerField, P: Program<F>>(program: &P) -> errors::Result<ProgramId> {
    program_id_of(
        program,
        &program.chiplet_defs()?,
        &program.inline_chiplets()?,
    )
}

/// Hex-encoded `program_id` (two lowercase chars per byte, no prefix).
pub fn program_id_hex<F: TowerField, P: Program<F>>(program: &P) -> errors::Result<String> {
    const HEX: &[u8; 16] = b"0123456789abcdef";

    let id = program_id::<F, P>(program)?;
    let bytes = id.as_ref();

    let mut s = String::with_capacity(2 * bytes.len());
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0xf) as usize] as char);
    }

    Ok(s)
}

/// Computes `program_id` for a program whose chiplet definitions the
/// caller built already, failing where `ChipletDef::from_main_table` does.
pub fn program_id_of<F: TowerField, P: Program<F>>(
    program: &P,
    chiplet_defs: &[ChipletDef<F>],
    inline_chiplets: &[ChipletDef<F>],
) -> errors::Result<ProgramId> {
    let mut h = Absorb::new();
    absorb_of(&mut h, program, chiplet_defs, inline_chiplets)?;

    Ok(h.finalize())
}

/// Computes the id of the program these parts
/// describe, the one `program_id` gives for it.
pub fn program_id_from_parts<F: TowerField>(
    main: &ChipletDef<F>,
    num_public_inputs: usize,
    chiplet_defs: &[ChipletDef<F>],
    inline_chiplets: &[ChipletDef<F>],
    inline_kernels: &[InlineKernelHint],
) -> ProgramId {
    let mut h = Absorb::new();
    absorb_program(
        &mut h,
        main,
        num_public_inputs,
        chiplet_defs,
        inline_chiplets,
        inline_kernels,
    );

    h.finalize()
}

/// Writes the bytes `program_id` hashes, for
/// checkers that decode the program an id pins.
pub fn program_preimage<F: TowerField, P: Program<F>>(program: &P) -> errors::Result<Vec<u8>> {
    let mut h = Absorb {
        sink: Keeping,
        buf: Vec::new(),
    };

    absorb_of(
        &mut h,
        program,
        &program.chiplet_defs()?,
        &program.inline_chiplets()?,
    )?;

    Ok(h.buf)
}

fn absorb_of<F: TowerField, P: Program<F>, S: Sink>(
    h: &mut Absorb<S>,
    program: &P,
    chiplet_defs: &[ChipletDef<F>],
    inline_chiplets: &[ChipletDef<F>],
) -> errors::Result<()> {
    absorb_program(
        h,
        &ChipletDef::from_main_table(program)?,
        program.num_public_inputs(),
        chiplet_defs,
        inline_chiplets,
        &program.inline_chiplet_kernels(),
    );

    Ok(())
}

fn absorb_program<F: TowerField, S: Sink>(
    h: &mut Absorb<S>,
    main: &ChipletDef<F>,
    num_public_inputs: usize,
    chiplet_defs: &[ChipletDef<F>],
    inline_chiplets: &[ChipletDef<F>],
    inline_kernels: &[InlineKernelHint],
) {
    h.update(b"hekate-program-id-v2");

    let main_name = main.name();
    h.update(&(main_name.len() as u64).to_le_bytes());
    h.update(main_name.as_bytes());

    absorb_layout(h, main.column_layout());
    absorb_ast(h, main.ast());
    absorb_boundaries(h, main.boundaries());
    absorb_permutation_checks(h, &main.permutation_checks);

    h.update(&(chiplet_defs.len() as u64).to_le_bytes());

    for cd in chiplet_defs {
        absorb_chiplet_def(h, cd);
    }

    if let Some(exp) = main.virtual_expander() {
        h.update(&[1]);

        absorb_expander(h, exp);
    } else {
        h.update(&[0]);
    }

    absorb_fixed_columns(h, main.pins());

    h.update(&(main.num_columns() as u64).to_le_bytes());
    h.update(&(num_public_inputs as u64).to_le_bytes());

    absorb_inline_chiplets(h, inline_chiplets, inline_kernels);
}

fn absorb_chiplet_def<F: TowerField, S: Sink>(h: &mut Absorb<S>, cd: &ChipletDef<F>) {
    let name = Air::<F>::name(cd);

    h.update(&(name.len() as u64).to_le_bytes());
    h.update(name.as_bytes());

    absorb_layout(h, cd.column_layout());
    absorb_ast(h, cd.ast());
    absorb_boundaries(h, cd.boundaries());
    absorb_permutation_checks(h, &cd.permutation_checks);
    absorb_fixed_columns(h, cd.pins());

    if let Some(exp) = cd.virtual_expander() {
        h.update(&[1]);

        absorb_expander(h, exp);
    } else {
        h.update(&[0]);
    }
}

fn absorb_inline_chiplets<F: TowerField, S: Sink>(
    h: &mut Absorb<S>,
    inline_chiplets: &[ChipletDef<F>],
    inline_kernel_hints: &[InlineKernelHint],
) {
    h.update(&(inline_chiplets.len() as u64).to_le_bytes());

    for cd in inline_chiplets {
        absorb_chiplet_def(h, cd);
    }

    h.update(&(inline_kernel_hints.len() as u64).to_le_bytes());

    for hint in inline_kernel_hints {
        h.update(&(hint.chiplet_idx as u64).to_le_bytes());
        h.update(&(hint.root_offset as u64).to_le_bytes());
        h.update(&(hint.column_offset as u64).to_le_bytes());
    }
}

fn absorb_layout<S: Sink>(h: &mut Absorb<S>, layout: &[ColumnType]) {
    h.update(&(layout.len() as u64).to_le_bytes());

    for ct in layout {
        h.update(&[column_type_tag(*ct)]);
    }
}

fn absorb_ast<F: TowerField, S: Sink>(h: &mut Absorb<S>, ast: &ConstraintAst<F>) {
    h.update(&(ast.arena.len() as u64).to_le_bytes());

    for i in 0..ast.arena.len() {
        absorb_expr(h, ast.arena.get(ExprId(i as u32)));
    }

    h.update(&(ast.roots.len() as u64).to_le_bytes());

    for root in &ast.roots {
        h.update(&root.0.to_le_bytes());
    }
}

fn absorb_expr<F: TowerField, S: Sink>(h: &mut Absorb<S>, expr: &ConstraintExpr<F>) {
    match expr {
        ConstraintExpr::Cell(cell) => {
            h.update(&[0]);
            h.update(&(cell.col_idx as u32).to_le_bytes());
            h.update(&[cell.next_row as u8]);
        }
        ConstraintExpr::Const(val) => {
            h.update(&[1]);
            h.update_field(val);
        }
        ConstraintExpr::Add(l, r) => {
            h.update(&[2]);
            h.update(&l.0.to_le_bytes());
            h.update(&r.0.to_le_bytes());
        }
        ConstraintExpr::Mul(l, r) => {
            h.update(&[3]);
            h.update(&l.0.to_le_bytes());
            h.update(&r.0.to_le_bytes());
        }
        ConstraintExpr::Scale(scalar, child) => {
            h.update(&[4]);
            h.update_field(scalar);
            h.update(&child.0.to_le_bytes());
        }
        ConstraintExpr::Sum(children) => {
            h.update(&[5]);
            h.update(&(children.len() as u64).to_le_bytes());

            for c in children {
                h.update(&c.0.to_le_bytes());
            }
        }
    }
}

fn absorb_boundaries<F: TowerField, S: Sink>(
    h: &mut Absorb<S>,
    boundaries: &[crate::constraint::BoundaryConstraint<F>],
) {
    h.update(&(boundaries.len() as u64).to_le_bytes());

    for bc in boundaries {
        h.update(&(bc.col_idx as u64).to_le_bytes());
        h.update(&(bc.row_idx as u64).to_le_bytes());

        match &bc.target {
            BoundaryTarget::PublicInput(idx) => {
                h.update(&[0]);
                h.update(&(*idx as u64).to_le_bytes());
            }
            BoundaryTarget::Constant(v) => {
                h.update(&[1]);
                h.update_field(v);
            }
        }
    }
}

fn absorb_fixed_columns<F: TowerField, S: Sink>(h: &mut Absorb<S>, fixed: &[FixedColumn<F>]) {
    h.update(&(fixed.len() as u64).to_le_bytes());

    for fc in fixed {
        h.update(&(fc.col_idx as u64).to_le_bytes());

        match &fc.shape {
            FixedShape::LastRow => h.update(&[0]),
            FixedShape::FirstRow => h.update(&[1]),
            FixedShape::Custom(bits) => {
                h.update(&[2]);
                h.update(&(bits.len() as u64).to_le_bytes());

                for &b in bits {
                    h.update(&[b as u8]);
                }
            }
            FixedShape::Periodic { period, values } => {
                h.update(&[3]);
                h.update(&(*period as u64).to_le_bytes());
                h.update(&(values.len() as u64).to_le_bytes());

                for v in values {
                    h.update_field(v);
                }
            }
            FixedShape::Sparse(entries) => {
                h.update(&[4]);
                h.update(&(entries.len() as u64).to_le_bytes());

                for (row, v) in entries {
                    h.update(&(*row as u64).to_le_bytes());
                    h.update_field(v);
                }
            }
            FixedShape::Dense(values) => {
                h.update(&[5]);
                h.update(&(values.len() as u64).to_le_bytes());

                for v in values {
                    h.update_field(v);
                }
            }
            FixedShape::Cadence {
                stride,
                count,
                origin,
                values,
            } => {
                h.update(&[6]);
                h.update(&(*stride as u64).to_le_bytes());
                h.update(&(*count as u64).to_le_bytes());
                h.update(&(*origin as u64).to_le_bytes());
                h.update(&(values.len() as u64).to_le_bytes());

                for v in values {
                    h.update_field(v);
                }
            }
            FixedShape::Segments(segments) => {
                h.update(&[7]);
                h.update(&(segments.len() as u64).to_le_bytes());

                for seg in segments {
                    h.update(&(seg.stride as u64).to_le_bytes());
                    h.update(&(seg.count as u64).to_le_bytes());
                    h.update(&(seg.origin as u64).to_le_bytes());
                    h.update(&(seg.values.len() as u64).to_le_bytes());

                    for v in &seg.values {
                        h.update_field(v);
                    }
                }
            }
        }
    }
}

fn absorb_permutation_checks<S: Sink>(
    h: &mut Absorb<S>,
    checks: &[(String, PermutationCheckSpec)],
) {
    h.update(&(checks.len() as u64).to_le_bytes());

    for (bus_id, spec) in checks {
        h.update(&(bus_id.len() as u64).to_le_bytes());
        h.update(bus_id.as_bytes());

        absorb_perm_spec(h, spec);
    }
}

fn absorb_perm_spec<S: Sink>(h: &mut Absorb<S>, spec: &PermutationCheckSpec) {
    h.update(&[match spec.kind {
        BusKind::Permutation => 0,
        BusKind::Lookup => 1,
    }]);

    h.update(&(spec.sources.len() as u64).to_le_bytes());

    for (source, label) in &spec.sources {
        absorb_source(h, source);

        h.update(&(label.len() as u64).to_le_bytes());
        h.update(label);
    }

    match spec.selector {
        Some(sel) => {
            h.update(&[1]);
            h.update(&(sel as u64).to_le_bytes());
        }
        None => h.update(&[0]),
    }

    match spec.recv_selector {
        Some(sel) => {
            h.update(&[1]);
            h.update(&(sel as u64).to_le_bytes());
        }
        None => h.update(&[0]),
    }

    match spec.clock_waiver.as_deref() {
        Some(reason) => {
            h.update(&[1]);
            h.update(&(reason.len() as u64).to_le_bytes());
            h.update(reason.as_bytes());
        }
        None => h.update(&[0]),
    }
}

fn absorb_source<S: Sink>(h: &mut Absorb<S>, source: &Source) {
    match source {
        Source::Column(idx) => {
            h.update(&[0]);
            h.update(&(*idx as u64).to_le_bytes());
        }
        Source::Columns(indices) => {
            h.update(&[1]);
            h.update(&(indices.len() as u64).to_le_bytes());

            for idx in indices {
                h.update(&(*idx as u64).to_le_bytes());
            }
        }
        Source::RowIndexLeBytes(n) => {
            h.update(&[2]);
            h.update(&(*n as u64).to_le_bytes());
        }
        Source::Const(val) => {
            h.update(&[3]);
            h.update(&val.to_le_bytes());
        }
        Source::RowIndexByte(n) => {
            h.update(&[4]);
            h.update(&(*n as u64).to_le_bytes());
        }
        Source::PhaseColumn(idx) => {
            h.update(&[5]);
            h.update(&(*idx as u64).to_le_bytes());
        }
        Source::EmitRank(side) => {
            h.update(&[6]);
            h.update(&[match side {
                Side::Request => 0,
                Side::Response => 1,
            }]);
        }
    }
}

fn absorb_expander<S: Sink>(h: &mut Absorb<S>, exp: &crate::expander::VirtualExpander) {
    let entries = exp.expansion_entries();
    h.update(&(entries.len() as u64).to_le_bytes());

    for entry in &entries {
        match *entry {
            ExpansionEntry::ExpandBits { count, storage } => {
                h.update(&[0]);
                h.update(&(count as u64).to_le_bytes());
                h.update(&[column_type_tag(storage)]);
            }
            ExpansionEntry::PassThrough { count, storage } => {
                h.update(&[1]);
                h.update(&(count as u64).to_le_bytes());
                h.update(&[column_type_tag(storage)]);
            }
            ExpansionEntry::ControlBits { count } => {
                h.update(&[2]);
                h.update(&(count as u64).to_le_bytes());
            }
            ExpansionEntry::ReusePassThrough {
                phy_col_start,
                count,
                storage,
            } => {
                h.update(&[3]);
                h.update(&(phy_col_start as u64).to_le_bytes());
                h.update(&(count as u64).to_le_bytes());
                h.update(&[column_type_tag(storage)]);
            }
            ExpansionEntry::ReuseExpandBits {
                phy_col_start,
                count,
                storage,
            } => {
                h.update(&[4]);
                h.update(&(phy_col_start as u64).to_le_bytes());
                h.update(&(count as u64).to_le_bytes());
                h.update(&[column_type_tag(storage)]);
            }
        }
    }
}

fn column_type_tag(ct: ColumnType) -> u8 {
    match ct {
        ColumnType::Bit => 0,
        ColumnType::B8 => 1,
        ColumnType::B16 => 2,
        ColumnType::B32 => 3,
        ColumnType::B64 => 4,
        ColumnType::B128 => 5,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn buffering_does_not_move_digest() {
        let fields: Vec<Vec<u8>> = (0..FLUSH_BYTES / 4 + 17)
            .map(|i| (i as u32).to_le_bytes().to_vec())
            .collect();

        let mut buffered = Absorb::new();
        let mut direct = DefaultHasher::new();

        for field in &fields {
            buffered.update(field);
            direct.update(field);
        }

        assert_eq!(buffered.finalize(), direct.finalize());
    }
}
