// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! [`preflight()`] checks a witness against its program before you spend
//! a proof on it, and its report names every constraint, boundary cell,
//! fixed column and bus that fails. It evaluates each constraint on every
//! row of the trace and checks that each bus balances between tables.
//!
//! A clean report says that the trace meets the constraints you wrote.
//! One you left out never fails, and `hekate-scribble` looks for those.
//!
//! # Examples
//!
//! ```
//! use hekate_core::trace::{ColumnType, TraceBuilder};
//! use hekate_math::{Block32, Block256 as F};
//! use hekate_program::circuit::Circuit;
//! use hekate_program::{ProgramInstance, ProgramWitness};
//! use hekate_sdk::preflight;
//!
//! # fn main() -> hekate_core::errors::Result<()> {
//! // On each of four rows SUM is A + B, and + is XOR in a binary field
//! let layout = [ColumnType::B32; 3];
//! let mut cx = Circuit::<F>::new("XorSum", 4)?;
//! cx.schema(&layout);
//!
//! let cs = cx.cs();
//! cs.constrain_named("sum", cs.col(0) + cs.col(1) + cs.col(2));
//!
//! let program = cx.compile()?;
//! let instance = ProgramInstance::new(4, vec![]);
//!
//! // A is the row index, B is 5, and row 2 holds the sum given
//! let check = |sum: u32| {
//!     let mut trace = TraceBuilder::new(&layout, 2)?;
//!     for (row, sum) in [5, 4, sum, 6].into_iter().enumerate() {
//!         trace.set_b32(0, row, Block32(row as u32))?;
//!         trace.set_b32(1, row, Block32(5))?;
//!         trace.set_b32(2, row, Block32(sum))?;
//!     }
//!
//!     preflight(&program, &instance, &ProgramWitness::new(trace.build()))
//! };
//!
//! let report = check(7)?;
//! assert!(report.is_clean(), "{report}");
//!
//! // A wrong sum fails its constraint, by name and on its row
//! let report = check(0)?;
//! let violation = &report.constraint_violations[0];
//!
//! assert_eq!((violation.label, violation.row_idx), (Some("sum"), 2));
//! # Ok(())
//! # }
//! ```

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use core::ops::Range;
use hashbrown::HashMap;
use hekate_core::errors;
use hekate_core::poly::PolyVariant;
use hekate_core::trace::{Trace, TraceColumn, TraceCompatibleField};
use hekate_math::{Flat, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::constraint::ConstraintAst;
use hekate_program::permutation::{
    BusKind, PermutationCheckSpec, RankClock, RankTable, Source, TableHeight, bus_tag, rank_clocks,
};
use hekate_program::{
    Air, FixedColumn, Program, ProgramInstance, ProgramWitness, validate_fixed_columns,
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

pub mod baseline;

const MAX_REPORTED_MISMATCH_ROWS: usize = 32;
const BUS_CHUNK_ROWS: usize = 1 << 12;

const FMT_MAX_ROW_PREVIEW: usize = 8;
const FMT_MAX_MISMATCH_PREVIEW: usize = 16;

/// The failing constraints and fixed cells of one table.
type AirViolations<F> = (Vec<ConstraintViolation<F>>, Vec<FixedColumnViolation<F>>);

/// The label and the failing rows of each constraint, by its table and its index there.
type GroupedConstraintRows = BTreeMap<(TableId, usize), (Option<&'static str>, Vec<usize>)>;

/// A constraint that is not zero on one row of a table.
pub struct ConstraintViolation<F> {
    /// The table the constraint belongs to.
    pub table: TableId,

    /// The constraint's index among the roots of the table's `ConstraintAst`.
    pub constraint_idx: usize,

    /// The name `constrain_named` gave it, `None` for an unnamed one.
    pub label: Option<&'static str>,

    /// The failing row. The wrong cell is on this row or on the next.
    pub row_idx: usize,

    /// The value the constraint takes there.
    pub value: Flat<F>,
}

/// A cell that differs from the value a boundary constraint pins it to.
pub struct BoundaryViolation<F> {
    /// The table the cell belongs to.
    pub table: TableId,

    /// The index of the boundary constraint in the table's list.
    pub bc_idx: usize,

    /// The cell's row.
    pub row_idx: usize,

    /// The cell's virtual column.
    pub col_idx: usize,

    /// The value the trace holds.
    pub actual: Flat<F>,

    /// The pinned value, a constant or a public input.
    pub expected: Flat<F>,
}

/// A cell of a fixed column that differs from the column's shape.
pub struct FixedColumnViolation<F> {
    /// The table the cell belongs to.
    pub table: TableId,

    /// The index of the pin in the table's `fixed_columns()`.
    pub pin_idx: usize,

    /// The fixed column, by its virtual index.
    pub col_idx: usize,

    /// The cell's row.
    pub row_idx: usize,

    /// The value the trace holds.
    pub actual: Flat<F>,

    /// The value the shape has on this row.
    pub expected: Flat<F>,
}

/// A bus that fails, with its endpoints and the reasons.
pub struct BusDiagnostic<F> {
    /// The id all the endpoints share.
    pub bus_id: String,

    /// The kind the first endpoint declares.
    pub kind: BusKind,

    /// One entry per bus spec, the main table's first.
    pub endpoints: Vec<BusEndpoint<F>>,

    /// The endpoints' claimed sums fail to cancel,
    /// and some key of one side has no match on the other.
    pub bus_imbalance: bool,

    /// The first rows where the endpoints of a `Lookup` bus differ.
    /// A `Permutation` bus matches keys in any order and leaves it empty.
    pub mismatching_rows: Vec<usize>,

    /// The endpoints declare different kinds.
    pub kind_conflict: bool,

    /// For each endpoint whose row-index clock is too narrow for the trace,
    /// its table and two emitting rows that share a clock value.
    pub clock_collisions: Vec<(TableId, usize, usize)>,

    /// No endpoint emits on any row. The bus balances and checks nothing.
    pub inert: bool,
}

impl<F> BusDiagnostic<F> {
    /// Tests whether any check of the bus failed.
    pub fn has_failures(&self) -> bool {
        self.bus_imbalance
            || self.kind_conflict
            || self.inert
            || !self.mismatching_rows.is_empty()
            || !self.clock_collisions.is_empty()
    }
}

/// One end of a bus, a single bus spec of one table.
pub struct BusEndpoint<F> {
    /// The table that declares the spec.
    pub source: TableId,

    /// The table's height.
    pub row_count: usize,

    /// The number of rows that emit, whose selector is not zero.
    pub active_rows: usize,

    /// The product of `γ + key` over the emitting rows, shown for
    /// comparison. Only `claimed_sum` decides whether a bus balances.
    pub product: Flat<F>,

    /// The sum of `selector / (γ + key)` over the emitting rows.
    /// A bus balances when its endpoints' sums add up to zero.
    pub claimed_sum: Flat<F>,
}

/// A table of the program, the main trace or one of its chiplets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TableId {
    /// The main trace.
    Main,

    /// The chiplet at this index of `chiplet_defs`.
    Chiplet(usize),
}

impl fmt::Display for TableId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TableId::Main => f.write_str("Main"),
            TableId::Chiplet(i) => write!(f, "Chiplet {}", i),
        }
    }
}

/// One of the checks preflight runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Check {
    /// Every constraint is zero on every row.
    Constraint,

    /// Every boundary cell holds its pinned value.
    Boundary,

    /// Every bus passes all the checks of a [`BusDiagnostic`].
    Bus,

    /// Every fixed column follows its shape.
    FixedColumn,
}

/// Everything preflight found wrong with a witness, readable
/// as fields or printed as text. A clean report has no entries.
pub struct PreflightReport<F> {
    /// One entry per failing constraint and row.
    pub constraint_violations: Vec<ConstraintViolation<F>>,

    /// One entry per boundary cell that holds another value.
    pub boundary_violations: Vec<BoundaryViolation<F>>,

    /// One entry per fixed column cell off its shape.
    pub fixed_column_violations: Vec<FixedColumnViolation<F>>,

    /// One entry per failing bus.
    pub bus_diagnostics: Vec<BusDiagnostic<F>>,
}

impl<F> PreflightReport<F> {
    /// Starts an empty report, which the `check_*` functions add to.
    pub fn new() -> Self {
        Self {
            constraint_violations: Vec::new(),
            boundary_violations: Vec::new(),
            fixed_column_violations: Vec::new(),
            bus_diagnostics: Vec::new(),
        }
    }

    /// Tests whether every check passed.
    pub fn is_clean(&self) -> bool {
        self.first_failure().is_none()
    }

    /// Names the first check that failed, in the order [`Check`] lists them.
    pub fn first_failure(&self) -> Option<Check> {
        if !self.constraint_violations.is_empty() {
            Some(Check::Constraint)
        } else if !self.boundary_violations.is_empty() {
            Some(Check::Boundary)
        } else if !self.bus_diagnostics.is_empty() {
            Some(Check::Bus)
        } else if !self.fixed_column_violations.is_empty() {
            Some(Check::FixedColumn)
        } else {
            None
        }
    }
}

impl<F> Default for PreflightReport<F> {
    fn default() -> Self {
        Self::new()
    }
}

/// Evaluates every constraint and fixed column of one table
/// on every row, and adds each violation to `report`.
pub fn check_air_constraints<F, P, T>(
    air: &P,
    trace: &T,
    table: TableId,
    report: &mut PreflightReport<F>,
) -> errors::Result<()>
where
    F: TraceCompatibleField,
    P: Air<F>,
    T: Trace,
{
    let (mut constraints, mut pins) = collect_air_violations(air, trace, table, None)?;

    report.constraint_violations.append(&mut constraints);
    report.fixed_column_violations.append(&mut pins);

    Ok(())
}

/// Evaluates every constraint and fixed column of one table on `rows` alone.
///
/// # Errors
/// A row at or past the trace height.
pub fn check_air_rows<F, P, T>(
    air: &P,
    trace: &T,
    table: TableId,
    rows: &[usize],
    report: &mut PreflightReport<F>,
) -> errors::Result<()>
where
    F: TraceCompatibleField,
    P: Air<F>,
    T: Trace,
{
    let num_rows = trace.num_rows()?;

    let mut sorted = rows.to_vec();
    sorted.sort_unstable();
    sorted.dedup();

    if let Some(&row_idx) = sorted.last()
        && row_idx >= num_rows
    {
        return Err(hekate_core::trace::Error::RowIndexOutOfBounds { row_idx, num_rows }.into());
    }

    let (mut constraints, mut pins) = collect_air_violations(air, trace, table, Some(&sorted))?;

    report.constraint_violations.append(&mut constraints);
    report.fixed_column_violations.append(&mut pins);

    Ok(())
}

/// Buffers reused from row to row while a table is evaluated.
struct RowScratch<F: TowerField> {
    current_row: Vec<Flat<F>>,
    next_row: Vec<Flat<F>>,
    eval_buf: Vec<Flat<F>>,
    row_bytes: Vec<u8>,
}

impl<F: TowerField> RowScratch<F> {
    fn new(num_virtual_cols: usize, ast_arena_len: usize, phys_row_bytes: usize) -> Self {
        Self {
            current_row: Vec::with_capacity(num_virtual_cols),
            next_row: Vec::with_capacity(num_virtual_cols),
            eval_buf: Vec::with_capacity(ast_arena_len),
            row_bytes: Vec::with_capacity(phys_row_bytes),
        }
    }
}

/// Evaluates the constraints and fixed columns of one table on one row.
/// The constraints read what a fixed cell of that row should hold.
#[allow(clippy::too_many_arguments)]
fn evaluate_air_row<F, P, T>(
    air: &P,
    trace: &T,
    table: TableId,
    ast: &ConstraintAst<F>,
    consts: &[Flat<F>],
    pins: &[FixedColumn<F>],
    num_virtual_cols: usize,
    has_virtual_expansion: bool,
    num_rows: usize,
    row_idx: usize,
    scratch: &mut RowScratch<F>,
    constraints_out: &mut Vec<ConstraintViolation<F>>,
    pins_out: &mut Vec<FixedColumnViolation<F>>,
) -> errors::Result<()>
where
    F: TraceCompatibleField,
    P: Air<F>,
    T: Trace,
{
    let zero = Flat::from_raw(F::ZERO);

    scratch.current_row.clear();
    scratch.next_row.clear();

    let next_idx = (row_idx + 1) % num_rows;
    let columns = trace.columns();

    if has_virtual_expansion {
        extract_row_bytes(columns, row_idx, &mut scratch.row_bytes);
        air.parse_virtual_row(&scratch.row_bytes, &mut scratch.current_row);

        extract_row_bytes(columns, next_idx, &mut scratch.row_bytes);
        air.parse_virtual_row(&scratch.row_bytes, &mut scratch.next_row);
    } else {
        for col in 0..num_virtual_cols {
            scratch
                .current_row
                .push(trace.get_element::<F>(col, row_idx)?);
        }

        for col in 0..num_virtual_cols {
            scratch
                .next_row
                .push(trace.get_element::<F>(col, next_idx)?);
        }
    }

    let num_vars = num_rows.trailing_zeros() as usize;

    for (pin_idx, pin) in pins.iter().enumerate() {
        let actual = scratch.current_row[pin.col_idx];
        let expected = pin.shape.value_at_row(row_idx, num_vars);

        if actual != expected {
            pins_out.push(FixedColumnViolation {
                table,
                pin_idx,
                col_idx: pin.col_idx,
                row_idx,
                actual,
                expected,
            });
        }

        scratch.current_row[pin.col_idx] = expected;
    }

    ast.evaluate_into(
        consts,
        &scratch.current_row,
        &scratch.next_row,
        &mut scratch.eval_buf,
    );

    for (ci, root) in ast.roots.iter().enumerate() {
        let val = scratch.eval_buf[root.0 as usize];
        if val != zero {
            let label = ast.labels.get(ci).copied().flatten();
            constraints_out.push(ConstraintViolation {
                table,
                constraint_idx: ci,
                label,
                row_idx,
                value: val,
            });
        }
    }

    Ok(())
}

/// Evaluates one table on `rows`, or on every row if `rows` is `None`.
fn collect_air_violations<F, P, T>(
    air: &P,
    trace: &T,
    table: TableId,
    rows: Option<&[usize]>,
) -> errors::Result<AirViolations<F>>
where
    F: TraceCompatibleField,
    P: Air<F>,
    T: Trace,
{
    let num_rows = trace.num_rows()?;
    let num_vars = num_rows.trailing_zeros() as usize;
    let num_virtual_cols = air.num_columns();

    let ast = air.constraint_ast();
    let pins = air.fixed_columns();

    validate_fixed_columns(&pins, air.virtual_column_layout(), Some(num_vars))?;

    if ast.roots.is_empty() && pins.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }

    let has_virtual_expansion = air.virtual_expander().is_some();
    let phys_row_bytes: usize = if has_virtual_expansion {
        air.column_layout().iter().map(|c| c.byte_size()).sum()
    } else {
        0
    };

    let ast_arena_len = ast.arena.len();
    let consts = ast.precompute_hardware_consts();

    if let Some(rows) = rows {
        let mut scratch = RowScratch::<F>::new(num_virtual_cols, ast_arena_len, phys_row_bytes);
        let mut constraints: Vec<ConstraintViolation<F>> = Vec::new();
        let mut pin_violations: Vec<FixedColumnViolation<F>> = Vec::new();

        for &row_idx in rows {
            evaluate_air_row(
                air,
                trace,
                table,
                &ast,
                &consts,
                &pins,
                num_virtual_cols,
                has_virtual_expansion,
                num_rows,
                row_idx,
                &mut scratch,
                &mut constraints,
                &mut pin_violations,
            )?;
        }

        return Ok((constraints, pin_violations));
    }

    #[cfg(not(feature = "parallel"))]
    {
        let mut scratch = RowScratch::<F>::new(num_virtual_cols, ast_arena_len, phys_row_bytes);
        let mut constraints: Vec<ConstraintViolation<F>> = Vec::new();
        let mut pin_violations: Vec<FixedColumnViolation<F>> = Vec::new();

        for row_idx in 0..num_rows {
            evaluate_air_row(
                air,
                trace,
                table,
                &ast,
                &consts,
                &pins,
                num_virtual_cols,
                has_virtual_expansion,
                num_rows,
                row_idx,
                &mut scratch,
                &mut constraints,
                &mut pin_violations,
            )?;
        }

        Ok((constraints, pin_violations))
    }

    #[cfg(feature = "parallel")]
    {
        let chunks: errors::Result<Vec<AirViolations<F>>> = (0..num_rows)
            .into_par_iter()
            .try_fold(
                || {
                    (
                        RowScratch::<F>::new(num_virtual_cols, ast_arena_len, phys_row_bytes),
                        Vec::<ConstraintViolation<F>>::new(),
                        Vec::<FixedColumnViolation<F>>::new(),
                    )
                },
                |(mut scratch, mut cs, mut ps), row_idx| {
                    evaluate_air_row(
                        air,
                        trace,
                        table,
                        &ast,
                        &consts,
                        &pins,
                        num_virtual_cols,
                        has_virtual_expansion,
                        num_rows,
                        row_idx,
                        &mut scratch,
                        &mut cs,
                        &mut ps,
                    )?;

                    Ok((scratch, cs, ps))
                },
            )
            .map(|res| res.map(|(_scratch, cs, ps)| (cs, ps)))
            .collect();

        let mut constraints: Vec<ConstraintViolation<F>> = Vec::new();
        let mut pin_violations: Vec<FixedColumnViolation<F>> = Vec::new();

        for (chunk_cs, chunk_ps) in chunks? {
            constraints.extend(chunk_cs);
            pin_violations.extend(chunk_ps);
        }

        Ok((constraints, pin_violations))
    }
}

/// Packs one row of `columns` into `buf`, as `Air::parse_virtual_row` reads it.
pub fn extract_row_bytes(columns: &[TraceColumn], row_idx: usize, buf: &mut Vec<u8>) {
    buf.clear();

    for col in columns {
        match col {
            TraceColumn::Bit(v) => buf.push(v[row_idx].get()),
            TraceColumn::B8(v) => buf.push(v[row_idx].into_raw().0),
            TraceColumn::B16(v) => buf.extend_from_slice(&v[row_idx].into_raw().0.to_le_bytes()),
            TraceColumn::B32(v) => buf.extend_from_slice(&v[row_idx].into_raw().0.to_le_bytes()),
            TraceColumn::B64(v) => buf.extend_from_slice(&v[row_idx].into_raw().0.to_le_bytes()),
            TraceColumn::B128(v) => buf.extend_from_slice(&v[row_idx].into_raw().0.to_le_bytes()),
        }
    }
}

/// Compares every boundary cell of one table with its constant
/// or public input, and adds each difference to `report`.
pub fn check_boundary_constraints<F, P, T>(
    air: &P,
    instance: &ProgramInstance<F>,
    trace: &T,
    table: TableId,
    report: &mut PreflightReport<F>,
) -> errors::Result<()>
where
    F: TraceCompatibleField,
    P: Air<F>,
    T: Trace,
{
    let bcs = air.boundary_constraints();
    if bcs.is_empty() {
        return Ok(());
    }

    let num_virtual = air.num_columns();
    let num_rows = trace.num_rows()?;
    let has_expansion = air.virtual_expander().is_some();
    let columns = trace.columns();

    let (mut row_bytes, mut virtual_row) = if has_expansion {
        let phys_row_bytes: usize = air.column_layout().iter().map(|c| c.byte_size()).sum();
        (
            Vec::<u8>::with_capacity(phys_row_bytes),
            Vec::<Flat<F>>::with_capacity(num_virtual),
        )
    } else {
        (Vec::new(), Vec::new())
    };

    for (bc_idx, bc) in bcs.iter().enumerate() {
        if bc.col_idx >= num_virtual {
            return Err(errors::Error::Protocol {
                protocol: "boundary",
                message: "boundary col_idx out of range",
            });
        }

        if bc.row_idx >= num_rows {
            return Err(errors::Error::Protocol {
                protocol: "boundary",
                message: "boundary row_idx exceeds trace height",
            });
        }

        let actual: Flat<F> = if has_expansion {
            extract_row_bytes(columns, bc.row_idx, &mut row_bytes);
            virtual_row.clear();
            air.parse_virtual_row(&row_bytes, &mut virtual_row);

            virtual_row[bc.col_idx]
        } else {
            trace.get_element(bc.col_idx, bc.row_idx)?
        };

        let expected = bc.resolve_target(instance).unwrap_or(F::ZERO).to_hardware();

        if actual != expected {
            report.boundary_violations.push(BoundaryViolation {
                table,
                bc_idx,
                row_idx: bc.row_idx,
                col_idx: bc.col_idx,
                actual,
                expected,
            });
        }
    }

    Ok(())
}

/// Checks the constraints, fixed columns and boundary
/// cells of every chiplet against its own trace.
pub fn check_chiplet_constraints<F>(
    chiplet_defs: &[ChipletDef<F>],
    chiplet_traces: &[hekate_core::trace::ColumnTrace],
    report: &mut PreflightReport<F>,
) -> errors::Result<()>
where
    F: TraceCompatibleField,
{
    let empty_instance = ProgramInstance::<F>::new(1, vec![]);

    for (idx, (def, trace)) in chiplet_defs.iter().zip(chiplet_traces.iter()).enumerate() {
        check_boundary_constraints(def, &empty_instance, trace, TableId::Chiplet(idx), report)?;
    }

    #[cfg(not(feature = "parallel"))]
    {
        for (idx, (def, trace)) in chiplet_defs.iter().zip(chiplet_traces.iter()).enumerate() {
            check_air_constraints(def, trace, TableId::Chiplet(idx), report)?;
        }
    }

    #[cfg(feature = "parallel")]
    {
        let per_chiplet: Vec<errors::Result<AirViolations<F>>> = chiplet_defs
            .par_iter()
            .zip(chiplet_traces.par_iter())
            .enumerate()
            .map(|(idx, (def, trace))| {
                collect_air_violations(def, trace, TableId::Chiplet(idx), None)
            })
            .collect();

        for result in per_chiplet {
            let (cs, ps) = result?;
            report.constraint_violations.extend(cs);
            report.fixed_column_violations.extend(ps);
        }
    }

    Ok(())
}

// =================================================================
// BUS MULTISET DIAGNOSTIC
// =================================================================

/// An evaluated endpoint, waiting for the others of its bus.
struct BusEndpointAccum<F> {
    /// The table that declares the spec.
    source: TableId,

    /// The kind the spec declares.
    kind: BusKind,

    /// The table's height.
    row_count: usize,

    /// The number of rows that emit.
    active_rows: usize,

    /// The product of `γ + key` over the emitting rows.
    product: Flat<F>,

    /// The sum of `selector / (γ + key)` over the emitting rows.
    claimed_sum: Flat<F>,

    /// The `h` of every row, empty unless `kind` is `Lookup`.
    h_rows: Vec<Flat<F>>,

    /// Two emitting rows that share a clock value, if there are any.
    clock_collision: Option<(usize, usize)>,
}

/// What evaluating one endpoint over its whole table gives.
struct EndpointStats<F> {
    product: Flat<F>,
    claimed_sum: Flat<F>,
    row_count: usize,
    active_rows: usize,
    h_rows: Vec<Flat<F>>,
    clock_collision: Option<(usize, usize)>,
}

/// The columns of one table as its bus specs read them,
/// through the table's expander if it has one.
enum BusColumns<'a, F: TraceCompatibleField, T> {
    Virtual(Vec<PolyVariant<'a, F>>),
    Physical(&'a T),
}

impl<'a, F: TraceCompatibleField, T: Trace> BusColumns<'a, F, T> {
    fn new<A: Air<F>>(air: &A, trace: &'a T) -> errors::Result<Self> {
        match air.virtual_expander() {
            Some(expander) => Ok(Self::Virtual(expander.expand_variants(trace, 0)?)),
            None => Ok(Self::Physical(trace)),
        }
    }

    fn get(&self, col: usize, row: usize) -> errors::Result<Flat<F>> {
        match self {
            Self::Virtual(variants) => {
                let variant = variants.get(col).ok_or(errors::Error::Protocol {
                    protocol: "preflight",
                    message: "bus spec reads a column past the virtual layout",
                })?;

                Ok(variant.get_at(row))
            }
            Self::Physical(trace) => trace.get_element(col, row),
        }
    }

    /// Adds both selectors of `spec` on `row`. A row that gives zero does not emit.
    fn selector(&self, spec: &PermutationCheckSpec, row: usize) -> errors::Result<Flat<F>> {
        let s_send = match spec.selector {
            Some(col) => self.get(col, row)?,
            None => Flat::from_raw(F::ONE),
        };

        let s_recv = match spec.recv_selector {
            Some(col) => self.get(col, row)?,
            None => Flat::from_raw(F::ZERO),
        };

        Ok(s_send + s_recv)
    }
}

/// The parts of an endpoint's key that come from its spec
/// and its rank clock, the same whatever the cells hold.
struct EndpointKey<F> {
    /// γ, with the tag of the bus added on a `Permutation` bus.
    constant: Flat<F>,

    /// The challenge β, whose powers weigh the slots of the key.
    beta: Flat<F>,

    /// The rank clock of each row, empty without an `EmitRank` source.
    clock_column: Vec<Flat<F>>,
}

impl<F: TraceCompatibleField> EndpointKey<F> {
    fn new(
        bus_id: &str,
        spec: &PermutationCheckSpec,
        clock: Option<&RankClock>,
        num_rows: usize,
    ) -> errors::Result<Self> {
        let one = Flat::from_raw(F::ONE);
        let gamma = fixed_gamma::<F>();
        let beta = fixed_beta::<F>();

        let constant = match spec.kind {
            BusKind::Permutation => {
                let top = spec.slots().fold(one, |power, _| power * beta);

                gamma + bus_tag::<F>(bus_id).to_hardware() * top
            }
            BusKind::Lookup => gamma,
        };

        let has_rank = spec
            .sources
            .iter()
            .any(|(source, _)| matches!(source, Source::EmitRank(_)));

        let clock_column = match (has_rank, clock) {
            (false, _) => Vec::new(),
            (true, Some(clock)) => {
                let mut column = vec![Flat::from_raw(F::ZERO); num_rows];
                clock.accumulate(&mut column, one)?;

                column
            }
            (true, None) => {
                return Err(errors::Error::Protocol {
                    protocol: "preflight",
                    message: "ordered bus spec has no rank clock",
                });
            }
        };

        Ok(Self {
            constant,
            beta,
            clock_column,
        })
    }
}

/// The totals of one endpoint over a chunk of rows.
#[derive(Clone, Copy)]
struct ChunkStats<F> {
    product: Flat<F>,
    claimed_sum: Flat<F>,
    active_rows: usize,
}

impl<F: TraceCompatibleField> ChunkStats<F> {
    fn merge(self, other: Self) -> Self {
        Self {
            product: self.product * other.product,
            claimed_sum: self.claimed_sum + other.claimed_sum,
            active_rows: self.active_rows + other.active_rows,
        }
    }
}

/// Buffers that one chunk of rows leaves for the next.
struct ChunkScratch<F> {
    keys: Vec<Flat<F>>,
    selectors: Vec<(usize, Flat<F>)>,
    prefix: Vec<Flat<F>>,
}

impl<F> ChunkScratch<F> {
    fn new() -> Self {
        Self {
            keys: Vec::with_capacity(BUS_CHUNK_ROWS),
            selectors: Vec::with_capacity(BUS_CHUNK_ROWS),
            prefix: Vec::with_capacity(BUS_CHUNK_ROWS),
        }
    }
}

/// Gives the constant used for the challenge γ, which a proof draws at random.
fn fixed_gamma<F: TraceCompatibleField>() -> Flat<F> {
    F::from(0x9e3779b97f4a7c15u128).to_hardware()
}

/// Gives the constant used for the challenge β.
fn fixed_beta<F: TraceCompatibleField>() -> Flat<F> {
    F::from(0x517cc1b727220a95u128).to_hardware()
}

/// Weighs the value of `source` on one row by powers of β, starting
/// from `current_beta`, and gives the sum with the next power to use.
fn resolve_source<F: TraceCompatibleField, T: Trace>(
    source: &Source,
    columns: &BusColumns<'_, F, T>,
    row_idx: usize,
    rank: Flat<F>,
    beta: Flat<F>,
    current_beta: Flat<F>,
) -> errors::Result<(Flat<F>, Flat<F>)> {
    let resolved = match source {
        Source::Column(col_idx) | Source::PhaseColumn(col_idx) => {
            let val = columns.get(*col_idx, row_idx)?;
            (val * current_beta, current_beta * beta)
        }
        Source::Columns(col_indices) => {
            let mut acc = Flat::from_raw(F::ZERO);
            let mut curr = current_beta;

            for &idx in col_indices {
                acc += columns.get(idx, row_idx)? * curr;
                curr *= beta;
            }

            (acc, curr)
        }
        Source::RowIndexLeBytes(num_bytes) => {
            let limit = (*num_bytes).min(8);

            let mut val: u128 = 0;
            for b in 0..limit {
                let byte_val = ((row_idx >> (8 * b)) & 0xFF) as u128;
                val += byte_val << (8 * b);
            }

            let v = F::from(val).to_hardware();

            (v * current_beta, current_beta * beta)
        }
        Source::RowIndexByte(byte_k) => {
            let byte_val = ((row_idx >> (8 * byte_k)) & 0xFF) as u128;
            let v = F::from(byte_val).to_hardware();

            (v * current_beta, current_beta * beta)
        }
        Source::Const(val) => {
            let v = F::from(*val).to_hardware();
            (v * current_beta, current_beta * beta)
        }
        Source::EmitRank(_) => (rank * current_beta, current_beta * beta),
    };

    Ok(resolved)
}

/// Adds up one endpoint over its whole table. On a `Lookup` bus it keeps
/// the `h` of each row as well, to compare the endpoints row by row.
fn compute_endpoint_product<F, A, T>(
    bus_id: &str,
    spec: &PermutationCheckSpec,
    clock: Option<&RankClock>,
    air: &A,
    trace: &T,
) -> errors::Result<EndpointStats<F>>
where
    F: TraceCompatibleField,
    A: Air<F>,
    T: Trace,
{
    let num_rows = trace.num_rows()?;
    let want_h = spec.kind == BusKind::Lookup;

    let zero = Flat::from_raw(F::ZERO);
    let one = Flat::from_raw(F::ONE);

    let key = EndpointKey::new(bus_id, spec, clock, num_rows)?;
    let columns = BusColumns::new(air, trace)?;

    let clock_collision = match separating_clock_mask(spec, num_rows.trailing_zeros() as usize) {
        Some(mask) => first_clock_collision(spec, &columns, num_rows, mask)?,
        None => None,
    };

    let mut h_rows: Vec<Flat<F>> = if want_h {
        vec![zero; num_rows]
    } else {
        Vec::new()
    };

    let identity = ChunkStats {
        product: one,
        claimed_sum: zero,
        active_rows: 0,
    };

    let num_chunks = num_rows.div_ceil(BUS_CHUNK_ROWS);

    #[cfg(not(feature = "parallel"))]
    let stats = {
        let mut scratch = ChunkScratch::new();
        let mut stats = identity;

        for chunk in 0..num_chunks {
            let rows = chunk_rows(chunk, num_rows);
            let h_out = if want_h {
                Some(&mut h_rows[rows.clone()])
            } else {
                None
            };

            let chunk_stats = endpoint_chunk(spec, &columns, &key, rows, &mut scratch, h_out)?;

            stats = stats.merge(chunk_stats);
        }

        stats
    };

    #[cfg(feature = "parallel")]
    let stats = if want_h {
        h_rows
            .par_chunks_mut(BUS_CHUNK_ROWS)
            .enumerate()
            .map_init(ChunkScratch::new, |scratch, (chunk, h_out)| {
                let rows = chunk_rows(chunk, num_rows);

                endpoint_chunk(spec, &columns, &key, rows, scratch, Some(h_out))
            })
            .try_reduce(|| identity, |a, b| Ok(a.merge(b)))?
    } else {
        (0..num_chunks)
            .into_par_iter()
            .map_init(ChunkScratch::new, |scratch, chunk| {
                let rows = chunk_rows(chunk, num_rows);

                endpoint_chunk(spec, &columns, &key, rows, scratch, None)
            })
            .try_reduce(|| identity, |a, b| Ok(a.merge(b)))?
    };

    Ok(EndpointStats {
        product: stats.product,
        claimed_sum: stats.claimed_sum,
        row_count: num_rows,
        active_rows: stats.active_rows,
        h_rows,
        clock_collision,
    })
}

/// Checks every bus across the main table and the chiplets under fixed
/// challenges, where a proof draws its own, and adds each failure to `report`.
pub fn check_bus_multisets<F, A, T>(
    main: &A,
    chiplet_defs: &[ChipletDef<F>],
    witness: &ProgramWitness<F, T>,
    report: &mut PreflightReport<F>,
) -> errors::Result<()>
where
    F: TraceCompatibleField,
    A: Air<F> + Sync,
    T: Trace,
{
    if chiplet_defs.len() != witness.chiplet_traces.len() {
        return Err(errors::Error::Protocol {
            protocol: "preflight",
            message: "chiplet trace count differs from chiplet_defs",
        });
    }

    let main_perm_checks = main.permutation_checks();
    let main_fixed = main.fixed_columns();

    let clocks = &witness_clocks(&main_perm_checks, &main_fixed, chiplet_defs, witness)?;

    #[cfg(not(feature = "parallel"))]
    let main_endpoints: Vec<(String, BusEndpointAccum<F>)> = main_perm_checks
        .iter()
        .enumerate()
        .map(|(i, (bus_id, spec))| {
            let clock = clocks[0][i].as_ref();
            let stats = compute_endpoint_product(bus_id, spec, clock, main, &witness.trace)?;

            Ok((
                bus_id.clone(),
                BusEndpointAccum {
                    source: TableId::Main,
                    kind: spec.kind,
                    row_count: stats.row_count,
                    active_rows: stats.active_rows,
                    product: stats.product,
                    claimed_sum: stats.claimed_sum,
                    h_rows: stats.h_rows,
                    clock_collision: stats.clock_collision,
                },
            ))
        })
        .collect::<errors::Result<_>>()?;

    #[cfg(feature = "parallel")]
    let main_endpoints: Vec<(String, BusEndpointAccum<F>)> = main_perm_checks
        .par_iter()
        .enumerate()
        .map(|(i, (bus_id, spec))| {
            let clock = clocks[0][i].as_ref();
            let stats = compute_endpoint_product(bus_id, spec, clock, main, &witness.trace)?;

            Ok((
                bus_id.clone(),
                BusEndpointAccum {
                    source: TableId::Main,
                    kind: spec.kind,
                    row_count: stats.row_count,
                    active_rows: stats.active_rows,
                    product: stats.product,
                    claimed_sum: stats.claimed_sum,
                    h_rows: stats.h_rows,
                    clock_collision: stats.clock_collision,
                },
            ))
        })
        .collect::<errors::Result<_>>()?;

    #[cfg(not(feature = "parallel"))]
    let chiplet_endpoints: Vec<(String, BusEndpointAccum<F>)> = chiplet_defs
        .iter()
        .zip(witness.chiplet_traces.iter())
        .enumerate()
        .flat_map(|(c_idx, (def, trace))| {
            def.permutation_checks
                .iter()
                .enumerate()
                .map(move |(i, (bus_id, spec))| {
                    let clock = clocks[1 + c_idx][i].as_ref();
                    let stats = compute_endpoint_product(bus_id, spec, clock, def, trace)?;

                    Ok((
                        bus_id.clone(),
                        BusEndpointAccum {
                            source: TableId::Chiplet(c_idx),
                            kind: spec.kind,
                            row_count: stats.row_count,
                            active_rows: stats.active_rows,
                            product: stats.product,
                            claimed_sum: stats.claimed_sum,
                            h_rows: stats.h_rows,
                            clock_collision: stats.clock_collision,
                        },
                    ))
                })
        })
        .collect::<errors::Result<_>>()?;

    #[cfg(feature = "parallel")]
    let chiplet_endpoints: Vec<(String, BusEndpointAccum<F>)> = chiplet_defs
        .par_iter()
        .zip(witness.chiplet_traces.par_iter())
        .enumerate()
        .flat_map_iter(|(c_idx, (def, trace))| {
            def.permutation_checks
                .iter()
                .enumerate()
                .map(move |(i, (bus_id, spec))| {
                    let clock = clocks[1 + c_idx][i].as_ref();
                    let stats = compute_endpoint_product(bus_id, spec, clock, def, trace)?;

                    Ok((
                        bus_id.clone(),
                        BusEndpointAccum {
                            source: TableId::Chiplet(c_idx),
                            kind: spec.kind,
                            row_count: stats.row_count,
                            active_rows: stats.active_rows,
                            product: stats.product,
                            claimed_sum: stats.claimed_sum,
                            h_rows: stats.h_rows,
                            clock_collision: stats.clock_collision,
                        },
                    ))
                })
        })
        .collect::<errors::Result<_>>()?;

    let mut bus_map: HashMap<String, Vec<BusEndpointAccum<F>>> = HashMap::new();
    for (bus_id, endpoint) in main_endpoints {
        bus_map.entry(bus_id).or_default().push(endpoint);
    }

    for (bus_id, endpoint) in chiplet_endpoints {
        bus_map.entry(bus_id).or_default().push(endpoint);
    }

    let zero = Flat::from_raw(F::ZERO);

    for (bus_id, endpoints) in &bus_map {
        // A proof verifies only when every bus
        // sums to zero over its endpoints.
        let bus_imbalance = endpoints.iter().fold(zero, |acc, e| acc + e.claimed_sum) != zero;

        let kind_conflict = !endpoints.windows(2).all(|w| w[0].kind == w[1].kind);

        let bus_kind = endpoints.first().map(|e| e.kind).unwrap_or_default();

        // A Lookup bus must also balance on each row by itself
        let mismatching_rows = if bus_kind == BusKind::Lookup && !kind_conflict {
            find_lookup_mismatch_rows(endpoints)
        } else {
            Vec::new()
        };

        let clock_collisions: Vec<(TableId, usize, usize)> = endpoints
            .iter()
            .filter_map(|e| e.clock_collision.map(|(a, b)| (e.source, a, b)))
            .collect();

        let inert = endpoints.iter().all(|e| e.active_rows == 0);

        let diag = BusDiagnostic {
            bus_id: bus_id.clone(),
            kind: bus_kind,
            endpoints: endpoints
                .iter()
                .map(|e| BusEndpoint {
                    source: e.source,
                    row_count: e.row_count,
                    active_rows: e.active_rows,
                    product: e.product,
                    claimed_sum: e.claimed_sum,
                })
                .collect(),
            bus_imbalance,
            mismatching_rows,
            kind_conflict,
            clock_collisions,
            inert,
        };

        if diag.has_failures() {
            report.bus_diagnostics.push(diag);
        }
    }

    Ok(())
}

/// Lists the first rows on which the endpoints of a `Lookup` bus differ.
fn find_lookup_mismatch_rows<F: TraceCompatibleField>(
    endpoints: &[BusEndpointAccum<F>],
) -> Vec<usize> {
    let zero = Flat::from_raw(F::ZERO);

    let n_max = endpoints.iter().map(|e| e.h_rows.len()).max().unwrap_or(0);

    let mut rows = Vec::new();

    for i in 0..n_max {
        let mut xor_sum = zero;
        for e in endpoints {
            // Shorter endpoints are zero-padded
            // up to `n_max`, padding contributes 0.
            if i < e.h_rows.len() {
                xor_sum += e.h_rows[i];
            }
        }

        if xor_sum != zero {
            rows.push(i);

            if rows.len() >= MAX_REPORTED_MISMATCH_ROWS {
                break;
            }
        }
    }

    rows
}

// =================================================================
// TOP-LEVEL API
// =================================================================

/// Checks `witness` against every constraint, boundary cell,
/// fixed column and bus of `program`, without proving.
///
/// # Errors
/// An invalid `program`, or a witness that does not have its tables.
pub fn preflight<F, P, T>(
    program: &P,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F, T>,
) -> errors::Result<PreflightReport<F>>
where
    F: TraceCompatibleField,
    P: Program<F>,
    T: Trace,
{
    let mut report = PreflightReport::new();

    let chiplet_defs = program.chiplet_defs()?;

    check_air_constraints(program, &witness.trace, TableId::Main, &mut report)?;
    check_boundary_constraints(
        program,
        instance,
        &witness.trace,
        TableId::Main,
        &mut report,
    )?;
    check_chiplet_constraints(&chiplet_defs, &witness.chiplet_traces, &mut report)?;
    check_bus_multisets(program, &chiplet_defs, witness, &mut report)?;

    Ok(report)
}

// =================================================================
// Formatted preflight report
// =================================================================

impl<F: TraceCompatibleField> fmt::Display for PreflightReport<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "PREFLIGHT: {} constraint, {} boundary, {} fixed column, {} bus",
            self.constraint_violations.len(),
            self.boundary_violations.len(),
            self.fixed_column_violations.len(),
            self.bus_diagnostics.len(),
        )?;

        write_grouped_constraint_violations(f, &self.constraint_violations)?;

        for v in &self.boundary_violations {
            writeln!(
                f,
                "  [{}] boundary #{}: col={} row={} actual={:?} expected={:?}",
                v.table, v.bc_idx, v.col_idx, v.row_idx, v.actual, v.expected,
            )?;
        }

        for v in &self.fixed_column_violations {
            writeln!(
                f,
                "  [{}] fixed column #{}: col={} row={} actual={:?} expected={:?}",
                v.table, v.pin_idx, v.col_idx, v.row_idx, v.actual, v.expected,
            )?;
        }

        for d in &self.bus_diagnostics {
            fmt::Display::fmt(d, f)?;
        }

        Ok(())
    }
}

impl<F: TraceCompatibleField> fmt::Display for BusDiagnostic<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kind = match self.kind {
            BusKind::Permutation => "Permutation",
            BusKind::Lookup => "Lookup",
        };

        let mut failures: Vec<String> = Vec::new();

        if self.bus_imbalance {
            failures.push("bus_imbalance".to_string());
        }

        if self.kind_conflict {
            failures.push("kind_conflict".to_string());
        }

        if !self.mismatching_rows.is_empty() {
            failures.push(format!("mismatching_rows={}", self.mismatching_rows.len()));
        }

        if !self.clock_collisions.is_empty() {
            failures.push(format!("clock_collisions={}", self.clock_collisions.len()));
        }

        if self.inert {
            failures.push("inert".to_string());
        }

        writeln!(
            f,
            "  bus \"{}\" [{}] ({} endpoints) failures: {}",
            self.bus_id,
            kind,
            self.endpoints.len(),
            failures.join(", "),
        )?;

        for e in &self.endpoints {
            writeln!(
                f,
                "    {}: {} rows, {} active, product={:?}, claimed_sum={:?}",
                e.source, e.row_count, e.active_rows, e.product, e.claimed_sum,
            )?;
        }

        if !self.mismatching_rows.is_empty() {
            let total = self.mismatching_rows.len();
            let shown = total.min(FMT_MAX_MISMATCH_PREVIEW);

            writeln!(
                f,
                "    mismatching rows (first {} of {}): {:?}",
                shown,
                total,
                &self.mismatching_rows[..shown],
            )?;
        }

        for (table, a, b) in &self.clock_collisions {
            writeln!(
                f,
                "    [{}] emit rows {} and {} share a clock value; \
                 widen the row-index source or make the keys differ",
                table, a, b,
            )?;
        }

        if self.inert {
            writeln!(
                f,
                "    every endpoint is switched off on every row; \
                 the selector shapes pin no emit; this bus binds nothing",
            )?;
        }

        Ok(())
    }
}

fn write_grouped_constraint_violations<F>(
    f: &mut fmt::Formatter<'_>,
    violations: &[ConstraintViolation<F>],
) -> fmt::Result {
    let mut grouped: GroupedConstraintRows = BTreeMap::new();

    for v in violations {
        let entry = grouped
            .entry((v.table, v.constraint_idx))
            .or_insert_with(|| (v.label, Vec::new()));
        entry.1.push(v.row_idx);
    }

    for ((table, ci), (label, rows)) in &grouped {
        let label = label.unwrap_or("(unnamed)");
        let shown = rows.len().min(FMT_MAX_ROW_PREVIEW);

        writeln!(
            f,
            "  [{}] constraint #{} \"{}\" on {} rows: {:?}",
            table,
            ci,
            label,
            rows.len(),
            &rows[..shown],
        )?;
    }

    Ok(())
}

/// Finds a row-index clock too narrow to tell every row
/// apart, and gives the row bits it covers as a mask.
fn separating_clock_mask(spec: &PermutationCheckSpec, num_vars: usize) -> Option<usize> {
    let all = match num_vars >= usize::BITS as usize {
        true => usize::MAX,
        false => (1usize << num_vars) - 1,
    };

    let mut mask = 0usize;
    let mut has_clock = false;

    for (source, _) in &spec.sources {
        let (lo, hi) = match source {
            Source::RowIndexLeBytes(n) => (0, 8 * (*n).min(8)),
            Source::RowIndexByte(k) => (8 * *k, 8 * *k + 8),
            Source::EmitRank(_) => return None,
            Source::Column(_) | Source::Columns(_) | Source::Const(_) | Source::PhaseColumn(_) => {
                continue;
            }
        };

        has_clock = true;

        for bit in lo..hi.min(num_vars) {
            mask |= 1usize << bit;
        }
    }

    match has_clock && mask != all {
        true => Some(mask),
        false => None,
    }
}

/// Adds up one endpoint over `rows`, and adds the `h`
/// of the `k`-th of them to `h_out[k]` if it is given.
fn endpoint_chunk<F, T>(
    spec: &PermutationCheckSpec,
    columns: &BusColumns<'_, F, T>,
    key: &EndpointKey<F>,
    rows: impl Iterator<Item = usize>,
    scratch: &mut ChunkScratch<F>,
    mut h_out: Option<&mut [Flat<F>]>,
) -> errors::Result<ChunkStats<F>>
where
    F: TraceCompatibleField,
    T: Trace,
{
    let zero = Flat::from_raw(F::ZERO);
    let one = Flat::from_raw(F::ONE);

    scratch.keys.clear();
    scratch.selectors.clear();

    let mut product = one;
    for (offset, row_idx) in rows.enumerate() {
        let selector_val = columns.selector(spec, row_idx)?;

        if selector_val == zero {
            continue;
        }

        let mut row_key = key.constant;
        let mut current_beta = one;

        let rank = key.clock_column.get(row_idx).copied().unwrap_or(zero);

        for (source, _label) in &spec.sources {
            let (contrib, next_beta) =
                resolve_source(source, columns, row_idx, rank, key.beta, current_beta)?;

            row_key += contrib;
            current_beta = next_beta;
        }

        product *= row_key;

        scratch.keys.push(row_key);
        scratch.selectors.push((offset, selector_val));
    }

    // A zero key inverts to zero, and only
    // a trace fitted to the fixed γ has one.
    invert_batch(&mut scratch.keys, &mut scratch.prefix);

    let mut claimed_sum = zero;
    for (&(offset, selector_val), &inv) in scratch.selectors.iter().zip(&scratch.keys) {
        let h_row = selector_val * inv;

        claimed_sum += h_row;

        if let Some(out) = h_out.as_deref_mut() {
            out[offset] += h_row;
        }
    }

    Ok(ChunkStats {
        product,
        claimed_sum,
        active_rows: scratch.selectors.len(),
    })
}

/// Finds two emitting rows that share a clock value,
/// which is the row index cut down to the bits of `mask`.
fn first_clock_collision<F, T>(
    spec: &PermutationCheckSpec,
    columns: &BusColumns<'_, F, T>,
    num_rows: usize,
    mask: usize,
) -> errors::Result<Option<(usize, usize)>>
where
    F: TraceCompatibleField,
    T: Trace,
{
    let zero = Flat::from_raw(F::ZERO);

    let mut seen: BTreeMap<usize, usize> = BTreeMap::new();
    for row_idx in 0..num_rows {
        if columns.selector(spec, row_idx)? == zero {
            continue;
        }

        if let Some(prev) = seen.insert(row_idx & mask, row_idx) {
            return Ok(Some((prev, row_idx)));
        }
    }

    Ok(None)
}

fn chunk_rows(chunk: usize, num_rows: usize) -> Range<usize> {
    let start = chunk * BUS_CHUNK_ROWS;

    start..(start + BUS_CHUNK_ROWS).min(num_rows)
}

/// Inverts `values` in place with one field inversion, and leaves zeros.
fn invert_batch<F: TraceCompatibleField>(values: &mut [Flat<F>], prefix: &mut Vec<Flat<F>>) {
    let zero = Flat::from_raw(F::ZERO);

    prefix.clear();

    let mut acc = Flat::from_raw(F::ONE);
    for &value in values.iter() {
        prefix.push(acc);

        if value != zero {
            acc *= value;
        }
    }

    let mut inv = acc.to_tower().invert().to_hardware();
    for (value, &before) in values.iter_mut().zip(prefix.iter()).rev() {
        if *value == zero {
            continue;
        }

        let original = *value;

        *value = inv * before;
        inv *= original;
    }
}

/// Derives the rank clocks of every table, the main table's first.
fn witness_clocks<F: TraceCompatibleField, T: Trace>(
    main_specs: &[(String, PermutationCheckSpec)],
    main_fixed: &[FixedColumn<F>],
    chiplet_defs: &[ChipletDef<F>],
    witness: &ProgramWitness<F, T>,
) -> errors::Result<Vec<Vec<Option<RankClock>>>> {
    let mut tables = Vec::with_capacity(1 + chiplet_defs.len());

    tables.push(RankTable {
        specs: main_specs,
        fixed: main_fixed,
        height: TableHeight::Main(witness.trace.num_vars()),
    });

    for (def, trace) in chiplet_defs.iter().zip(&witness.chiplet_traces) {
        tables.push(RankTable {
            specs: &def.permutation_checks,
            fixed: def.pins(),
            height: TableHeight::Chiplet(Some(trace.num_vars())),
        });
    }

    rank_clocks(&tables)
}

#[cfg(test)]
mod tests {
    use super::*;
    use hekate_math::{Block128, HardwareField};

    #[test]
    fn invert_batch_matches_single_inversions_around_zeros() {
        let values: Vec<Flat<Block128>> = [0u128, 7, 0, 0x1234_5678_9abc_def0, 1, 0]
            .into_iter()
            .map(|v| Block128::from(v).to_hardware())
            .collect();

        let mut inverted = values.clone();
        invert_batch(&mut inverted, &mut Vec::new());

        for (value, inverse) in values.iter().zip(&inverted) {
            assert_eq!(*inverse, value.to_tower().invert().to_hardware());
        }
    }
}
