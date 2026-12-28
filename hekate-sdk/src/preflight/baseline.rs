// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! A whole [`preflight()`] reads every row, which is slow for a test that
//! changes one cell after another. A [`Baseline`] runs it once, on the clean
//! witness, and its [`Judge`] checks each copy by the changed rows alone.
//!
//! Both name the same failing check. A changed cell can only affect
//! the constraints on its row and the row before, the boundary and fixed
//! cells on its row, and the buses of its table.
//!
//! # Examples
//!
//! ```
//! # use hekate_core::errors;
//! # use hekate_core::trace::{ColumnType, TraceBuilder};
//! # use hekate_math::{Block32, Block256 as F};
//! # use hekate_program::circuit::Circuit;
//! # use hekate_program::{ProgramInstance, ProgramWitness};
//! use hekate_sdk::preflight::baseline::Baseline;
//! use hekate_sdk::preflight::{Check, TableId};
//!
//! # fn main() -> errors::Result<()> {
//! # let layout = [ColumnType::B32; 3];
//! # let mut cx = Circuit::<F>::new("XorSum", 4)?;
//! # cx.schema(&layout);
//! # let cs = cx.cs();
//! # cs.constrain(cs.col(0) + cs.col(1) + cs.col(2));
//! # let program = cx.compile()?;
//! # let instance = ProgramInstance::new(4, vec![]);
//! # let witness = |sum: u32| -> errors::Result<ProgramWitness<F>> {
//! #     let mut trace = TraceBuilder::new(&layout, 2)?;
//! #     for (row, sum) in [5, 4, sum, 6].into_iter().enumerate() {
//! #         trace.set_b32(0, row, Block32(row as u32))?;
//! #         trace.set_b32(1, row, Block32(5))?;
//! #         trace.set_b32(2, row, Block32(sum))?;
//! #     }
//! #     Ok(ProgramWitness::new(trace.build()))
//! # };
//! // Each row of this program holds two words and their sum, 7 on row 2
//! let clean = witness(7)?;
//! let Ok(baseline) = Baseline::new(&program, &instance, &clean)? else {
//!     panic!("the witness fails preflight");
//! };
//!
//! // A copy with another sum on row 2 fails a constraint
//! let copy = witness(0)?;
//! let caught = baseline.judge().first_failure(&copy, TableId::Main, [2])?;
//! assert_eq!(caught, Some(Check::Constraint));
//! # Ok(())
//! # }
//! ```

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::iter;
use hekate_core::errors;
use hekate_core::trace::{self, ColumnTrace, Trace, TraceCompatibleField};
use hekate_math::Flat;
use hekate_program::chiplet::ChipletDef;
use hekate_program::permutation::{BusKind, PermutationCheckSpec};
use hekate_program::{Air, Program, ProgramInstance, ProgramWitness};

use super::{
    BusColumns, Check, ChunkScratch, EndpointKey, PreflightReport, RowScratch, TableId,
    check_air_constraints, check_boundary_constraints, check_bus_multisets, endpoint_chunk,
    evaluate_air_row, first_clock_collision, preflight, separating_clock_mask, witness_clocks,
};

/// The most rows judged one by one. A tamper that writes
/// more has its whole table checked, which runs in parallel.
const MAX_LOCAL_ROWS: usize = 16;

/// One bus spec of a clean table and the part of its key that stays fixed.
struct CleanEndpoint<F> {
    /// The spec as the table declares it.
    spec: PermutationCheckSpec,

    /// What the spec and its rank clock add to the key.
    key: EndpointKey<F>,

    /// The mask of a row-index clock too narrow to tell every row apart.
    narrow_clock: Option<usize>,
}

/// One table of the clean witness, prepared for evaluating single rows.
struct CleanTable<'a, F: TraceCompatibleField> {
    /// The table's height.
    num_rows: usize,

    /// The constants of its constraints, in the hardware basis.
    consts: Vec<Flat<F>>,

    /// Its columns, as the bus specs read them.
    columns: BusColumns<'a, F, ColumnTrace>,

    /// The table's endpoints, by bus id.
    buses: BTreeMap<String, Vec<CleanEndpoint<F>>>,
}

/// A witness that passes preflight, prepared for judging its tampered copies.
pub struct Baseline<'a, F: TraceCompatibleField> {
    /// The instance whose public inputs the boundary cells must match.
    instance: &'a ProgramInstance<F>,

    /// The main table's definition, then the chiplets'.
    defs: Vec<ChipletDef<F>>,

    /// The clean table of each definition, in the same order.
    tables: Vec<CleanTable<'a, F>>,

    /// The number of rows that emit on each bus, over every table.
    emitting_rows: BTreeMap<String, usize>,
}

impl<'a, F: TraceCompatibleField> Baseline<'a, F> {
    /// Runs [`preflight()`] on `witness` and prepares it for judging,
    /// or gives back the report of a witness that fails.
    ///
    /// # Errors
    /// Those of [`preflight()`].
    pub fn new<P: Program<F>>(
        program: &P,
        instance: &'a ProgramInstance<F>,
        witness: &'a ProgramWitness<F>,
    ) -> errors::Result<Result<Self, PreflightReport<F>>> {
        let report = preflight(program, instance, witness)?;
        if !report.is_clean() {
            return Ok(Err(report));
        }

        let mut defs = vec![ChipletDef::from_main_table(program)?];
        defs.extend(program.chiplet_defs()?);

        let clocks = witness_clocks(
            &defs[0].permutation_checks,
            defs[0].pins(),
            &defs[1..],
            witness,
        )?;

        let traces = iter::once(&witness.trace).chain(&witness.chiplet_traces);

        let mut tables = Vec::with_capacity(defs.len());
        let mut emitting_rows: BTreeMap<String, usize> = BTreeMap::new();

        for ((def, trace), clocks) in defs.iter().zip(traces).zip(&clocks) {
            let num_rows = trace.num_rows()?;
            let columns = BusColumns::new(def, trace)?;

            let mut buses: BTreeMap<String, Vec<CleanEndpoint<F>>> = BTreeMap::new();
            for ((bus_id, spec), clock) in def.permutation_checks.iter().zip(clocks) {
                let emitting = emitting_rows.entry(bus_id.clone()).or_default();
                for row in 0..num_rows {
                    let emits = columns.selector(spec, row)? != Flat::from_raw(F::ZERO);
                    *emitting += usize::from(emits);
                }

                buses
                    .entry(bus_id.clone())
                    .or_default()
                    .push(CleanEndpoint {
                        spec: spec.clone(),
                        key: EndpointKey::new(bus_id, spec, clock.as_ref(), num_rows)?,
                        narrow_clock: separating_clock_mask(spec, trace.num_vars()),
                    });
            }

            tables.push(CleanTable {
                num_rows,
                consts: def.ast().precompute_hardware_consts(),
                columns,
                buses,
            });
        }

        Ok(Ok(Self {
            instance,
            defs,
            tables,
            emitting_rows,
        }))
    }

    /// Opens a judge. Threads share the baseline, each with a judge of its own.
    pub fn judge(&self) -> Judge<'_, F> {
        Judge {
            baseline: self,
            rows: Vec::new(),
            deltas: Vec::new(),
            row_scratch: RowScratch::new(0, 0, 0),
            bus_scratch: ChunkScratch::new(),
        }
    }

    /// Finds a table's definition, its clean state and its tampered trace.
    fn table<'t>(
        &self,
        table: TableId,
        tampered: &'t ProgramWitness<F>,
    ) -> errors::Result<(&ChipletDef<F>, &CleanTable<'a, F>, &'t ColumnTrace)> {
        let (idx, trace) = match table {
            TableId::Main => (0, Some(&tampered.trace)),
            TableId::Chiplet(i) => (i.saturating_add(1), tampered.chiplet_traces.get(i)),
        };

        let (Some(def), Some(clean), Some(trace)) =
            (self.defs.get(idx), self.tables.get(idx), trace)
        else {
            return Err(errors::Error::Protocol {
                protocol: "preflight",
                message: "tampered table is not in the clean witness",
            });
        };

        if trace.num_rows()? != clean.num_rows {
            return Err(errors::Error::Protocol {
                protocol: "preflight",
                message: "tampered table and its clean one differ in height",
            });
        }

        Ok((def, clean, trace))
    }
}

/// The judge of changed copies of one witness, with buffers it reuses.
pub struct Judge<'a, F: TraceCompatibleField> {
    /// The clean witness that the copies started from.
    baseline: &'a Baseline<'a, F>,

    /// The written rows in ascending order, each once.
    rows: Vec<usize>,

    /// What each written row changed in the sum of the bus at hand.
    deltas: Vec<Flat<F>>,

    /// Buffers for evaluating constraints.
    row_scratch: RowScratch<F>,

    /// Buffers for evaluating bus endpoints.
    bus_scratch: ChunkScratch<F>,
}

impl<F: TraceCompatibleField> Judge<'_, F> {
    /// Names the first check that fails on `tampered`, or `None` if it passes,
    /// as a whole preflight would. `tampered` may differ from the clean witness
    /// only in `rows` of `table`, and a change anywhere else goes unseen.
    ///
    /// # Errors
    /// A table or row the clean witness lacks, or a table of another height.
    pub fn first_failure(
        &mut self,
        tampered: &ProgramWitness<F>,
        table: TableId,
        rows: impl IntoIterator<Item = usize>,
    ) -> errors::Result<Option<Check>> {
        let baseline = self.baseline;
        let (def, clean, trace) = baseline.table(table, tampered)?;
        let num_rows = clean.num_rows;

        self.rows.clear();
        self.rows.extend(rows);
        self.rows.sort_unstable();
        self.rows.dedup();

        if let Some(&row_idx) = self.rows.last()
            && row_idx >= num_rows
        {
            return Err(trace::Error::RowIndexOutOfBounds { row_idx, num_rows }.into());
        }

        let mut report = PreflightReport::new();

        if self.rows.len() > MAX_LOCAL_ROWS {
            check_air_constraints(def, trace, table, &mut report)?;
            check_boundary_constraints(def, baseline.instance, trace, table, &mut report)?;

            if report.constraint_violations.is_empty() && report.boundary_violations.is_empty() {
                check_bus_multisets(
                    &baseline.defs[0],
                    &baseline.defs[1..],
                    tampered,
                    &mut report,
                )?;
            }

            return Ok(report.first_failure());
        }

        // The row before a written one reads it as its next row
        let before = self
            .rows
            .iter()
            .map(|row| (row + num_rows - 1) % num_rows)
            .filter(|row| !self.rows.contains(row));

        for row_idx in self.rows.iter().copied().chain(before) {
            evaluate_air_row(
                def,
                trace,
                table,
                def.ast(),
                &clean.consts,
                def.pins(),
                def.num_columns(),
                def.virtual_expander().is_some(),
                num_rows,
                row_idx,
                &mut self.row_scratch,
                &mut report.constraint_violations,
                &mut report.fixed_column_violations,
            )?;

            if !report.constraint_violations.is_empty() {
                return Ok(Some(Check::Constraint));
            }
        }

        if def
            .boundaries()
            .iter()
            .any(|bc| self.rows.contains(&bc.row_idx))
        {
            check_boundary_constraints(def, baseline.instance, trace, table, &mut report)?;
        }

        if report.boundary_violations.is_empty() && self.breaks_bus(def, clean, trace)? {
            return Ok(Some(Check::Bus));
        }

        Ok(report.first_failure())
    }

    /// Tests whether the written rows make a bus of their table fail.
    fn breaks_bus(
        &mut self,
        def: &ChipletDef<F>,
        clean: &CleanTable<'_, F>,
        trace: &ColumnTrace,
    ) -> errors::Result<bool> {
        if clean.buses.is_empty() {
            return Ok(false);
        }

        let zero = Flat::from_raw(F::ZERO);
        let columns = BusColumns::new(def, trace)?;

        for (bus_id, endpoints) in &clean.buses {
            let mut emits_before = 0;
            let mut emits_after = 0;

            // The clean bus sums to zero, and these rows alone change its sum
            self.deltas.clear();
            self.deltas.resize(self.rows.len(), zero);

            for CleanEndpoint {
                spec,
                key,
                narrow_clock,
            } in endpoints
            {
                let before = endpoint_chunk(
                    spec,
                    &clean.columns,
                    key,
                    self.rows.iter().copied(),
                    &mut self.bus_scratch,
                    Some(&mut self.deltas),
                )?;
                let after = endpoint_chunk(
                    spec,
                    &columns,
                    key,
                    self.rows.iter().copied(),
                    &mut self.bus_scratch,
                    Some(&mut self.deltas),
                )?;

                emits_before += before.active_rows;
                emits_after += after.active_rows;

                if let Some(mask) = *narrow_clock
                    && after.active_rows > 0
                    && first_clock_collision(spec, &columns, clean.num_rows, mask)?.is_some()
                {
                    return Ok(true);
                }
            }

            let is_lookup = endpoints.iter().any(|e| e.spec.kind == BusKind::Lookup);

            let balanced = match is_lookup {
                true => self.deltas.iter().all(|&delta| delta == zero),
                false => self.deltas.iter().fold(zero, |sum, &delta| sum + delta) == zero,
            };

            let inert = self.baseline.emitting_rows[bus_id] + emits_after == emits_before;

            if !balanced || inert {
                return Ok(true);
            }
        }

        Ok(false)
    }
}
