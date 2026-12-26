// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Buses join tables through logUp, each endpoint a `PermutationCheckSpec`.
//! A chiplet declares its bus once as a `Service`, and the host's
//! requests and the chiplet's responses derive their specs from it.
//!
//! # Examples
//!
//! ```
//! use hekate_program::permutation::{BusKind, Service, ServiceSlot};
//!
//! // Two words and a domain constant, with the clock that
//! // pairs the t-th request with the t-th response
//! let service = Service {
//!     bus_id: "xor_service",
//!     kind: BusKind::Permutation,
//!     slots: vec![
//!         ServiceSlot::Value(b"input"),
//!         ServiceSlot::Value(b"output"),
//!         ServiceSlot::Const(b"domain", 7),
//!         ServiceSlot::EmitRank,
//!     ],
//! };
//!
//! // The host's columns 0 and 1 under its selector 2 request what
//! // the chiplet's columns 4 and 5 answer under its selector 6
//! let request = service.request(&[0, 1], 2)?;
//! let response = service.respond(&[4, 5], 6)?;
//! assert_eq!(request.sources.len(), response.sources.len());
//! # Ok::<(), hekate_core::errors::Error>(())
//! ```

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use hekate_core::errors;
use hekate_core::skip::SkipPoint;
use hekate_math::{Flat, HardwareField, TowerField};

use crate::FixedColumn;
use crate::linearized::MAX_BYTES;

mod columns;
mod rank;

pub use columns::{
    BusColumn, BusFraction, BusGroup, TableClocks, bus_columns, bus_draw_events, bus_groups,
    bus_tag, flat_planes, h_planes, key_schedule, lookup_weight, plane_basis,
};
pub use rank::{
    OMEGA, OMEGA_ORDER, RankClock, RankTable, TableHeight, rank_clocks, validate_ordered_buses,
    validate_ordered_emits,
};

/// A key slot's label, which names the slot while
/// its position fixes the slot's `β` power.
pub type ChallengeLabel = &'static [u8];

/// Clock slot of an ordered service bus, on both endpoints.
pub const EMIT_RANK_LABEL: ChallengeLabel = b"kappa_emit_rank";

/// `eval_row_idx_le_mle` folds at most eight
/// bytes; a wider clock truncates silently.
pub const MAX_ROW_INDEX_BYTES: usize = 8;

/// logUp bus semantics: Permutation claimed sums cancel
/// in one total over every table, Lookup ones per `bus_id`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum BusKind {
    #[default]
    Permutation,
    Lookup,
}

/// The half of an ordered bus an endpoint belongs to;
/// the `t`-th request pairs with the `t`-th response.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Side {
    Request,
    Response,
}

/// Byte source for the logUp
/// key `Σ β^j · source_j(i)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    /// Single byte column from the trace.
    Column(usize),

    /// Multiple byte columns stitched into one
    /// key segment via the global `β` schedule.
    Columns(Vec<usize>),

    /// Virtual clock derived from the row index;
    /// `num_bytes` controls the byte width. Pins per-row
    /// uniqueness against char-2 parity collapse.
    RowIndexLeBytes(usize),

    /// Constant byte for cross-table domain separation.
    Const(u128),

    /// Virtual single byte `k` of the row index.
    RowIndexByte(usize),

    /// Column replacing the top byte of
    /// a requester's row-index clock;
    /// must be an overlay `fixed_columns()` pin.
    PhaseColumn(usize),

    /// `ω^(base + t)` on the endpoint's `t`-th emit,
    /// computed by the verifier from the pinned selector.
    EmitRank(Side),
}

/// One slot of a bus key:
/// a trace column or a value the verifier computes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    Column(usize),
    Const(u128),
    RowIndexLeBytes(usize),
    RowIndexByte(usize),
    EmitRank,
}

/// ZeroCheck weights of one `h` column: its consistency
/// term, and its bus-sum term with its claimed sum.
#[derive(Clone, Copy)]
pub struct BusWeights<F: HardwareField> {
    pub consistency: Flat<F>,
    pub bus_sum: Flat<F>,
}

/// The powers of `α` one table's ZeroCheck gives its checks:
/// one per root, boundary constraint and blind telescope,
/// in that order, then two consecutive powers per bus column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AlphaSchedule {
    pub roots: usize,
    pub boundary: usize,
    pub blinds: usize,
    pub buses: usize,
}

impl AlphaSchedule {
    pub fn blind_first(&self) -> usize {
        self.roots + self.boundary
    }

    pub fn bus_first(&self) -> usize {
        self.blind_first() + self.blinds
    }

    pub fn terms(&self) -> usize {
        self.bus_first() + 2 * self.buses
    }

    pub fn power<F: TowerField + HardwareField>(index: usize, alpha: Flat<F>) -> Flat<F> {
        (0..index).fold(Flat::from_raw(F::ONE), |p, _| p * alpha)
    }

    /// Yields `α^k` for each check ahead of the buses,
    /// in order: the roots, the boundary, then the blinds.
    pub fn powers<F: TowerField + HardwareField>(
        &self,
        alpha: Flat<F>,
    ) -> impl Iterator<Item = Flat<F>> + use<F> {
        core::iter::successors(Some(Flat::from_raw(F::ONE)), move |&p| Some(p * alpha))
            .take(self.bus_first())
    }

    pub fn bus_weights<F: TowerField + HardwareField>(
        &self,
        alpha: Flat<F>,
    ) -> impl Iterator<Item = BusWeights<F>> + use<F> {
        bus_alpha_weights(Self::power(self.bus_first(), alpha), alpha).take(self.buses)
    }
}

/// One endpoint of a logUp bus.
///
/// Per row `i` it adds `s(i) / (γ + Σ β^j · source_j(i))` to
/// its `h` column, a Permutation key closing with the bus tag.
///
/// # Security
/// A `Permutation` bus cancels by multiset parity in characteristic
/// two, and a key its endpoints repeat an even number of times
/// vanishes silently. An `EmitRank` or row-index source makes
/// each row's key unique, and `BusKind::Lookup` binds positions.
#[derive(Clone, Debug)]
pub struct PermutationCheckSpec {
    pub kind: BusKind,

    /// The key's sources, whose slot order fixes the `β` schedule.
    pub sources: Vec<(Source, ChallengeLabel)>,

    /// Selector column gating the row's `h`.
    /// `None` means the row is unconditionally active.
    pub selector: Option<usize>,

    /// Receive-side selector for paired buses.
    /// AIR must enforce `s_send · s_recv = 0` (char-2 mutex).
    pub recv_selector: Option<usize>,

    /// Audited carve-out citation for `Permutation`
    /// specs that intentionally omit a row-index source.
    pub clock_waiver: Option<String>,
}

impl PermutationCheckSpec {
    pub fn new(sources: Vec<(Source, ChallengeLabel)>, selector: Option<usize>) -> Self {
        Self {
            sources,
            selector,
            recv_selector: None,
            kind: BusKind::Permutation,
            clock_waiver: None,
        }
    }

    /// Endpoints on a `Lookup` bus must be
    /// pointwise-equal on the padded hypercube;
    /// use only when positional binding holds.
    pub fn new_lookup(sources: Vec<(Source, ChallengeLabel)>, selector: Option<usize>) -> Self {
        Self {
            sources,
            selector,
            recv_selector: None,
            kind: BusKind::Lookup,
            clock_waiver: None,
        }
    }

    /// Caller must enforce `s_send · s_recv = 0` in the AIR;
    /// without it, rows with both selectors high collapse to
    /// zero in char-2 and slip past cross-bus cancellation.
    pub fn new_paired(
        sources: Vec<(Source, ChallengeLabel)>,
        s_send: usize,
        s_recv: usize,
        kind: BusKind,
    ) -> Self {
        Self {
            sources,
            selector: Some(s_send),
            recv_selector: Some(s_recv),
            kind,
            clock_waiver: None,
        }
    }

    /// Audited escape hatch. `reason` must start
    /// with `"see "` and cite the load-bearing AIR
    /// constraint (`see <path>: <argument>`).
    pub fn with_clock_waiver(mut self, reason: impl Into<String>) -> Self {
        self.clock_waiver = Some(reason.into());
        self
    }

    pub fn num_sources(&self) -> usize {
        self.sources.len()
    }

    /// Iterates the key slots in `β`-power order, flattening `Columns`.
    pub fn slots(&self) -> impl Iterator<Item = Slot> + '_ {
        self.sources.iter().flat_map(|(source, _)| {
            let (columns, single): (&[usize], Option<Slot>) = match source {
                Source::Column(c) | Source::PhaseColumn(c) => (core::slice::from_ref(c), None),
                Source::Columns(cs) => (cs.as_slice(), None),
                Source::Const(v) => (&[], Some(Slot::Const(*v))),
                Source::RowIndexLeBytes(n) => (&[], Some(Slot::RowIndexLeBytes(*n))),
                Source::RowIndexByte(n) => (&[], Some(Slot::RowIndexByte(*n))),
                Source::EmitRank(_) => (&[], Some(Slot::EmitRank)),
            };

            columns.iter().map(|&c| Slot::Column(c)).chain(single)
        })
    }

    /// Counts the slots of the key polynomial, the Permutation tag included.
    pub fn key_width(&self) -> usize {
        self.slots().count() + usize::from(self.kind == BusKind::Permutation)
    }

    pub fn has_selector(&self) -> bool {
        self.selector.is_some()
    }

    pub fn has_paired(&self) -> bool {
        self.recv_selector.is_some()
    }

    /// Reindexes column references when the
    /// chiplet is embedded into a wider trace.
    pub fn shift_column_indices(&mut self, offset: usize) {
        for (source, _) in &mut self.sources {
            match source {
                Source::Column(idx) | Source::PhaseColumn(idx) => *idx += offset,
                Source::Columns(indices) => {
                    for idx in indices {
                        *idx += offset;
                    }
                }
                _ => {}
            }
        }

        if let Some(sel_idx) = &mut self.selector {
            *sel_idx += offset;
        }

        if let Some(sel_idx) = &mut self.recv_selector {
            *sel_idx += offset;
        }
    }

    /// Only structural guarantor of per-row uniqueness;
    /// label-only stitching is forgeable.
    pub fn has_real_clock_source(&self) -> bool {
        self.sources.iter().any(|(src, _)| {
            matches!(
                src,
                Source::RowIndexLeBytes(_) | Source::RowIndexByte(_) | Source::EmitRank(_)
            )
        })
    }

    /// A Permutation spec needs a row-index or rank source or
    /// a well-formed waiver, never both; a Lookup spec takes no waiver.
    pub fn validate_clock_stitching(&self, _bus_id: &str) -> errors::Result<()> {
        for (src, _) in &self.sources {
            let width_ok = match src {
                Source::RowIndexLeBytes(n) => *n >= 1 && *n <= MAX_ROW_INDEX_BYTES,
                Source::RowIndexByte(k) => *k < MAX_ROW_INDEX_BYTES,
                Source::Column(_)
                | Source::Columns(_)
                | Source::Const(_)
                | Source::PhaseColumn(_)
                | Source::EmitRank(_) => true,
            };

            if !width_ok {
                return Err(errors::Error::Protocol {
                    protocol: "logup_bus",
                    message: "row-index clock wider than 8 bytes; the row-index \
                              MLE folds at most 8 and truncates the rest silently",
                });
            }
        }

        let waiver_status = self.clock_waiver.as_deref().map(WaiverStatus::classify);

        match (self.kind, self.has_real_clock_source(), waiver_status) {
            (BusKind::Lookup, _, Some(_)) => Err(errors::Error::Protocol {
                protocol: "logup_bus",
                message: "lookup bus carries a clock_waiver; waivers only apply \
                          to Permutation kind, drop the .with_clock_waiver(...) call",
            }),
            (BusKind::Permutation, true, Some(_)) => Err(errors::Error::Protocol {
                protocol: "logup_bus",
                message: "permutation bus carries both a clock source and a \
                          clock_waiver; pick one shape",
            }),
            (BusKind::Permutation, false, Some(WaiverStatus::Empty)) => {
                Err(errors::Error::Protocol {
                    protocol: "logup_bus",
                    message: "permutation bus has an empty clock_waiver; provide a \
                              non-empty reason citing the load-bearing AIR constraint",
                })
            }
            (BusKind::Permutation, false, Some(WaiverStatus::TooShort)) => {
                Err(errors::Error::Protocol {
                    protocol: "logup_bus",
                    message: "permutation bus has an under-specified clock_waiver; \
                              the reason must be at least 32 chars and cite a file/line \
                              of the load-bearing AIR constraint",
                })
            }
            (BusKind::Permutation, false, Some(WaiverStatus::MissingCitation)) => {
                Err(errors::Error::Protocol {
                    protocol: "logup_bus",
                    message: "permutation bus clock_waiver lacks a 'see <path>' citation; \
                              waiver text must start with 'see ' followed by the file path \
                              of the load-bearing AIR constraint",
                })
            }
            (BusKind::Permutation, false, None) => Err(errors::Error::Protocol {
                protocol: "logup_bus",
                message: "permutation bus lacks per-row clock stitching; give the \
                          Service an EmitRank slot, give a raw spec a RowIndexLeBytes \
                          or RowIndexByte source, or add a clock_waiver citing the AIR \
                          constraint that forces per-row uniqueness",
            }),
            _ => Ok(()),
        }
    }
}

/// One key slot; its position fixes the `β` power.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ServiceSlot {
    /// Bound to a table column on each endpoint.
    Value(ChallengeLabel),

    /// Same constant on both endpoints
    /// (cross-table domain separation).
    Const(ChallengeLabel, u128),

    /// Ordered-bus clock: the verifier supplies `ω^(base + t)`
    /// on both endpoints, with no committed column on either side.
    EmitRank,
}

/// Bus key schema declared once by the serving
/// chiplet; both endpoints derive their spec from it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Service {
    pub bus_id: &'static str,
    pub kind: BusKind,
    pub slots: Vec<ServiceSlot>,
}

impl Service {
    pub fn num_values(&self) -> usize {
        self.slots
            .iter()
            .filter(|s| matches!(s, ServiceSlot::Value(_)))
            .count()
    }

    /// Requester endpoint: `values` bind the `Value` slots
    /// in order; the `EmitRank` slot takes the request side.
    pub fn request(
        &self,
        values: &[usize],
        selector: usize,
    ) -> errors::Result<PermutationCheckSpec> {
        self.spec(values, Side::Request, selector)
    }

    /// Responder endpoint: `values` bind the `Value` slots
    /// in order; the `EmitRank` slot takes the response side.
    pub fn respond(
        &self,
        values: &[usize],
        selector: usize,
    ) -> errors::Result<PermutationCheckSpec> {
        self.spec(values, Side::Response, selector)
    }

    fn spec(
        &self,
        values: &[usize],
        side: Side,
        selector: usize,
    ) -> errors::Result<PermutationCheckSpec> {
        let rank_slots = self
            .slots
            .iter()
            .filter(|s| matches!(s, ServiceSlot::EmitRank))
            .count();

        let clock_ok = matches!(
            (self.kind, rank_slots),
            (BusKind::Permutation, 1) | (BusKind::Lookup, 0)
        );

        if !clock_ok {
            return Err(errors::Error::Protocol {
                protocol: "service",
                message: "Permutation schema needs exactly one EmitRank slot; \
                          Lookup schema must have none",
            });
        }

        if values.len() != self.num_values() {
            return Err(errors::Error::Protocol {
                protocol: "service",
                message: "value column count does not match the schema's Value slots",
            });
        }

        let mut sources = Vec::with_capacity(self.slots.len());
        let mut next_value = values.iter();

        for slot in &self.slots {
            match slot {
                ServiceSlot::Value(label) => {
                    let col = next_value.next().ok_or(errors::Error::Protocol {
                        protocol: "service",
                        message: "value column count does not match the schema's Value slots",
                    })?;

                    sources.push((Source::Column(*col), *label));
                }
                ServiceSlot::Const(label, v) => {
                    sources.push((Source::Const(*v), *label));
                }
                ServiceSlot::EmitRank => {
                    sources.push((Source::EmitRank(side), EMIT_RANK_LABEL));
                }
            }
        }

        Ok(match self.kind {
            BusKind::Permutation => PermutationCheckSpec::new(sources, Some(selector)),
            BusKind::Lookup => PermutationCheckSpec::new_lookup(sources, Some(selector)),
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WaiverStatus {
    Empty,
    TooShort,
    MissingCitation,
    Ok,
}

impl WaiverStatus {
    const MIN_WAIVER_LEN: usize = 32;
    const REQUIRED_PREFIX: &'static str = "see ";

    fn classify(s: &str) -> Self {
        if s.is_empty() {
            Self::Empty
        } else if s.len() < Self::MIN_WAIVER_LEN {
            Self::TooShort
        } else if !s.starts_with(Self::REQUIRED_PREFIX) {
            Self::MissingCitation
        } else {
            Self::Ok
        }
    }
}

pub(crate) struct PinIndex {
    by_column: Vec<(usize, usize)>,
}

impl PinIndex {
    pub(crate) fn new(columns: impl IntoIterator<Item = usize>) -> Self {
        let mut by_column: Vec<(usize, usize)> = columns
            .into_iter()
            .enumerate()
            .map(|(position, column)| (column, position))
            .collect();

        by_column.sort_unstable();

        Self { by_column }
    }

    pub(crate) fn first_on(&self, col: usize) -> Option<usize> {
        let at = self.by_column.partition_point(|&(pinned, _)| pinned < col);
        match self.by_column.get(at) {
            Some(&(pinned, position)) if pinned == col => Some(position),
            _ => None,
        }
    }
}

/// A witness selector gives the prover freedom over which
/// rows join the bus; every selector must be `None` or an
/// overlay-pinned member of the table's `fixed_columns()`.
pub fn validate_fixed_selectors<F>(
    specs: &[(String, PermutationCheckSpec)],
    fixed: &[FixedColumn<F>],
) -> errors::Result<()> {
    let pins = PinIndex::new(fixed.iter().map(|fc| fc.col_idx));
    for (_, spec) in specs {
        if spec.selector.is_none() && spec.recv_selector.is_some() {
            return Err(errors::Error::Protocol {
                protocol: "logup_bus",
                message: "paired bus has recv_selector without send selector",
            });
        }

        let phases = spec.sources.iter().filter_map(|(src, _)| match src {
            Source::PhaseColumn(col) => Some(*col),
            _ => None,
        });

        for sel in [spec.selector, spec.recv_selector]
            .into_iter()
            .flatten()
            .chain(phases)
        {
            let Some(fc) = pins.first_on(sel).map(|at| &fixed[at]) else {
                return Err(errors::Error::Protocol {
                    protocol: "logup_bus",
                    message: "bus selector or clock phase reads a witness column; \
                              every selector, recv_selector and PhaseColumn must be \
                              None or a member of the table's fixed_columns",
                });
            };

            if !fc.shape.is_overlay() {
                return Err(errors::Error::Protocol {
                    protocol: "logup_bus",
                    message: "bus selector or clock phase is pinned to a substituted \
                              shape; FirstRow/LastRow/Custom replace the committed \
                              column with a virtual poly the bus cannot read; pin \
                              with Cadence, Segments, Periodic, Sparse or Dense",
                });
            }
        }
    }

    Ok(())
}

/// Rejects a `bus_id` with a non-graphic byte, or
/// one whose endpoints mix `Permutation` and `Lookup`.
pub fn validate_bus_set<'a, I>(endpoints: I) -> errors::Result<()>
where
    I: IntoIterator<Item = (&'a str, &'a PermutationCheckSpec)>,
{
    let mut by_bus: BTreeMap<&'a str, Vec<&'a PermutationCheckSpec>> = BTreeMap::new();

    for (bus_id, spec) in endpoints {
        if !bus_id.bytes().all(|b| b.is_ascii_graphic()) {
            return Err(errors::Error::Protocol {
                protocol: "logup_bus",
                message: "bus_id has a non-graphic byte; bus ids must be \
                          graphic ASCII (0x21..=0x7E). A space, zero-width, \
                          or homoglyph byte forges a visually identical \
                          second bus that balances on its own",
            });
        }

        by_bus.entry(bus_id).or_default().push(spec);
    }

    for specs in by_bus.values() {
        let any_lookup = specs.iter().any(|s| s.kind == BusKind::Lookup);
        let any_perm = specs.iter().any(|s| s.kind == BusKind::Permutation);

        if any_lookup && any_perm {
            return Err(errors::Error::Protocol {
                protocol: "logup_bus",
                message: "bus_id has mixed BusKind across endpoints; \
                          all endpoints must agree on Permutation or Lookup",
            });
        }
    }

    Ok(())
}

/// Rejects a zero tag, or two `Permutation` bus ids with
/// one tag: the tag alone keeps their keys apart in the sum.
pub fn validate_bus_tags<'a, F: TowerField>(
    endpoints: impl IntoIterator<Item = (&'a str, &'a PermutationCheckSpec)>,
) -> errors::Result<()> {
    const { assert!(F::BITS / 8 <= MAX_BYTES) };

    let bus_ids: BTreeSet<&'a str> = endpoints
        .into_iter()
        .filter(|(_, spec)| spec.kind == BusKind::Permutation)
        .map(|(bus_id, _)| bus_id)
        .collect();

    let mut tags = Vec::with_capacity(bus_ids.len());

    for bus_id in bus_ids {
        let tag = bus_tag::<F>(bus_id);

        if tag == F::ZERO {
            return Err(errors::Error::Protocol {
                protocol: "logup_bus",
                message: "Permutation bus_id derives the zero tag; \
                          its keys would match those of a bus one slot shorter",
            });
        }

        let mut bytes = [0u8; MAX_BYTES];

        tag.serialize(&mut bytes)
            .map_err(|()| errors::Error::Protocol {
                protocol: "logup_bus",
                message: "bus tag does not fit its byte width",
            })?;

        tags.push(bytes);
    }

    tags.sort_unstable();

    if tags.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(errors::Error::Protocol {
            protocol: "logup_bus",
            message: "two Permutation bus ids derive one tag; \
                      their keys would cancel across the two buses",
        });
    }

    Ok(())
}

/// Folds `table_rows` into `heights` for each `Lookup` spec, keeping the
/// running max, the per-bus `N_max` absorbed before `r_bus` is drawn.
pub fn accumulate_lookup_heights(
    specs: &[(String, PermutationCheckSpec)],
    table_rows: u64,
    heights: &mut BTreeMap<String, u64>,
) {
    for (bus_id, spec) in specs {
        if spec.kind == BusKind::Lookup {
            let entry = heights.entry(bus_id.clone()).or_insert(0);
            *entry = (*entry).max(table_rows);
        }
    }
}

/// Evaluates the row-index clock's MLE at `point` as a sum of
/// bit marginals, `F::from` being XOR-additive over char-2.
pub fn eval_row_idx_le_mle<F>(num_bytes: usize, point: &SkipPoint<F>) -> Flat<F>
where
    F: TowerField + HardwareField + From<u128>,
{
    let total_bits = (num_bytes.min(8) * 8).min(point.num_vars());

    let mut acc = Flat::from_raw(F::ZERO);
    for i in 0..total_bits {
        acc += F::from(1u128 << i).to_hardware() * point.bit_marginal(i);
    }

    acc
}

/// Evaluates one row-index byte's MLE at `point`, the char-2
/// shortcut of `eval_row_idx_le_mle` on that byte.
pub fn eval_row_idx_byte_mle<F>(byte_idx: usize, point: &SkipPoint<F>) -> Flat<F>
where
    F: TowerField + HardwareField + From<u128>,
{
    let bit_start = byte_idx.saturating_mul(8);
    if bit_start >= point.num_vars() {
        return Flat::from_raw(F::ZERO);
    }

    let end = (bit_start + 8).min(point.num_vars());

    let mut acc = Flat::from_raw(F::ZERO);
    for (j, i) in (bit_start..end).enumerate() {
        acc += F::from(1u128 << j).to_hardware() * point.bit_marginal(i);
    }

    acc
}

/// Bus column `c` from `start = α^o`: consistency at `α^(o+2c)`, bus-sum
/// at `α^(o+2c+1)`. One shared power pins only the sum of the two terms,
/// and a constant consistency residual then moves the claimed sum.
pub fn bus_alpha_weights<F: HardwareField>(
    start: Flat<F>,
    alpha: Flat<F>,
) -> impl Iterator<Item = BusWeights<F>> {
    let alpha_sq = alpha * alpha;

    core::iter::successors(Some(start), move |&w| Some(w * alpha_sq)).map(move |w| BusWeights {
        consistency: w,
        bus_sum: w * alpha,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::FixedShape;
    use alloc::format;
    use alloc::vec;
    use hekate_math::{Block8, Block128, Block256};

    fn test_service() -> Service {
        Service {
            bus_id: "svc",
            kind: BusKind::Permutation,
            slots: vec![
                ServiceSlot::Value(b"k_a"),
                ServiceSlot::Const(b"k_dom", 7),
                ServiceSlot::EmitRank,
                ServiceSlot::Value(b"k_dir"),
            ],
        }
    }

    fn tag_spec() -> PermutationCheckSpec {
        PermutationCheckSpec::new(vec![(Source::Column(0), b"k" as ChallengeLabel)], Some(1))
    }

    fn rejection(result: errors::Result<()>) -> &'static str {
        match result {
            Err(errors::Error::Protocol { message, .. }) => message,
            other => panic!("expected a protocol rejection, got {other:?}"),
        }
    }

    #[test]
    fn permutation_spec_creation() {
        let sources = vec![
            (Source::Column(0), b"kappa_0" as ChallengeLabel),
            (Source::Column(1), b"kappa_1" as ChallengeLabel),
            (Source::RowIndexLeBytes(4), b"kappa_clk" as ChallengeLabel),
        ];

        let spec = PermutationCheckSpec::new(sources, Some(2));

        assert_eq!(spec.num_sources(), 3);
        assert!(spec.has_selector());
        assert_eq!(spec.selector, Some(2));
    }

    #[test]
    fn source_variants() {
        let col = Source::Column(5);
        let cols = Source::Columns(vec![0, 1, 2, 3]);
        let clock = Source::RowIndexLeBytes(4);
        let constant = Source::Const(0x01);

        assert_eq!(col, Source::Column(5));
        assert_eq!(cols, Source::Columns(vec![0, 1, 2, 3]));
        assert_eq!(clock, Source::RowIndexLeBytes(4));
        assert_eq!(constant, Source::Const(0x01));
    }

    #[test]
    fn new_paired_populates_both_selectors() {
        let spec = PermutationCheckSpec::new_paired(
            vec![(Source::Column(0), b"k_a" as ChallengeLabel)],
            3,
            5,
            BusKind::Permutation,
        );

        assert!(spec.has_selector());
        assert!(spec.has_paired());
        assert_eq!(spec.selector, Some(3));
        assert_eq!(spec.recv_selector, Some(5));
        assert_eq!(spec.kind, BusKind::Permutation);
    }

    #[test]
    fn new_defaults_recv_selector_none() {
        let spec =
            PermutationCheckSpec::new(vec![(Source::Column(0), b"k_a" as ChallengeLabel)], Some(1));

        assert!(!spec.has_paired());
        assert_eq!(spec.recv_selector, None);
    }

    #[test]
    fn new_lookup_defaults_recv_selector_none() {
        let spec = PermutationCheckSpec::new_lookup(
            vec![(Source::Column(0), b"k_a" as ChallengeLabel)],
            Some(1),
        );

        assert!(!spec.has_paired());
        assert_eq!(spec.recv_selector, None);
    }

    #[test]
    fn shift_column_indices_covers_recv_selector() {
        let mut spec = PermutationCheckSpec::new_paired(
            vec![
                (Source::Column(0), b"k_a" as ChallengeLabel),
                (Source::Columns(vec![1, 2]), b"k_b" as ChallengeLabel),
            ],
            3,
            5,
            BusKind::Lookup,
        );

        spec.shift_column_indices(10);

        assert_eq!(spec.selector, Some(13));
        assert_eq!(spec.recv_selector, Some(15));

        match &spec.sources[0].0 {
            Source::Column(idx) => assert_eq!(*idx, 10),
            other => panic!("expected Column, got {other:?}"),
        }

        match &spec.sources[1].0 {
            Source::Columns(idxs) => assert_eq!(idxs, &vec![11, 12]),
            other => panic!("expected Columns, got {other:?}"),
        }
    }

    #[test]
    fn validate_bus_set_rejects_homoglyph_split_bus() {
        let clockless =
            PermutationCheckSpec::new(vec![(Source::Column(0), b"k" as ChallengeLabel)], Some(1));
        let other = clockless.clone();

        // A zero-width twin splits this into
        // two buses; the ASCII check blocks it.
        assert!(
            validate_bus_set(vec![("ram_link", &clockless), ("ram_link\u{200b}", &other)]).is_err()
        );
    }

    #[test]
    fn validate_bus_set_accepts_ascii_bus_id() {
        let spec =
            PermutationCheckSpec::new(vec![(Source::Column(0), b"k" as ChallengeLabel)], Some(1));

        assert!(validate_bus_set(vec![("ram_link", &spec)]).is_ok());
    }

    #[test]
    fn service_endpoints_share_schema() {
        let svc = test_service();

        let req = svc.request(&[10, 11], 12).unwrap();
        let resp = svc.respond(&[20, 21], 23).unwrap();

        let req_labels: Vec<_> = req.sources.iter().map(|(_, l)| *l).collect();
        let resp_labels: Vec<_> = resp.sources.iter().map(|(_, l)| *l).collect();

        assert_eq!(req_labels, resp_labels);
        assert_eq!(req_labels[2], EMIT_RANK_LABEL);

        assert_eq!(req.sources[0].0, Source::Column(10));
        assert_eq!(req.sources[1].0, Source::Const(7));
        assert_eq!(req.sources[2].0, Source::EmitRank(Side::Request));
        assert_eq!(req.sources[3].0, Source::Column(11));
        assert_eq!(req.selector, Some(12));

        assert_eq!(resp.sources[0].0, Source::Column(20));
        assert_eq!(resp.sources[1].0, Source::Const(7));
        assert_eq!(resp.sources[2].0, Source::EmitRank(Side::Response));
        assert_eq!(resp.sources[3].0, Source::Column(21));
        assert_eq!(resp.selector, Some(23));

        req.validate_clock_stitching("svc").unwrap();
        resp.validate_clock_stitching("svc").unwrap();

        validate_bus_set(vec![("svc", &req), ("svc", &resp)]).unwrap();
    }

    #[test]
    fn service_rejects_schema_mismatches() {
        let svc = test_service();

        assert!(svc.request(&[10], 12).is_err());
        assert!(svc.respond(&[20, 21, 22], 23).is_err());

        let lookup = Service {
            bus_id: "rom",
            kind: BusKind::Lookup,
            slots: vec![ServiceSlot::Value(b"k_a"), ServiceSlot::EmitRank],
        };

        assert!(lookup.respond(&[3], 4).is_err());

        let clockless = Service {
            bus_id: "bad",
            kind: BusKind::Permutation,
            slots: vec![ServiceSlot::Value(b"k_a")],
        };

        assert!(clockless.request(&[1], 2).is_err());

        let two_ranks = Service {
            bus_id: "bad",
            kind: BusKind::Permutation,
            slots: vec![
                ServiceSlot::EmitRank,
                ServiceSlot::Value(b"k_a"),
                ServiceSlot::EmitRank,
            ],
        };

        assert!(two_ranks.request(&[1], 2).is_err());
    }

    #[test]
    fn lookup_service_derives_lookup_specs() {
        let svc = Service {
            bus_id: "rom",
            kind: BusKind::Lookup,
            slots: vec![ServiceSlot::Value(b"k_a")],
        };

        let req = svc.request(&[1], 2).unwrap();
        let resp = svc.respond(&[3], 4).unwrap();

        assert_eq!(req.kind, BusKind::Lookup);
        assert_eq!(resp.kind, BusKind::Lookup);
        assert_eq!(req.sources.len(), 1);
    }

    #[test]
    fn column_clock_needs_waiver_whatever_its_label() {
        let spoofed = PermutationCheckSpec::new(
            vec![
                (Source::Column(0), b"k_a" as ChallengeLabel),
                (Source::Column(1), EMIT_RANK_LABEL),
            ],
            Some(2),
        );

        assert!(spoofed.validate_clock_stitching("svc").is_err());

        spoofed
            .with_clock_waiver(
                "see permutation/mod.rs: a body constraint forces per-row uniqueness",
            )
            .validate_clock_stitching("svc")
            .unwrap();
    }

    #[test]
    fn witness_clock_phase_is_rejected() {
        let phased = PermutationCheckSpec::new(
            vec![
                (Source::Column(10), b"k_a" as ChallengeLabel),
                (Source::RowIndexByte(0), b"k_clk_b0" as ChallengeLabel),
                (Source::PhaseColumn(60), b"k_clk_b1" as ChallengeLabel),
            ],
            Some(12),
        );
        let specs = vec![(String::from("svc"), phased)];

        let selector_only = vec![FixedColumn::<Block128> {
            col_idx: 12,
            shape: FixedShape::Periodic {
                period: 1,
                values: vec![Block128::ONE],
            },
        }];

        assert!(validate_fixed_selectors(&specs, &selector_only).is_err());

        let mut pinned = selector_only;
        pinned.push(FixedColumn {
            col_idx: 60,
            shape: FixedShape::Periodic {
                period: 2,
                values: vec![Block128::ZERO, Block128::ONE],
            },
        });

        validate_fixed_selectors(&specs, &pinned).unwrap();

        let mut substituted = pinned;
        substituted[1].shape = FixedShape::LastRow;

        assert!(validate_fixed_selectors(&specs, &substituted).is_err());
    }

    #[test]
    fn bus_alpha_weights_take_consecutive_powers() {
        let alpha = Block128::from(0x9E37_79B9u128).to_hardware();
        let start = Block128::from(0x1234u128).to_hardware();

        let mut expected = start;
        for w in bus_alpha_weights(start, alpha).take(4) {
            assert_eq!(w.consistency, expected);
            expected *= alpha;

            assert_eq!(w.bus_sum, expected);
            expected *= alpha;
        }
    }

    #[test]
    fn two_bus_ids_with_one_tag_rejected() {
        let spec = tag_spec();
        let mut seen: Vec<(Block8, String)> = Vec::new();

        let (first, second) = (0..4096)
            .map(|i| format!("bus_{i}"))
            .find_map(|id| {
                let tag = bus_tag::<Block8>(&id);

                if tag == Block8::ZERO {
                    return None;
                }

                let twin = seen.iter().find(|(seen_tag, _)| *seen_tag == tag);
                let pair = twin.map(|(_, other)| (other.clone(), id.clone()));

                seen.push((tag, id));

                pair
            })
            .unwrap();

        let endpoints = [(first.as_str(), &spec), (second.as_str(), &spec)];

        assert!(
            rejection(validate_bus_tags::<Block8>(endpoints))
                .starts_with("two Permutation bus ids derive one tag")
        );

        validate_bus_tags::<Block256>(endpoints).unwrap();
    }

    #[test]
    fn zero_tag_rejected() {
        let spec = tag_spec();

        let zero = (0..65536)
            .map(|i| format!("bus_{i}"))
            .find(|id| bus_tag::<Block8>(id) == Block8::ZERO)
            .unwrap();

        let endpoints = [(zero.as_str(), &spec)];

        assert!(
            rejection(validate_bus_tags::<Block8>(endpoints))
                .starts_with("Permutation bus_id derives the zero tag")
        );

        validate_bus_tags::<Block256>(endpoints).unwrap();
    }

    #[test]
    fn endpoints_of_one_bus_pass_tag_check() {
        let svc = test_service();

        let req = svc.request(&[10, 11], 12).unwrap();
        let resp = svc.respond(&[20, 21], 23).unwrap();

        validate_bus_tags::<Block128>([("svc", &req), ("svc", &resp)]).unwrap();
    }

    #[test]
    fn alpha_schedule_gives_each_check_its_own_power() {
        let alpha = Block128::from(0x9E37_79B9u128).to_hardware();
        let schedule = AlphaSchedule {
            roots: 3,
            boundary: 2,
            blinds: 1,
            buses: 4,
        };

        let mut seen: Vec<Flat<Block128>> = schedule.powers(alpha).collect();
        for w in schedule.bus_weights(alpha) {
            seen.extend([w.consistency, w.bus_sum]);
        }

        let expected: Vec<Flat<Block128>> = (0..schedule.terms())
            .map(|k| AlphaSchedule::power(k, alpha))
            .collect();

        assert_eq!(seen, expected);
        assert!(
            seen.iter()
                .enumerate()
                .all(|(i, a)| seen[i + 1..].iter().all(|b| a != b))
        );
    }

    #[test]
    fn first_pin_matches_scan() {
        // Columns out of order with gaps,
        // 7 pinned twice and 2 three times.
        let columns = [7, 2, 7, 0, 9, 2, 2, usize::MAX, 4];

        let pins = PinIndex::new(columns);
        for col in (0..12).chain([usize::MAX - 1, usize::MAX]) {
            assert_eq!(
                pins.first_on(col),
                columns.iter().position(|&pinned| pinned == col)
            );
        }

        assert_eq!(PinIndex::new([]).first_on(0), None);
    }
}
