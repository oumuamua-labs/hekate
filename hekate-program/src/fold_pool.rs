// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! The fold pool, every table's committed polynomials
//! in one fold with each unit's placement and role.

use alloc::vec;
use alloc::vec::Vec;
use core::iter;
use core::ops::Range;
use hekate_core::config::{self, Config};
use hekate_core::errors::{self, Error};
use hekate_core::fold::{CodeField, FoldLayout, PolyKind, PolyShape, noise_cells, noise_cells_of};
use hekate_core::tensor::TensorProduct;
use hekate_core::trace::ColumnType;
use hekate_math::{Flat, HardwareField};

use crate::expander::RingSwitchPlan;

const MAX_CUT: usize = 2;

/// Per-unit claim weights `η^σ(u)·eq(ρ_k, b(u))`
/// and the next-row factor `η^Σ`.
pub struct UnitWeights<F> {
    /// One weight per unit of a table, in plan order.
    pub units: Vec<Flat<F>>,

    /// `η^Σ`, scaling every next-row claim.
    pub shift: Flat<F>,
}

/// Groups units that take one row weight: their field, and
/// whether they ship next-row claims, which adds `η^Σ·K_w`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnitClass {
    pub field: ColumnType,
    pub next: bool,
}

#[derive(Clone, Copy)]
struct Placement {
    poly: usize,
    block: usize,
    sigma: usize,
}

/// One table's units placed in its trace polynomials
/// and, with a bus, its helper polynomial.
pub struct PoolTable {
    /// Units, blinds and `h` columns of the table.
    pub plan: RingSwitchPlan,

    /// `n_i`, the table's row variables.
    pub num_vars: usize,

    /// The main trace polynomial's index in the layout.
    pub trace: usize,

    /// Trace polynomials past the main, empty unless split.
    pub pieces: Range<usize>,

    /// The helper polynomial's index, if the table has `h`.
    pub helper: Option<usize>,

    /// The fixed polynomial's index, if the
    /// table commits pins or rank clocks there.
    pub fixed: Option<usize>,

    units: Vec<Option<Placement>>,
}

impl PoolTable {
    /// Returns the table's data polynomials: the main, its
    /// pieces in block order, its helper, then its fixed one.
    pub fn polys(&self) -> impl Iterator<Item = usize> {
        iter::once(self.trace)
            .chain(self.pieces.clone())
            .chain(self.helper)
            .chain(self.fixed)
    }
}

struct PolyWeights<F: HardwareField> {
    poly: usize,
    first_role: usize,
    role_powers: Vec<Flat<F>>,
    eq: TensorProduct<F>,
}

/// Every table's committed polynomials in one fold:
/// the layout, each unit's placement and role.
pub struct FoldPool {
    /// Geometry of the fold over every polynomial.
    layout: FoldLayout,

    /// Tables in pool order: chiplets, then main.
    tables: Vec<PoolTable>,

    /// Each trace polynomial's table and plan blocks.
    runs: Vec<(usize, Range<usize>)>,

    /// Leading noise blocks of each data polynomial.
    noise_blocks: Vec<usize>,

    /// Each data polynomial's first role, `Σ` after the last.
    role_base: Vec<usize>,

    /// `θ̄`, the block challenges drawn.
    rho_vars: usize,
}

impl FoldPool {
    /// Lays out every table's polynomials in one fold,
    /// in pool order; errors as [`FoldLayout::new`] does.
    pub fn new(tables: &[(&RingSwitchPlan, usize)], config: &Config) -> errors::Result<Self> {
        config.check_fold()?;

        let log_inv_rate = config.code_rate.log_inv_rate() as usize;

        if let Some(&(_, num_vars)) = tables
            .iter()
            .find(|&&(_, num_vars)| num_vars + log_inv_rate >= usize::BITS as usize)
        {
            return Err(config::Error::PoolAboveWord {
                num_vars,
                log_inv_rate,
            }
            .into());
        }

        let plans: Vec<RingSwitchPlan> = tables
            .iter()
            .map(|&(plan, _)| match config.zero_knowledge {
                true => plan.pooled(),
                false => Ok(plan.clone()),
            })
            .collect::<errors::Result<_>>()?;

        let heights: Vec<usize> = tables.iter().map(|&(_, num_vars)| num_vars).collect();

        let whole: Vec<Vec<Range<usize>>> = plans
            .iter()
            .map(|plan| iter::once(0..plan.trace_blocks()).collect())
            .collect();

        let geometry = Config {
            min_security_bits: 0,
            ..config.clone()
        };

        let mut best = Arrangement::new(&plans, &heights, &whole, &geometry)?;

        let top = best.layout.num_vars();

        let natural: Vec<usize> = best
            .layout
            .polys()
            .iter()
            .map(|fold| fold.shape.vars())
            .collect();

        let unsplit: Vec<usize> = best
            .helpers
            .iter()
            .chain(&best.fixed)
            .flatten()
            .copied()
            .collect();

        for cut in 1..=MAX_CUT {
            let Some(target) = top.checked_sub(cut) else {
                break;
            };

            let Some(runs) = split_runs(&plans, &heights, &natural, &unsplit, target, config)
            else {
                continue;
            };

            let split = Arrangement::new(&plans, &heights, &runs, &geometry)?;

            if split.layout.num_vars() == target
                && committed_cells(&split.layout) < committed_cells(&best.layout)
            {
                best = split;
            }
        }

        let layout = FoldLayout::new(config, &best.shapes)?;

        let Arrangement {
            noise,
            runs,
            pieces,
            helpers,
            fixed,
            ..
        } = best;

        let mut poly_roles = vec![0usize; noise.len()];
        let mut placed = Vec::with_capacity(plans.len());

        for (i, plan) in plans.iter().enumerate() {
            let helper_noise = helpers[i].map_or(0, |h| noise[h]);
            let fixed_noise = fixed[i].map_or(0, |f| noise[f]);
            let trace_polys: Vec<usize> = iter::once(i).chain(pieces[i].clone()).collect();

            let mut trace_fills: Vec<Vec<usize>> = trace_polys
                .iter()
                .map(|&poly| vec![0usize; noise[poly] + runs[poly].1.len()])
                .collect();
            let mut helper_fill = vec![0usize; helper_noise + plan.h_cols + plan.h_blinds];
            let mut fixed_fill = vec![0usize; fixed_noise + plan.fixed_blocks()];
            let mut units = Vec::with_capacity(plan.num_units);

            for placement in plan.unit_blocks() {
                let Some((kind, block)) = placement else {
                    units.push(None);
                    continue;
                };

                let (poly, block, fill) = match (kind, helpers[i], fixed[i]) {
                    (PolyKind::Trace, _, _) => {
                        let Some(k) = trace_polys
                            .iter()
                            .position(|&poly| runs[poly].1.contains(&block))
                        else {
                            return Err(Error::Protocol {
                                protocol: "fold_pool",
                                message: "trace unit outside its table's runs",
                            });
                        };

                        let poly = trace_polys[k];

                        (
                            poly,
                            noise[poly] + block - runs[poly].1.start,
                            &mut trace_fills[k],
                        )
                    }
                    (PolyKind::Helper, Some(helper), _) => {
                        (helper, helper_noise + block, &mut helper_fill)
                    }
                    (PolyKind::Helper, None, _) => {
                        return Err(Error::Protocol {
                            protocol: "fold_pool",
                            message: "helper unit without a helper polynomial",
                        });
                    }
                    (PolyKind::Fixed, _, Some(poly)) => {
                        (poly, fixed_noise + block, &mut fixed_fill)
                    }
                    (PolyKind::Fixed, _, None) => {
                        return Err(Error::Protocol {
                            protocol: "fold_pool",
                            message: "fixed unit without a fixed polynomial",
                        });
                    }
                    (PolyKind::Mask, _, _) => {
                        return Err(Error::Protocol {
                            protocol: "fold_pool",
                            message: "table unit placed in a mask",
                        });
                    }
                };

                let role = fill[block];

                fill[block] += 1;
                poly_roles[poly] = poly_roles[poly].max(role + 1);

                units.push(Some((poly, block, role)));
            }

            placed.push(units);
        }

        let mut role_base = vec![0usize; poly_roles.len() + 1];
        for (k, &roles) in poly_roles.iter().enumerate() {
            role_base[k + 1] = role_base[k] + roles;
        }

        let tables = plans
            .into_iter()
            .zip(heights)
            .zip(placed)
            .zip(pieces)
            .zip(helpers)
            .zip(fixed)
            .enumerate()
            .map(
                |(i, (((((plan, num_vars), units), pieces), helper), fixed))| PoolTable {
                    plan,
                    num_vars,
                    trace: i,
                    pieces,
                    helper,
                    fixed,
                    units: units
                        .into_iter()
                        .map(|unit| {
                            unit.map(|(poly, block, role)| Placement {
                                poly,
                                block,
                                sigma: role_base[poly] + role,
                            })
                        })
                        .collect(),
                },
            )
            .collect();

        let rho_vars = layout
            .polys()
            .iter()
            .map(|p| p.vars - p.shape.row_vars)
            .max()
            .unwrap_or(0);

        Ok(Self {
            layout,
            tables,
            runs,
            noise_blocks: noise,
            role_base,
            rho_vars,
        })
    }

    /// Returns the fold's geometry over every polynomial.
    pub fn layout(&self) -> &FoldLayout {
        &self.layout
    }

    /// Returns the pooled tables: chiplets, then main.
    pub fn tables(&self) -> &[PoolTable] {
        &self.tables
    }

    /// Returns the noise blocks leading polynomial `poly`, none for a mask.
    pub fn noise_blocks(&self, poly: usize) -> usize {
        self.noise_blocks.get(poly).copied().unwrap_or(0)
    }

    /// Returns the count of trace polynomials,
    /// mains then pieces, which lead the layout.
    pub fn trace_polys(&self) -> usize {
        self.runs.len()
    }

    /// Returns trace polynomial `poly`'s table and the plan
    /// blocks it holds, `None` past the trace polynomials.
    pub fn trace_run(&self, poly: usize) -> Option<(usize, Range<usize>)> {
        self.runs.get(poly).cloned()
    }

    /// Returns `Σ`, the count of unit roles across the pool.
    pub fn num_sigma(&self) -> usize {
        self.role_base.last().copied().unwrap_or(0)
    }

    /// Returns `θ̄`, the count of block challenges the eval draws.
    pub fn rho_vars(&self) -> usize {
        self.rho_vars
    }

    /// Returns whether some table carries a unit over a proper subfield.
    pub fn has_subfield_units(&self) -> bool {
        self.tables.iter().any(|t| t.plan.has_subfield_units())
    }

    /// Returns `θ'_k`, polynomial `poly`'s block variables after padding.
    pub fn block_vars(&self, poly: usize) -> usize {
        let fold = &self.layout.polys()[poly];

        fold.vars - fold.shape.row_vars
    }

    /// Computes table `table`'s per-unit claim weights and next-row factor;
    /// errors unless `rho` holds the pool's `θ̄` block challenges.
    pub fn unit_weights<F: HardwareField>(
        &self,
        table: usize,
        eta: Flat<F>,
        rho: &[Flat<F>],
    ) -> errors::Result<UnitWeights<F>> {
        if rho.len() != self.rho_vars {
            return Err(Error::Protocol {
                protocol: "fold_pool",
                message: "block challenge count does not match the pool",
            });
        }

        let t = &self.tables[table];

        let polys: Vec<PolyWeights<F>> = t
            .polys()
            .map(|poly| {
                let roles = self.role_base[poly]..self.role_base[poly + 1];
                let first = power(eta, roles.start);

                PolyWeights {
                    poly,
                    first_role: roles.start,
                    role_powers: iter::successors(Some(first), |&p| Some(p * eta))
                        .take(roles.len())
                        .collect(),
                    eq: TensorProduct::new(rho[..self.block_vars(poly)].to_vec()),
                }
            })
            .collect();

        let mut units = Vec::with_capacity(t.units.len());
        for placement in &t.units {
            let weight = match placement {
                Some(p) => {
                    let Some(at) = polys.iter().find(|at| at.poly == p.poly) else {
                        return Err(Error::Protocol {
                            protocol: "fold_pool",
                            message: "unit placed outside its table's polynomials",
                        });
                    };

                    at.role_powers[p.sigma - at.first_role] * at.eq.evaluate_at_index(p.block)
                }
                None => Flat::from_raw(F::ZERO),
            };

            units.push(weight);
        }

        Ok(UnitWeights {
            units,
            shift: power(eta, self.num_sigma()),
        })
    }

    /// Sums `weights` per block of polynomial `poly`, one vector
    /// per unit class it holds; a block without units weighs zero.
    pub fn block_weights<F: HardwareField>(
        &self,
        table: usize,
        poly: usize,
        weights: &UnitWeights<F>,
    ) -> Vec<(UnitClass, Vec<Flat<F>>)> {
        let t = &self.tables[table];
        let zero = Flat::from_raw(F::ZERO);
        let blocks = 1 << self.block_vars(poly);

        let mut classes: Vec<(UnitClass, Vec<Flat<F>>)> = Vec::new();
        for (u, unit) in t.plan.units.iter().enumerate() {
            let Some(p) = t.units[u].filter(|p| p.poly == poly) else {
                continue;
            };

            let class = UnitClass {
                field: unit.field,
                next: unit.next,
            };

            let k = match classes.iter().position(|(c, _)| *c == class) {
                Some(k) => k,
                None => {
                    classes.push((class, vec![zero; blocks]));
                    classes.len() - 1
                }
            };

            classes[k].1[p.block] += weights.units[u];
        }

        classes
    }

    /// Evaluates [`Self::block_weights`] of polynomial
    /// `poly` at the block point `r_b`, class by class.
    pub fn block_weights_at<F: HardwareField>(
        &self,
        table: usize,
        poly: usize,
        weights: &UnitWeights<F>,
        r_b: &[Flat<F>],
    ) -> Vec<(UnitClass, Flat<F>)> {
        let t = &self.tables[table];
        let eq = TensorProduct::new(r_b.to_vec());

        let mut classes: Vec<(UnitClass, Flat<F>)> = Vec::new();
        for (u, unit) in t.plan.units.iter().enumerate() {
            let Some(p) = t.units[u].filter(|p| p.poly == poly) else {
                continue;
            };

            let class = UnitClass {
                field: unit.field,
                next: unit.next,
            };

            let weight = weights.units[u] * eq.evaluate_at_index(p.block);

            match classes.iter_mut().find(|(c, _)| *c == class) {
                Some((_, sum)) => *sum += weight,
                None => classes.push((class, weight)),
            }
        }

        classes
    }
}

struct Arrangement {
    layout: FoldLayout,
    shapes: Vec<PolyShape>,
    noise: Vec<usize>,
    runs: Vec<(usize, Range<usize>)>,
    pieces: Vec<Range<usize>>,
    helpers: Vec<Option<usize>>,
    fixed: Vec<Option<usize>>,
}

impl Arrangement {
    fn new(
        plans: &[RingSwitchPlan],
        heights: &[usize],
        table_runs: &[Vec<Range<usize>>],
        config: &Config,
    ) -> errors::Result<Self> {
        let mut polys: Vec<(PolyKind, usize, usize, usize, CodeField)> = Vec::new();
        let mut runs = Vec::new();

        for (i, (plan, ranges)) in plans.iter().zip(table_runs).enumerate() {
            let Some(main) = ranges.first() else {
                return Err(Error::Protocol {
                    protocol: "fold_pool",
                    message: "table without a main run",
                });
            };

            polys.push((
                PolyKind::Trace,
                heights[i],
                main.len(),
                plan.blind_cols,
                data_cells(plan),
            ));

            runs.push((i, main.clone()));
        }

        let mut pieces = Vec::with_capacity(plans.len());
        for (i, (plan, ranges)) in plans.iter().zip(table_runs).enumerate() {
            let first = polys.len();
            for range in ranges.iter().skip(1) {
                polys.push((
                    PolyKind::Trace,
                    heights[i],
                    range.len(),
                    0,
                    data_cells(plan),
                ));

                runs.push((i, range.clone()));
            }

            pieces.push(first..polys.len());
        }

        let mut helpers = Vec::with_capacity(plans.len());
        for (plan, &num_vars) in plans.iter().zip(heights) {
            let helper = match plan.h_cols {
                0 => None,
                h_cols => {
                    polys.push((
                        PolyKind::Helper,
                        num_vars,
                        h_cols + plan.h_blinds,
                        plan.h_blinds,
                        CodeField::B128,
                    ));

                    Some(polys.len() - 1)
                }
            };

            helpers.push(helper);
        }

        let mut fixed = Vec::with_capacity(plans.len());
        for (plan, &num_vars) in plans.iter().zip(heights) {
            let poly = match plan.fixed_blocks() {
                0 => None,
                blocks => {
                    polys.push((PolyKind::Fixed, num_vars, blocks, 0, fixed_cells(plan)));

                    Some(polys.len() - 1)
                }
            };

            fixed.push(poly);
        }

        let shapes_with = |noise: &[usize]| -> Vec<PolyShape> {
            polys
                .iter()
                .zip(noise)
                .map(
                    |(&(kind, row_vars, blocks, blinds, cells), &noise)| PolyShape {
                        kind,
                        row_vars,
                        block_vars: ceil_log2(noise + blocks),
                        uniform_blocks: noise + blinds,
                        cells,
                    },
                )
                .collect()
        };

        let mut noise = vec![0; polys.len()];
        let shapes = loop {
            let shapes = shapes_with(&noise);
            let grown: Vec<usize> = noise_cells_of(config, &shapes)?
                .into_iter()
                .zip(&polys)
                .zip(&noise)
                .map(|((cells, &(_, row_vars, _, blinds, _)), &noise)| {
                    noise.max(cells.div_ceil(1 << row_vars).saturating_sub(blinds))
                })
                .collect();

            if grown == noise {
                break shapes;
            }

            noise = grown;
        };

        Ok(Self {
            layout: FoldLayout::new(config, &shapes)?,
            shapes,
            noise,
            runs,
            pieces,
            helpers,
            fixed,
        })
    }
}

/// `⌈log2 n⌉`, 0 at `n = 0`.
fn ceil_log2(n: usize) -> usize {
    n.next_power_of_two().trailing_zeros() as usize
}

/// Returns the narrowest code field holding `plan`'s
/// data columns, its blind and fixed columns left out.
fn data_cells(plan: &RingSwitchPlan) -> CodeField {
    let data = plan.phys_rs.len() - plan.blind_cols;

    (0..data)
        .filter(|p| plan.fixed_columns().binary_search(p).is_err())
        .map(|p| code_field(plan.phys_rs[p]))
        .max()
        .unwrap_or(CodeField::B32)
}

/// Returns the narrowest code field holding `plan`'s
/// fixed columns, and GF(2^128) once it has a clock.
fn fixed_cells(plan: &RingSwitchPlan) -> CodeField {
    let clocks = plan.fixed_blocks() > plan.fixed_columns().len();

    plan.fixed_columns()
        .iter()
        .map(|&p| code_field(plan.phys_rs[p]))
        .chain(clocks.then_some(CodeField::B128))
        .max()
        .unwrap_or(CodeField::B32)
}

fn code_field(ct: ColumnType) -> CodeField {
    match ct {
        ColumnType::B64 => CodeField::B64,
        ColumnType::B128 => CodeField::B128,
        _ => CodeField::B32,
    }
}

fn split_runs(
    plans: &[RingSwitchPlan],
    heights: &[usize],
    natural: &[usize],
    unsplit: &[usize],
    target: usize,
    config: &Config,
) -> Option<Vec<Vec<Range<usize>>>> {
    if unsplit.iter().any(|&poly| natural[poly] > target) {
        return None;
    }

    let arity_log = config.fold_arity_log;

    let noise = |leaf_vars: usize, rows: usize| match config.zero_knowledge {
        true => noise_cells(config.num_queries, leaf_vars).div_ceil(1 << rows),
        false => 0,
    };

    let mut runs = Vec::with_capacity(plans.len());
    for (i, plan) in plans.iter().enumerate() {
        let blocks = plan.trace_blocks();

        if natural[i] <= target {
            runs.push(iter::once(0..blocks).collect());
            continue;
        }

        let rows = heights[i];
        let piece_vars = target.checked_sub(arity_log).filter(|&v| v >= rows)?;
        let blinds = plan.blind_cols;

        let main_noise = noise(arity_log, rows).saturating_sub(blinds);
        let main_end = (1usize << (target - rows))
            .checked_sub(main_noise)
            .filter(|&end| end >= blinds)?
            .min(blocks);

        let piece_data = (1usize << (piece_vars - rows))
            .checked_sub(noise(0, rows))
            .filter(|&data| data > 0)?;

        let mut table_runs: Vec<Range<usize>> = iter::once(0..main_end).collect();
        let mut start = main_end;

        while start < blocks {
            let end = (start + piece_data).min(blocks);

            table_runs.push(start..end);

            start = end;
        }

        runs.push(table_runs);
    }

    Some(runs)
}

fn committed_cells(layout: &FoldLayout) -> usize {
    layout
        .polys()
        .iter()
        .fold(0usize, |cells, fold| cells.saturating_add(1 << fold.vars))
}

fn power<F: HardwareField>(base: Flat<F>, mut exponent: usize) -> Flat<F> {
    let mut square = base;
    let mut acc = Flat::from_raw(F::ONE);

    while exponent > 0 {
        if exponent & 1 == 1 {
            acc *= square;
        }

        square *= square;
        exponent >>= 1;
    }

    acc
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expander::{FixedBlocks, VirtualExpander};
    use hekate_core::config::MAX_FOLD_ARITY_LOG;
    use hekate_core::trace::ColumnType;
    use hekate_math::{Block128, TowerField};

    type F = Block128;

    fn xorshift(seed: u128) -> impl FnMut() -> Flat<F> {
        let mut state = seed;

        move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;

            Block128(state).to_hardware()
        }
    }

    fn small(zero_knowledge: bool) -> Config {
        Config {
            num_queries: 2,
            fold_arity_log: 1,
            early_stop_vars: 0,
            min_security_bits: 0,
            zero_knowledge,
            ..Config::prod()
        }
    }

    fn check_batched_claims(plan: &RingSwitchPlan, config: &Config, seed: u128) {
        let num_vars = 4;
        let rows = 1 << num_vars;

        let pool = FoldPool::new(&[(plan, num_vars)], config).unwrap();
        let table = &pool.tables()[0];

        let mut next = xorshift(seed);
        let mut column = || -> Vec<Flat<F>> { (0..rows).map(|_| next()).collect() };

        let trace: Vec<Vec<Flat<F>>> = (0..plan.phys_rs.len()).map(|_| column()).collect();
        let helper: Vec<Vec<Flat<F>>> =
            (0..plan.h_cols + plan.h_blinds).map(|_| column()).collect();
        let fixed: Vec<Vec<Flat<F>>> = (0..plan.fixed_blocks()).map(|_| column()).collect();

        let point: Vec<Flat<F>> = (0..num_vars).map(|_| next()).collect();
        let eta = next();
        let rho: Vec<Flat<F>> = (0..pool.rho_vars()).map(|_| next()).collect();
        let weights = pool.unit_weights(0, eta, &rho).unwrap();

        let eq = TensorProduct::new(point);

        let omega = |x: usize, shifted: bool| match shifted {
            true => {
                eq.evaluate_at_index(x)
                    + weights.shift * eq.evaluate_at_index((x + rows - 1) % rows)
            }
            false => eq.evaluate_at_index(x),
        };

        let zero = Flat::from_raw(F::ZERO);

        let claim = |f: &[Flat<F>], shifted: bool| {
            (0..rows).fold(zero, |acc, x| acc + omega(x, shifted) * f[x])
        };

        let mut target = zero;
        for (u, placement) in table.plan.unit_blocks().into_iter().enumerate() {
            let column = match placement {
                None => continue,
                Some((PolyKind::Trace, block)) => &trace[block],
                Some((PolyKind::Helper, block)) => &helper[block],
                Some((PolyKind::Fixed, block)) => &fixed[block],
                Some((PolyKind::Mask, _)) => unreachable!("a plan places no unit in a mask"),
            };

            target += weights.units[u] * claim(column, table.plan.units[u].next);
        }

        let mut sum = zero;
        for poly in table.polys() {
            let noise = pool.noise_blocks(poly);

            let column_of = |block: usize| {
                let local = block.checked_sub(noise)?;

                match pool.trace_run(poly) {
                    Some((_, run)) => run.clone().nth(local).and_then(|b| trace.get(b)),
                    None if table.fixed == Some(poly) => fixed.get(local),
                    None => helper.get(local),
                }
            };

            for (class, class_weights) in pool.block_weights(0, poly, &weights) {
                for (block, &w) in class_weights.iter().enumerate() {
                    match column_of(block) {
                        Some(f) => sum += w * claim(f, class.next),
                        None => assert_eq!(w, zero, "poly {poly} block {block} holds no unit"),
                    }
                }
            }
        }

        assert_eq!(sum, target);
    }

    #[test]
    fn block_weights_reproduce_batched_claims() {
        for next_read in [[true; 3], [false; 3], [false, true, false]] {
            let plan = RingSwitchPlan::new(&[ColumnType::B32; 3], None, 1, 2, &next_read).unwrap();
            check_batched_claims(&plan, &small(true), 0x94_0301);
        }
    }

    #[test]
    fn units_sharing_block_take_distinct_roles() {
        let expander = VirtualExpander::new()
            .pass_through(2, ColumnType::B32)
            .reuse_pass_through(0, 1)
            .build()
            .unwrap();

        let plan = RingSwitchPlan::new(
            &[ColumnType::B32; 2],
            Some(&expander.expansion_entries()),
            0,
            0,
            &[true; 3],
        )
        .unwrap();

        let pool = FoldPool::new(&[(&plan, 3)], &small(false)).unwrap();

        let mut next = xorshift(0x94_0302);

        let eta = next();
        let rho: Vec<Flat<F>> = (0..pool.rho_vars()).map(|_| next()).collect();
        let weights = pool.unit_weights(0, eta, &rho).unwrap();

        assert_eq!(pool.num_sigma(), 2);
        assert_eq!(weights.shift, eta * eta);
        assert_ne!(weights.units[0], weights.units[2]);
        assert_eq!(weights.units[2], eta * weights.units[0]);
    }

    #[test]
    fn roles_run_over_polynomials_and_small_tables_pad() {
        let wide = RingSwitchPlan::new(&[ColumnType::B32; 3], None, 1, 2, &[true; 3]).unwrap();
        let narrow = RingSwitchPlan::new(&[ColumnType::B32; 1], None, 1, 0, &[true; 1]).unwrap();

        let pool = FoldPool::new(&[(&wide, 6), (&narrow, 4)], &small(true)).unwrap();
        let [wide_table, narrow_table] = pool.tables() else {
            panic!("two tables");
        };

        assert_eq!((wide_table.trace, narrow_table.trace), (0, 1));
        assert_eq!((wide_table.helper, narrow_table.helper), (Some(2), None));
        assert_eq!(pool.num_sigma(), 3);

        let top = pool.layout().num_vars();
        let narrow_poly = &pool.layout().polys()[narrow_table.trace];

        assert_eq!(top, 6 + 2);
        assert_eq!(narrow_poly.vars, top - 1);
        assert_eq!(pool.block_vars(narrow_table.trace), top - 1 - 4);
        assert_eq!(pool.rho_vars(), pool.block_vars(narrow_table.trace));
    }

    #[test]
    fn block_weights_at_reads_dense_weights_at_point() {
        let expander = VirtualExpander::new()
            .expand_bits(1, ColumnType::B32)
            .pass_through(2, ColumnType::B32)
            .build()
            .unwrap();

        let next_read: Vec<bool> = (0..34).map(|c| c % 3 == 0).collect();
        let plan = RingSwitchPlan::new(
            &[ColumnType::B32; 3],
            Some(&expander.expansion_entries()),
            1,
            2,
            &next_read,
        )
        .unwrap();

        let pool = FoldPool::new(&[(&plan, 4)], &small(true)).unwrap();
        let table = &pool.tables()[0];

        let mut next = xorshift(0x94_0303);

        let eta = next();
        let rho: Vec<Flat<F>> = (0..pool.rho_vars()).map(|_| next()).collect();
        let weights = pool.unit_weights(0, eta, &rho).unwrap();

        for poly in [table.trace, table.helper.unwrap()] {
            let r_b: Vec<Flat<F>> = (0..pool.block_vars(poly)).map(|_| next()).collect();
            let eq = TensorProduct::new(r_b.clone());

            let at_point = |dense: &[Flat<F>]| {
                dense
                    .iter()
                    .enumerate()
                    .fold(Flat::from_raw(F::ZERO), |acc, (b, &w)| {
                        acc + w * eq.evaluate_at_index(b)
                    })
            };

            let dense: Vec<(UnitClass, Flat<F>)> = pool
                .block_weights(0, poly, &weights)
                .iter()
                .map(|(class, w)| (*class, at_point(w)))
                .collect();

            assert_eq!(pool.block_weights_at(0, poly, &weights, &r_b), dense);
        }

        assert!(plan.has_subfield_units());
    }

    #[test]
    fn blinds_carry_noise_of_tall_tables() {
        let config = Config::prod();
        let row_vars = noise_cells(config.num_queries, config.fold_arity_log)
            .next_power_of_two()
            .ilog2() as usize;

        let plan = RingSwitchPlan::new(&[ColumnType::B32; 3], None, 1, 2, &[true; 3]).unwrap();
        let pool = FoldPool::new(&[(&plan, row_vars)], &config).unwrap();
        let table = &pool.tables()[0];
        let helper = table.helper.unwrap();

        assert_eq!(pool.noise_blocks(table.trace), 0);
        assert_eq!(pool.noise_blocks(helper), 0);
        assert_eq!(pool.block_vars(table.trace), 1);
        assert_eq!(pool.block_vars(helper), 2);
    }

    #[test]
    fn short_table_noise_fills_blocks_past_blinds() {
        let row_vars = 8;
        let config = Config::prod();

        let plan = RingSwitchPlan::new(&[ColumnType::B32; 3], None, 1, 2, &[true; 3]).unwrap();
        let pool = FoldPool::new(&[(&plan, row_vars)], &config).unwrap();
        let table = &pool.tables()[0];

        for poly in [table.trace, table.helper.unwrap()] {
            let leaf_vars = pool.layout().polys()[poly].leaf_vars;
            let uniform = noise_cells(config.num_queries, leaf_vars).div_ceil(1 << row_vars);

            assert_eq!(pool.noise_blocks(poly), uniform - 1);
        }
    }

    #[test]
    fn table_past_word_rejected() {
        let plan = RingSwitchPlan::new(&[ColumnType::B32; 3], None, 1, 2, &[true; 3]).unwrap();
        let num_vars = usize::BITS as usize - 1;

        assert!(matches!(
            FoldPool::new(&[(&plan, num_vars)], &Config::prod()),
            Err(Error::Config(config::Error::PoolAboveWord { .. }))
        ));
    }

    #[test]
    fn arity_outside_cap_rejected_before_noise_layout() {
        let plan = RingSwitchPlan::new(&[ColumnType::B32; 3], None, 1, 2, &[true; 3]).unwrap();

        for fold_arity_log in [0, MAX_FOLD_ARITY_LOG + 1] {
            let pool = FoldPool::new(
                &[(&plan, 8)],
                &Config {
                    fold_arity_log,
                    ..Config::prod()
                },
            );

            assert!(matches!(
                pool,
                Err(Error::Config(config::Error::FoldArity { .. }))
            ));
        }
    }

    #[test]
    fn wide_table_splits_one_level_down() {
        let plan = RingSwitchPlan::new(&[ColumnType::B128; 9], None, 1, 0, &[true; 9]).unwrap();
        let pool = FoldPool::new(&[(&plan, 4)], &small(true)).unwrap();
        let table = &pool.tables()[0];

        assert_eq!(pool.layout().num_vars(), 7);
        assert_eq!(table.pieces, 1..2);
        assert_eq!(pool.trace_polys(), 2);
        assert_eq!(pool.trace_run(0), Some((0, 0..7)));
        assert_eq!(pool.trace_run(1), Some((0, 7..10)));
        assert_eq!(pool.trace_run(2), None);
        assert_eq!(committed_cells(pool.layout()), 320);
    }

    #[test]
    fn base_mode_split_takes_deeper_cut() {
        let plan = RingSwitchPlan::new(&[ColumnType::B32; 9], None, 0, 0, &[true; 9]).unwrap();
        let pool = FoldPool::new(&[(&plan, 4)], &small(false)).unwrap();
        let table = &pool.tables()[0];

        assert_eq!(pool.layout().num_vars(), 6);
        assert_eq!(table.pieces, 1..4);

        let runs: Vec<_> = (0..pool.trace_polys())
            .map(|poly| pool.trace_run(poly).unwrap().1)
            .collect();

        assert_eq!(runs, [0..4, 4..6, 6..8, 8..9]);
        assert_eq!(committed_cells(pool.layout()), 160);
    }

    #[test]
    fn split_table_block_weights_reproduce_batched_claims() {
        let next_read: Vec<bool> = (0..9).map(|c| c % 2 == 0).collect();
        let plan = RingSwitchPlan::new(&[ColumnType::B128; 9], None, 1, 2, &next_read).unwrap();
        let pool = FoldPool::new(&[(&plan, 4)], &small(true)).unwrap();

        assert!(!pool.tables()[0].pieces.is_empty());

        check_batched_claims(&plan, &small(true), 0x99_0301);
    }

    #[test]
    fn fixed_block_weights_reproduce_batched_claims() {
        let next_read = [true, false, true, false];
        let fixed = FixedBlocks {
            columns: vec![1, 2],
            clocks: 2,
        };

        let plan = RingSwitchPlan::with_fixed(&[ColumnType::B32; 4], None, 0, 2, &next_read, fixed)
            .unwrap();
        let pool = FoldPool::new(&[(&plan, 4)], &small(false)).unwrap();
        let table = &pool.tables()[0];

        assert_eq!(pool.block_vars(table.fixed.unwrap()), 2);
        assert_eq!(plan.trace_blocks(), 2);

        check_batched_claims(&plan, &small(false), 0x110_0701);
    }

    #[test]
    fn split_pool_units_draw_distinct_weights() {
        let plan = RingSwitchPlan::new(&[ColumnType::B128; 9], None, 1, 2, &[true; 9]).unwrap();
        let pool = FoldPool::new(&[(&plan, 4)], &small(true)).unwrap();
        let table = &pool.tables()[0];

        assert!(!table.pieces.is_empty());

        let mut keys: Vec<(usize, usize, usize)> = table
            .units
            .iter()
            .flatten()
            .map(|p| (p.sigma, pool.block_vars(p.poly), p.block))
            .collect();

        let units = keys.len();

        keys.sort_unstable();
        keys.dedup();

        assert_eq!(keys.len(), units);
    }

    #[test]
    fn unit_weights_match_role_powers() {
        let split = RingSwitchPlan::new(&[ColumnType::B128; 9], None, 1, 2, &[true; 9]).unwrap();
        let blinded = RingSwitchPlan::new(&[ColumnType::B32; 3], None, 1, 2, &[true; 3]).unwrap();

        let hidden = [(&split, 4), (&blinded, 4), (&split, 4)];
        let hidden = FoldPool::new(&hidden, &small(true)).unwrap();

        assert!(hidden.tables().iter().any(|table| !table.pieces.is_empty()));

        let fixed = FixedBlocks {
            columns: vec![1, 2],
            clocks: 2,
        };

        let pinned =
            RingSwitchPlan::with_fixed(&[ColumnType::B32; 4], None, 0, 2, &[true; 4], fixed)
                .unwrap();
        let bare = RingSwitchPlan::new(&[ColumnType::B32; 3], None, 0, 2, &[true; 3]).unwrap();

        let reuse = VirtualExpander::new()
            .pass_through(2, ColumnType::B32)
            .reuse_pass_through(0, 1)
            .build()
            .unwrap();

        let shared = RingSwitchPlan::new(
            &[ColumnType::B32; 2],
            Some(&reuse.expansion_entries()),
            0,
            0,
            &[true; 3],
        )
        .unwrap();

        let open = [(&pinned, 4), (&shared, 3), (&bare, 3), (&pinned, 5)];
        let open = FoldPool::new(&open, &small(false)).unwrap();

        assert!(open.tables().iter().any(|table| table.fixed.is_some()));

        let [Some(first), _, Some(second)] = &open.tables()[1].units[..] else {
            panic!("three units");
        };

        assert_eq!((first.poly, first.block), (second.poly, second.block));
        assert_eq!(second.sigma, first.sigma + 1);

        for pool in [&hidden, &open] {
            let mut next = xorshift(0x5eed_1225);

            let eta = next();
            let rho: Vec<Flat<F>> = (0..pool.rho_vars()).map(|_| next()).collect();

            let one = Flat::from_raw(F::ONE);
            let repeated = |exponent: usize| (0..exponent).fold(one, |acc, _| acc * eta);

            for (t, table) in pool.tables().iter().enumerate() {
                let weights = pool.unit_weights(t, eta, &rho).unwrap();

                assert_eq!(weights.shift, repeated(pool.num_sigma()));
                assert_eq!(weights.units.len(), table.units.len());

                for (placement, &weight) in table.units.iter().zip(&weights.units) {
                    let expected = match placement {
                        Some(p) => {
                            let eq = TensorProduct::new(rho[..pool.block_vars(p.poly)].to_vec());

                            repeated(p.sigma) * eq.evaluate_at_index(p.block)
                        }
                        None => Flat::from_raw(F::ZERO),
                    };

                    assert_eq!(weight, expected);
                }
            }
        }
    }
}
