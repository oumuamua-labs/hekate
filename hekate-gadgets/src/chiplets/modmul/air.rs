// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Range;
use hekate_core::trace::ColumnType;
use hekate_math::{BinaryFieldExtras, Block128, Block256, TowerField};
use hekate_program::circuit::{Col, ColRange};
use hekate_program::constraint::builder::{ConstraintSystem, Expr};

use super::Geometry;
use super::layout::{Cols, Decl, Shift, SingleCols, SystolicCols, Words};
use crate::atoms::exp_form::{ExpBasis, GROUP_BITS};

type F = Block256;

/// Virtual column read on the current row or the next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cell {
    /// Virtual column index.
    pub col: usize,

    /// Whether the read lands on the next row.
    pub next: bool,
}

/// Run of entries in one of the plan's arrays.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    /// Index of the first entry.
    pub start: usize,

    /// Number of entries.
    pub len: usize,
}

impl Span {
    /// Turns the span into its index range.
    pub fn range(self) -> Range<usize> {
        self.start..self.start + self.len
    }
}

/// Cell scaled by its constant inside affine forms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Term {
    /// Cell the term reads.
    pub cell: Cell,

    /// Constant scaling the cell.
    pub coeff: Block128,
}

/// Constant plus sum of terms, linear in the cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Affine {
    /// Constant part.
    pub constant: Block128,

    /// Terms in `Plan::terms`.
    pub terms: Span,
}

/// Second operand of factor `1 + bit · step`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// Constant step, its base plus one.
    Const(Block128),

    /// Cell whose value plus one is the step.
    Cell(Cell),
}

/// Factor `1 + bit · step`, equal to the base when the bit is set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Factor {
    /// Bit cell selecting the base.
    pub bit: Cell,

    /// Step the bit selects.
    pub step: Step,
}

/// Body each root adds to its out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// Empty body, the out alone vanishes.
    Linear,

    /// Product of affine forms and factors.
    Product {
        /// Affine forms in `Plan::affines`.
        affines: Span,

        /// Factors in `Plan::factors`.
        factors: Span,
    },

    /// Affine form `on` where `gate` is set and `off` elsewhere.
    Select {
        /// Bit choosing between the forms.
        gate: Cell,

        /// Affine form taken where the gate is set.
        on: usize,

        /// Affine form taken where the gate is clear.
        off: usize,
    },
}

/// Row whose cells one root assigns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// Root that fills cells of its own row, or none.
    Row,

    /// Root that fills cells of the next row.
    Carry,
}

/// How the trace generator fills one root's out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Assign {
    /// Check on cells already filled.
    None,

    /// One cell, set to the body.
    Cell,

    /// Tower coordinates, set from the body's value.
    Coords,
}

/// Constraint `out + body = 0`, on every row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Root {
    /// Affine form the body must equal.
    pub out: usize,

    /// Body of the root.
    pub form: Form,

    /// Row the root assigns.
    pub phase: Phase,

    /// How the trace fills the out.
    pub assign: Assign,
}

/// Constraint roots of one modmul row, which the AST,
/// the trace generator and the prover kernel all evaluate.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Plan {
    /// Roots in AST order.
    pub roots: Vec<Root>,

    /// Affine forms the roots index.
    pub affines: Vec<Affine>,

    /// Terms the affine forms span.
    pub terms: Vec<Term>,

    /// Factors the products span.
    pub factors: Vec<Factor>,

    /// Width of each carry coordinate, 8, 16 or 32 bits.
    pub coord_bits: usize,
}

impl Plan {
    /// Finds the highest degree among the roots.
    pub fn degree(&self) -> usize {
        self.roots
            .iter()
            .map(|root| self.root_degree(root))
            .max()
            .unwrap_or(0)
    }

    /// Measures the degree of `root`.
    pub fn root_degree(&self, root: &Root) -> usize {
        let body = match root.form {
            Form::Linear => 0,
            Form::Product { affines, factors } => {
                let affines: usize = affines.range().map(|a| self.affine_degree(a)).sum();
                let factors: usize = factors
                    .range()
                    .map(|f| match self.factors[f].step {
                        Step::Const(_) => 1,
                        Step::Cell(_) => 2,
                    })
                    .sum();

                affines + factors
            }
            Form::Select { on, off, .. } => 1 + self.affine_degree(on).max(self.affine_degree(off)),
        };

        body.max(self.affine_degree(root.out))
    }

    fn affine_degree(&self, affine: usize) -> usize {
        usize::from(self.affines[affine].terms.len != 0)
    }
}

pub(super) struct Consts {
    pow2: [Block128; GROUP_BITS],
    npow2: [Block128; GROUP_BITS],
    kappa: Block128,
    g_beta: Block128,
    frob_g_beta: Block128,
    basis: Vec<Block128>,
    frob_basis: Vec<Block128>,
    fixed_steps: Vec<Vec<Block128>>,
}

impl Consts {
    pub(super) fn new(exp: &ExpBasis<Block128>, geometry: &Geometry) -> Self {
        let pow2 = exp.tower_pow2();
        let npow2 = pow2.map(|p| p.invert());

        let beta = geometry.carry_bits - 1;
        let digit = geometry.digit;

        let basis: Vec<Block128> = (0..geometry.coords())
            .map(|i| Block128::from(1u128 << (geometry.coord_bits * i)))
            .collect();

        let frob_basis = basis.iter().map(|b| b.frobenius(digit as u32)).collect();

        let fixed_steps = geometry
            .modulus_limbs
            .iter()
            .map(|&limb| match limb {
                0 => Vec::new(),
                _ => {
                    let inverse = (0..GROUP_BITS)
                        .filter(|&t| (limb >> t) & 1 == 1)
                        .fold(Block128::ONE, |acc, t| acc * npow2[t]);

                    (0..digit)
                        .map(|s| inverse.frobenius(s as u32) + Block128::ONE)
                        .collect()
                }
            })
            .collect();

        Self {
            pow2,
            npow2,
            kappa: pow2[beta + digit] * npow2[beta],
            g_beta: pow2[beta],
            frob_g_beta: pow2[beta + digit],
            basis,
            frob_basis,
            fixed_steps,
        }
    }
}

#[derive(Clone, Debug, Default)]
struct Lin {
    constant: Block128,
    terms: Vec<(Cell, Block128)>,
}

impl Lin {
    fn zero() -> Self {
        Self::default()
    }

    fn constant(constant: Block128) -> Self {
        Self {
            constant,
            terms: Vec::new(),
        }
    }

    fn cell(cell: Cell) -> Self {
        Self {
            constant: Block128::ZERO,
            terms: vec![(cell, Block128::ONE)],
        }
    }

    fn coords(cols: ColRange, coeffs: &[Block128]) -> Self {
        Self {
            constant: Block128::ZERO,
            terms: cols.iter().map(here).zip(coeffs.iter().copied()).collect(),
        }
    }

    fn plus(mut self, other: &Lin) -> Self {
        self.constant += other.constant;
        self.terms.extend_from_slice(&other.terms);

        self
    }

    fn scaled(mut self, by: Block128) -> Self {
        self.constant *= by;

        for (_, coeff) in self.terms.iter_mut() {
            *coeff *= by;
        }

        self
    }

    fn degree(&self) -> usize {
        usize::from(!self.terms.is_empty())
    }
}

enum Item {
    Lin(Lin),
    Factor(Factor),
}

impl Item {
    fn degree(&self) -> usize {
        match self {
            Item::Lin(lin) => lin.degree(),
            Item::Factor(Factor {
                step: Step::Const(_),
                ..
            }) => 1,
            Item::Factor(Factor {
                step: Step::Cell(_),
                ..
            }) => 2,
        }
    }
}

enum Out {
    Coords(ColRange),
    Check(Lin),
}

struct Builder<'b, 'd, 'c> {
    decl: &'b mut Decl<'c>,
    geometry: &'d Geometry,
    consts: &'d Consts,
    plan: Plan,
}

impl Builder<'_, '_, '_> {
    fn fresh(&mut self) -> Cell {
        here(self.decl.cells(1, ColumnType::B128).at(0))
    }

    fn frobenius_chain(
        &mut self,
        bits: impl Iterator<Item = Cell>,
        bases: &[Block128],
    ) -> Vec<Cell> {
        let items = bits
            .zip(bases)
            .map(|(bit, &base)| {
                Item::Factor(Factor {
                    bit,
                    step: Step::Const(base + Block128::ONE),
                })
            })
            .collect();

        let mut chain = Vec::with_capacity(self.geometry.digit);
        let mut prev = self.chain_cell(Vec::new(), items);

        chain.push(prev);

        for _ in 1..self.geometry.digit {
            let cell = self.fresh();

            self.product(
                &Lin::cell(cell),
                &[Lin::cell(prev), Lin::cell(prev)],
                &[],
                Phase::Row,
                Assign::Cell,
            );

            chain.push(cell);

            prev = cell;
        }

        chain
    }

    fn carry(&mut self, words: &Words, offset: usize) -> ColRange {
        let coords = self
            .decl
            .cells(self.geometry.coords(), self.geometry.coord_type());

        let items = (0..self.geometry.carry_bits)
            .map(|t| {
                Item::Factor(Factor {
                    bit: here(words.bit(offset + t)),
                    step: Step::Const(self.consts.pow2[t] + Block128::ONE),
                })
            })
            .collect();

        self.chain(Vec::new(), items, Out::Coords(coords));

        coords
    }

    fn gamma(&self, coords: Option<ColRange>) -> Lin {
        match coords {
            Some(cols) => Lin::coords(cols, &self.consts.basis),
            None => Lin::constant(self.consts.g_beta),
        }
    }

    fn frob_gamma(&self, coords: Option<ColRange>) -> Lin {
        match coords {
            Some(cols) => Lin::coords(cols, &self.consts.frob_basis),
            None => Lin::constant(self.consts.frob_g_beta),
        }
    }

    fn spare(&mut self, words: &Words, used: usize) {
        for word in used / 32..words.count {
            let first = match word == used / 32 {
                true => used % 32,
                false => 0,
            };

            let terms = (first..32)
                .map(|t| (here(words.bit(32 * word + t)), Block128::from(1u128 << t)))
                .collect();

            let pin = Lin {
                constant: Block128::ZERO,
                terms,
            };

            let out = self.push_affine(&pin);

            self.plan.roots.push(Root {
                out,
                form: Form::Linear,
                phase: Phase::Row,
                assign: Assign::None,
            });
        }
    }

    fn pin(&mut self, gate: &Lin, words: impl IntoIterator<Item = Lin>) {
        let mut words = words.into_iter().peekable();

        // A word lies in GF(2^32), and the tower elements at bits 0, 32, 64 and 96 are a basis
        // of GF(2^128) over it: four words share one constraint and vanish only together.
        while words.peek().is_some() {
            let packed = words
                .by_ref()
                .take(4)
                .enumerate()
                .fold(Lin::zero(), |acc, (i, word)| {
                    acc.plus(&word.scaled(Block128::from(1u128 << (32 * i))))
                });

            self.product(
                &Lin::zero(),
                &[gate.clone(), packed],
                &[],
                Phase::Row,
                Assign::None,
            );
        }
    }

    fn chain_cell(&mut self, head: Vec<Lin>, items: Vec<Item>) -> Cell {
        let (lins, factors) = self.fold(head, items);
        let cell = self.fresh();

        self.product(&Lin::cell(cell), &lins, &factors, Phase::Row, Assign::Cell);

        cell
    }

    fn chain(&mut self, head: Vec<Lin>, items: Vec<Item>, out: Out) {
        let (lins, factors) = self.fold(head, items);
        match out {
            Out::Coords(cols) => {
                let coords = Lin::coords(cols, &self.consts.basis);
                self.product(&coords, &lins, &factors, Phase::Row, Assign::Coords);
            }
            Out::Check(lin) => self.product(&lin, &lins, &factors, Phase::Row, Assign::None),
        }
    }

    fn fold(&mut self, head: Vec<Lin>, items: Vec<Item>) -> (Vec<Lin>, Vec<Factor>) {
        let budget = self.geometry.degree;

        let mut lins = head;
        let mut factors = Vec::new();
        let mut used: usize = lins.iter().map(Lin::degree).sum();

        for item in items {
            let degree = item.degree();

            if used + degree > budget {
                let cell = self.fresh();

                self.product(&Lin::cell(cell), &lins, &factors, Phase::Row, Assign::Cell);

                lins = vec![Lin::cell(cell)];
                used = 1;

                factors.clear();
            }

            match item {
                Item::Lin(lin) => lins.push(lin),
                Item::Factor(factor) => factors.push(factor),
            }

            used += degree;
        }

        (lins, factors)
    }

    fn product(
        &mut self,
        out: &Lin,
        lins: &[Lin],
        factors: &[Factor],
        phase: Phase,
        assign: Assign,
    ) {
        let out = self.push_affine(out);
        let start = self.plan.affines.len();

        for lin in lins {
            self.push_affine(lin);
        }

        let factor_start = self.plan.factors.len();

        self.plan.factors.extend_from_slice(factors);
        self.plan.roots.push(Root {
            out,
            form: Form::Product {
                affines: Span {
                    start,
                    len: lins.len(),
                },
                factors: Span {
                    start: factor_start,
                    len: factors.len(),
                },
            },
            phase,
            assign,
        });
    }

    fn select(&mut self, out: Cell, gate: Cell, on: &Lin, off: &Lin, assign: Assign) {
        let out = self.push_affine(&Lin::cell(out));
        let on = self.push_affine(on);
        let off = self.push_affine(off);

        self.plan.roots.push(Root {
            out,
            form: Form::Select { gate, on, off },
            phase: Phase::Carry,
            assign,
        });
    }

    fn push_affine(&mut self, lin: &Lin) -> usize {
        let start = self.plan.terms.len();

        self.plan
            .terms
            .extend(lin.terms.iter().map(|&(cell, coeff)| Term { cell, coeff }));

        self.plan.affines.push(Affine {
            constant: lin.constant,
            terms: Span {
                start,
                len: lin.terms.len(),
            },
        });

        self.plan.affines.len() - 1
    }
}

struct Emitter<'a, 'p> {
    cs: &'a ConstraintSystem<F>,
    plan: &'p Plan,
    one: Expr<'a, F>,
    steps: BTreeMap<(usize, bool), Expr<'a, F>>,
}

impl<'a> Emitter<'a, '_> {
    fn cell(&self, cell: Cell) -> Expr<'a, F> {
        match cell.next {
            true => self.cs.next(cell.col),
            false => self.cs.col(cell.col),
        }
    }

    fn affine(&self, index: usize) -> Expr<'a, F> {
        let affine = self.plan.affines[index];

        let mut parts: Vec<Expr<'a, F>> = self.plan.terms[affine.terms.range()]
            .iter()
            .map(|term| match term.coeff == Block128::ONE {
                true => self.cell(term.cell),
                false => self.cs.scale(F::from(term.coeff), self.cell(term.cell)),
            })
            .collect();

        if affine.constant != Block128::ZERO || parts.is_empty() {
            parts.push(self.cs.constant(F::from(affine.constant)));
        }

        match parts.len() {
            1 => parts[0],
            _ => self.cs.sum(&parts),
        }
    }

    fn product(&mut self, affines: Span, factors: Span) -> Expr<'a, F> {
        let mut acc: Option<Expr<'a, F>> = None;

        for a in affines.range() {
            let term = self.affine(a);
            acc = Some(acc.map_or(term, |acc| acc * term));
        }

        for f in factors.range() {
            let factor = self.plan.factors[f];

            let step = match factor.step {
                Step::Const(step) => self.cs.constant(F::from(step)),
                Step::Cell(cell) => match self.steps.get(&(cell.col, cell.next)) {
                    Some(&step) => step,
                    None => {
                        let step = self.cell(cell) + self.one;

                        self.steps.insert((cell.col, cell.next), step);

                        step
                    }
                },
            };

            let term = self.one + self.cell(factor.bit) * step;

            acc = Some(acc.map_or(term, |acc| acc * term));
        }

        acc.unwrap_or(self.one)
    }
}

pub(super) fn plan(decl: &mut Decl<'_>, geometry: &Geometry, cols: &Cols, consts: &Consts) -> Plan {
    let mut builder = Builder {
        decl,
        geometry,
        consts,
        plan: Plan {
            coord_bits: geometry.coord_bits,
            ..Plan::default()
        },
    };

    match cols {
        Cols::Single(c) => single(&mut builder, c),
        Cols::Systolic(c) => systolic(&mut builder, c),
    }

    builder.plan
}

pub(super) fn emit(cs: &ConstraintSystem<F>, plan: &Plan) {
    let mut emitter = Emitter {
        cs,
        plan,
        one: cs.one(),
        steps: BTreeMap::new(),
    };

    for root in &plan.roots {
        let out = emitter.affine(root.out);
        let expr = match root.form {
            Form::Linear => out,
            Form::Product { affines, factors } => out + emitter.product(affines, factors),
            Form::Select { gate, on, off } => {
                let on = emitter.affine(on);
                let off = emitter.affine(off);

                out + emitter.cell(gate) * (on + off) + off
            }
        };

        cs.constrain(expr);
    }
}

fn single(b: &mut Builder<'_, '_, '_>, c: &SingleCols) {
    let g = b.geometry;
    let k = b.consts;

    let frob: Vec<Vec<Cell>> = (0..g.limbs)
        .map(|i| {
            let bits = (0..g.limb_bits(i)).map(|t| here(c.x.bit(g.limb * i + t)));
            b.frobenius_chain(bits, &k.pow2)
        })
        .collect();

    let gammas: Vec<Option<ColRange>> = (0..=g.columns)
        .map(|col| match col {
            0 => None,
            col if col == g.columns => None,
            col => Some(b.carry(&c.carry, (col - 1) * g.carry_bits)),
        })
        .collect();

    for col in 0..g.columns {
        let mut items = Vec::new();
        for (i, limb) in frob.iter().enumerate() {
            let Some(j) = col.checked_sub(g.limb_digits * i) else {
                break;
            };

            if j < g.y_digits {
                items.extend((0..g.y_digit_bits(j)).map(|s| {
                    Item::Factor(Factor {
                        bit: here(c.y.bit(g.digit * j + s)),
                        step: Step::Cell(limb[s]),
                    })
                }));
            }
        }

        if let Some(reduction) = &c.reduction {
            for (i, steps) in k.fixed_steps.iter().enumerate() {
                let Some(j) = col.checked_sub(g.limb_digits * i) else {
                    break;
                };

                if j < g.q_digits && !steps.is_empty() {
                    items.extend((0..g.q_digit_bits(j)).map(|s| {
                        Item::Factor(Factor {
                            bit: here(reduction.q.bit(g.digit * j + s)),
                            step: Step::Const(steps[s]),
                        })
                    }));
                }
            }
        }

        if col < g.r_digits {
            items.extend((0..g.r_digit_bits(col)).map(|s| {
                Item::Factor(Factor {
                    bit: here(c.r.bit(g.digit * col + s)),
                    step: Step::Const(k.npow2[s] + Block128::ONE),
                })
            }));
        }

        let head = vec![b.gamma(gammas[col]).scaled(k.kappa)];
        let out = b.frob_gamma(gammas[col + 1]);

        b.chain(head, items, Out::Check(out));
    }

    match &c.reduction {
        Some(reduction) => {
            bound(b, &c.r, &reduction.borrow);

            b.spare(&reduction.q, g.q_bits);
            b.spare(&c.carry, (g.columns - 1) * g.carry_bits);
            b.spare(&reduction.borrow, g.width() - 1);
        }
        None => b.spare(&c.carry, (g.columns - 1) * g.carry_bits),
    }

    let idle = Lin::constant(Block128::ONE).plus(&Lin::cell(here(c.emit.col)));
    let words = c.x.whole.iter().chain(c.y.whole.iter());

    b.pin(&idle, words.map(|col| Lin::cell(here(col))));
}

fn systolic(b: &mut Builder<'_, '_, '_>, c: &SystolicCols) {
    let g = b.geometry;
    let k = b.consts;

    let m = g.limb_digits;
    let carried = g.slots - m;

    let u_in = b.decl.cells(carried, ColumnType::B128);
    let t_in = b.decl.cells(carried, ColumnType::B128);
    let own_in = here(b.decl.cells(1, ColumnType::B128).at(0));
    let tail_in = here(b.decl.cells(1, ColumnType::B128).at(0));

    let f = b.frobenius_chain((0..g.limb).map(|t| here(c.x.bit(t))), &k.pow2);
    let h = b.frobenius_chain((0..g.limb).map(|t| here(c.m.bit(t))), &k.npow2);

    let own: Vec<ColRange> = (0..m)
        .map(|u| b.carry(&c.carry, u * g.carry_bits))
        .collect();

    let tail: Vec<ColRange> = (0..m)
        .map(|p| b.carry(&c.carry, (m + p) * g.carry_bits))
        .collect();

    let mut u_out: Vec<Option<Cell>> = vec![None; g.slots];
    for j in 0..g.slots {
        let head = match j < carried {
            true => vec![Lin::cell(here(u_in.at(j)))],
            false => Vec::new(),
        };

        let mut items = Vec::new();

        if j < g.y_digits {
            items.extend((0..g.y_digit_bits(j)).map(|s| {
                Item::Factor(Factor {
                    bit: here(c.y.bit(g.digit * j + s)),
                    step: Step::Cell(f[s]),
                })
            }));
        }

        if j < g.q_digits {
            items.extend((0..g.q_digit_bits(j)).map(|s| {
                Item::Factor(Factor {
                    bit: here(c.q.bit(g.digit * j + s)),
                    step: Step::Cell(h[s]),
                })
            }));
        }

        match j < m {
            true => {
                let gamma = match j {
                    0 => Lin::cell(own_in),
                    _ => Lin::coords(own[j - 1], &k.basis),
                };

                items.push(Item::Lin(gamma.scaled(k.kappa)));
                items.extend((0..g.digit).map(|s| {
                    Item::Factor(Factor {
                        bit: here(c.r.bit(g.digit * j + s)),
                        step: Step::Const(k.npow2[s] + Block128::ONE),
                    })
                }));

                b.chain(head, items, Out::Check(Lin::coords(own[j], &k.frob_basis)));
            }
            false => u_out[j] = Some(b.chain_cell(head, items)),
        }
    }

    for p in 0..m {
        let gamma = match p {
            0 => Lin::cell(tail_in),
            _ => Lin::coords(tail[p - 1], &k.basis),
        };

        let head = vec![Lin::cell(here(t_in.at(p))), gamma.scaled(k.kappa)];

        b.chain(
            head,
            Vec::new(),
            Out::Check(Lin::coords(tail[p], &k.frob_basis)),
        );
    }

    for t in 0..g.limb {
        let carry_in = match t {
            0 => Lin::cell(here(c.b_in.col)),
            _ => Lin::cell(here(c.borrow.bit(t - 1))),
        };

        let minuend = Lin::constant(Block128::ONE)
            .plus(&Lin::cell(here(c.r.bit(t))))
            .plus(&carry_in);

        let subtrahend = Lin::cell(here(c.m.bit(t))).plus(&carry_in);
        let out = Lin::cell(here(c.borrow.bit(t))).plus(&carry_in);

        b.product(&out, &[minuend, subtrahend], &[], Phase::Row, Assign::None);
    }

    let last = Lin::cell(here(c.last.col));
    let top_borrow = Lin::cell(here(c.borrow.bit(g.limb - 1)));

    b.product(
        &Lin::zero(),
        &[last.clone(), Lin::constant(Block128::ONE).plus(&top_borrow)],
        &[],
        Phase::Row,
        Assign::None,
    );

    b.product(
        &Lin::zero(),
        &[
            last.clone(),
            Lin::coords(tail[m - 1], &k.basis).plus(&Lin::constant(k.g_beta)),
        ],
        &[],
        Phase::Row,
        Assign::None,
    );

    let hold = Lin::constant(Block128::ONE).plus(&last);

    for words in [&c.y, &c.q] {
        for col in words.whole.iter() {
            let moved = Lin::cell(next(col)).plus(&Lin::cell(here(col)));

            b.product(
                &Lin::zero(),
                &[hold.clone(), moved],
                &[],
                Phase::Row,
                Assign::None,
            );
        }
    }

    for shift in [&c.x, &c.r, &c.m] {
        shifted(b, shift, g.limb_words, &hold);
    }

    b.spare(&c.q, g.q_bits);
    b.spare(&c.carry, 2 * m * g.carry_bits);

    let idle = Lin::cell(here(c.idle.col));
    let modulus = c.m.words().enumerate().map(|(i, col)| match i {
        0 => Lin::cell(here(col)).plus(&Lin::constant(Block128::ONE)),
        _ => Lin::cell(here(col)),
    });

    let zeros =
        c.x.words()
            .chain(c.y.whole.iter())
            .chain(c.r.words())
            .chain(c.q.whole.iter());

    b.pin(&idle, modulus.chain(zeros.map(|col| Lin::cell(here(col)))));

    let gate = here(c.last.col);
    let one = Lin::constant(Block128::ONE);

    for j in 0..carried {
        let produced = u_out[j + m].map_or_else(Lin::zero, Lin::cell);

        b.select(next(u_in.at(j)), gate, &one, &produced, Assign::Cell);
    }

    for p in 0..carried {
        let produced = u_out[p + m].map_or_else(Lin::zero, Lin::cell);

        let held = match p + m < carried {
            true => Lin::cell(here(t_in.at(p + m))),
            false => one.clone(),
        };

        b.select(next(t_in.at(p)), gate, &produced, &held, Assign::Cell);
    }

    let own_out = Lin::coords(own[m - 1], &k.basis);
    let tail_out = Lin::coords(tail[m - 1], &k.basis);

    b.select(
        next_cell(own_in),
        gate,
        &Lin::constant(k.g_beta),
        &own_out,
        Assign::Cell,
    );

    b.select(next_cell(tail_in), gate, &own_out, &tail_out, Assign::Cell);
    b.select(
        next(c.b_in.col),
        gate,
        &Lin::zero(),
        &top_borrow,
        Assign::None,
    );
}

fn shifted(b: &mut Builder<'_, '_, '_>, shift: &Shift, stride: usize, hold: &Lin) {
    let words: Vec<Col> = shift.words().collect();
    for (j, &col) in words.iter().enumerate() {
        let source = words
            .get(j + stride)
            .map_or_else(Lin::zero, |&src| Lin::cell(here(src)));
        let moved = Lin::cell(next(col)).plus(&source);

        b.product(
            &Lin::zero(),
            &[hold.clone(), moved],
            &[],
            Phase::Row,
            Assign::None,
        );
    }
}

fn bound(b: &mut Builder<'_, '_, '_>, r: &Words, borrow: &Words) {
    let g = b.geometry;
    let width = g.width();

    for t in 0..width {
        let a = (g.r_max[t / 32] >> (t % 32)) & 1;

        let carry_in = match t {
            0 => Lin::zero(),
            _ => Lin::cell(here(borrow.bit(t - 1))),
        };

        let carry_out = match t + 1 < width {
            true => Lin::cell(here(borrow.bit(t))),
            false => Lin::zero(),
        };

        let minuend = Lin::constant(Block128::from(u128::from(a ^ 1))).plus(&carry_in);
        let subtrahend = Lin::cell(here(r.bit(t))).plus(&carry_in);

        b.product(
            &carry_out.plus(&carry_in),
            &[minuend, subtrahend],
            &[],
            Phase::Row,
            Assign::None,
        );
    }
}

fn here(col: Col) -> Cell {
    Cell {
        col: col.index(),
        next: false,
    }
}

fn next(col: Col) -> Cell {
    Cell {
        col: col.index(),
        next: true,
    }
}

fn next_cell(cell: Cell) -> Cell {
    Cell {
        col: cell.col,
        next: true,
    }
}
