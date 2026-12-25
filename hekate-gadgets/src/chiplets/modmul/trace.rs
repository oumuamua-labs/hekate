// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use alloc::vec;
use alloc::vec::Vec;
use core::mem;
use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder};
use hekate_math::{Bit, Block8, Block16, Block32, Block128, Flat, HardwareField, TowerField};
use hekate_program::circuit::Col;
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use super::air::{Assign, Cell, Form, Phase, Plan, Root, Step};
use super::layout::{Cols, Flag, Layout, Plain, Run, Shift, SingleCols, SystolicCols, Words};
use super::{Geometry, ModmulCall, ModmulChiplet, Shape, bigint, invalid};

struct RowCtx<'r, 't, 'e, 'p, C> {
    tb: &'t mut TraceBuilder,
    eval: &'e mut Evaluator<'p>,
    g: &'r Geometry,
    c: &'r C,
    carry: &'r mut Vec<u32>,
    calls: usize,
    num_rows: usize,
}

impl RowCtx<'_, '_, '_, '_, SingleCols> {
    fn row(&mut self, row: usize, witness: &Witness) -> errors::Result<()> {
        let g = self.g;
        let c = self.c;

        pack(
            witness.carries[1..g.columns].iter().copied(),
            g.carry_bits,
            self.carry,
        );

        let tb = &mut *self.tb;
        let eval = &mut *self.eval;

        eval.words(tb, row, &c.x, &witness.x)?;
        eval.words(tb, row, &c.y, &witness.y)?;
        eval.words(tb, row, &c.r, &witness.r)?;
        eval.words(tb, row, &c.carry, self.carry)?;

        if let Some(reduction) = &c.reduction {
            eval.words(tb, row, &reduction.q, &witness.q)?;
            eval.words(tb, row, &reduction.borrow, &witness.borrows)?;
        }

        eval.flag(tb, row, &c.emit, u8::from(row < self.calls))?;
        eval.run(Phase::Row);

        eval.store(tb, row)
    }
}

impl RowCtx<'_, '_, '_, '_, SystolicCols> {
    fn row(&mut self, row: usize, current: &Witness, previous: &Witness) -> errors::Result<()> {
        let g = self.g;
        let c = self.c;

        let per_call = g.rows_per_call;
        let rho = row % per_call;
        let m = g.limb_digits;
        let lw = g.limb_words;
        let beta = 1u128 << (g.carry_bits - 1);

        let own = (1..=m).map(|u| current.carries[m * rho + u]);
        let tail = (1..=m).map(|p| {
            previous
                .carries
                .get(m * per_call + m * rho + p)
                .copied()
                .unwrap_or(beta)
        });

        pack(own.chain(tail), g.carry_bits, self.carry);

        let b_in = match rho {
            0 => 0,
            _ => bit_at(&current.borrows, g.limb * rho - 1),
        };

        let last = rho + 1 == per_call || row + 1 == self.num_rows;
        let emit = rho == 0 && row / per_call < self.calls;
        let idle = rho == 0 && row / per_call >= self.calls;

        let tb = &mut *self.tb;
        let eval = &mut *self.eval;

        eval.words(tb, row, &c.y, &current.y)?;
        eval.words(tb, row, &c.q, &current.q)?;
        eval.shift(tb, row, &c.x, &current.x[lw * rho..])?;
        eval.shift(tb, row, &c.r, &current.r[lw * rho..])?;
        eval.shift(tb, row, &c.m, &current.m[lw * rho..])?;
        eval.words(tb, row, &c.carry, self.carry)?;
        eval.words(tb, row, &c.borrow, &current.borrows[lw * rho..])?;
        eval.flag(tb, row, &c.b_in, b_in)?;
        eval.flag(tb, row, &c.last, u8::from(last))?;
        eval.flag(tb, row, &c.emit, u8::from(emit))?;
        eval.flag(tb, row, &c.idle, u8::from(idle))?;
        eval.run(Phase::Row);
        eval.store(tb, row)?;
        eval.run(Phase::Carry);
        eval.advance();

        Ok(())
    }
}

struct Evaluator<'p> {
    plan: &'p Plan,
    runs: &'p [Run],
    one: Flat<Block128>,
    coeffs: Vec<Flat<Block128>>,
    constants: Vec<Flat<Block128>>,
    steps: Vec<Flat<Block128>>,
    cur: Vec<Flat<Block128>>,
    next: Vec<Flat<Block128>>,
    coords: Vec<u32>,
}

impl<'p> Evaluator<'p> {
    fn new(plan: &'p Plan, layout: &'p Layout) -> Self {
        let zero = Block128::ZERO.to_hardware();

        Self {
            plan,
            runs: &layout.runs,
            one: Block128::ONE.to_hardware(),
            coeffs: plan.terms.iter().map(|t| t.coeff.to_hardware()).collect(),
            constants: plan
                .affines
                .iter()
                .map(|a| a.constant.to_hardware())
                .collect(),
            steps: plan
                .factors
                .iter()
                .map(|f| match f.step {
                    Step::Const(step) => step.to_hardware(),
                    Step::Cell(_) => zero,
                })
                .collect(),
            cur: vec![zero; layout.num_virtual],
            next: vec![zero; layout.num_virtual],
            coords: vec![0; layout.num_virtual],
        }
    }

    fn bit(&self, bit: u32) -> Flat<Block128> {
        let mask = 0u128.wrapping_sub(u128::from(bit & 1));

        Flat::from_raw(Block128::from(self.one.into_raw().0 & mask))
    }

    fn value(&self, cell: Cell) -> Flat<Block128> {
        match cell.next {
            true => self.next[cell.col],
            false => self.cur[cell.col],
        }
    }

    fn affine(&self, index: usize) -> Flat<Block128> {
        let affine = self.plan.affines[index];

        affine.terms.range().fold(self.constants[index], |acc, t| {
            acc + self.value(self.plan.terms[t].cell) * self.coeffs[t]
        })
    }

    fn body(&self, root: &Root) -> Flat<Block128> {
        match root.form {
            Form::Linear => Block128::ZERO.to_hardware(),
            Form::Product { affines, factors } => {
                let mut acc = affines
                    .range()
                    .fold(self.one, |acc, a| acc * self.affine(a));

                for f in factors.range() {
                    let factor = self.plan.factors[f];

                    let step = match factor.step {
                        Step::Const(_) => self.steps[f],
                        Step::Cell(cell) => self.value(cell) + self.one,
                    };

                    acc *= self.one + self.value(factor.bit) * step;
                }

                acc
            }
            Form::Select { gate, on, off } => {
                let off = self.affine(off);

                self.value(gate) * (self.affine(on) + off) + off
            }
        }
    }

    fn run(&mut self, phase: Phase) {
        let plan = self.plan;
        for root in plan.roots.iter().filter(|root| root.phase == phase) {
            let out = plan.affines[root.out];
            match root.assign {
                Assign::None => {}
                Assign::Cell => {
                    let value = self.body(root);
                    let cell = plan.terms[out.terms.start].cell;

                    match cell.next {
                        true => self.next[cell.col] = value,
                        false => self.cur[cell.col] = value,
                    }
                }
                Assign::Coords => {
                    let tower = self.body(root).to_tower().0;
                    let bits = plan.coord_bits;
                    let mask = (1u128 << bits) - 1;

                    for (i, t) in out.terms.range().enumerate() {
                        let col = plan.terms[t].cell.col;
                        let coord = (tower >> (bits * i)) & mask;

                        self.coords[col] = coord as u32;
                        self.cur[col] = Block128::from(coord).to_hardware();
                    }
                }
            }
        }
    }

    fn prime(&mut self, gate: Col) {
        let zero = Block128::ZERO.to_hardware();

        self.cur.fill(zero);
        self.cur[gate.index()] = self.one;

        self.run(Phase::Carry);
        self.advance();
    }

    fn advance(&mut self) {
        mem::swap(&mut self.cur, &mut self.next);
    }

    fn words(
        &mut self,
        tb: &mut TraceBuilder,
        row: usize,
        words: &Words,
        values: &[u32],
    ) -> errors::Result<()> {
        for i in 0..words.count {
            let value = values.get(i).copied().unwrap_or(0);
            let start = words.bits.bits(i).start();

            tb.set_b32(words.phys + i, row, Block32::from(value))?;

            for k in 0..32 {
                self.cur[start + k] = self.bit(value >> k);
            }
        }

        Ok(())
    }

    fn plain(
        tb: &mut TraceBuilder,
        row: usize,
        plain: &Plain,
        values: &[u32],
    ) -> errors::Result<()> {
        for i in 0..plain.whole.len() {
            let value = values.get(i).copied().unwrap_or(0);
            tb.set_b32(plain.phys + i, row, Block32::from(value))?;
        }

        Ok(())
    }

    fn shift(
        &mut self,
        tb: &mut TraceBuilder,
        row: usize,
        shift: &Shift,
        values: &[u32],
    ) -> errors::Result<()> {
        self.words(tb, row, &shift.head, values)?;

        let rest = values.get(shift.head.count..).unwrap_or(&[]);

        Self::plain(tb, row, &shift.tail, rest)
    }

    fn flag(
        &mut self,
        tb: &mut TraceBuilder,
        row: usize,
        flag: &Flag,
        value: u8,
    ) -> errors::Result<()> {
        tb.set_bit(flag.phys, row, Bit::new(value))?;

        self.cur[flag.col.index()] = self.bit(u32::from(value));

        Ok(())
    }

    fn store(&self, tb: &mut TraceBuilder, row: usize) -> errors::Result<()> {
        for run in self.runs {
            let cells = run.virt..run.virt + run.count;
            let phys = run.phys..run.phys + run.count;

            match run.ty {
                ColumnType::B128 => {
                    for (virt, col) in cells.zip(phys) {
                        tb.set_b128_flat(col, row, self.cur[virt])?;
                    }
                }
                ColumnType::B8 => {
                    for (virt, col) in cells.zip(phys) {
                        tb.set_b8(col, row, Block8::from(self.coords[virt] as u8))?;
                    }
                }
                ColumnType::B16 => {
                    for (virt, col) in cells.zip(phys) {
                        tb.set_b16(col, row, Block16::from(self.coords[virt] as u16))?;
                    }
                }
                ColumnType::B32 => {
                    for (virt, col) in cells.zip(phys) {
                        tb.set_b32(col, row, Block32::from(self.coords[virt]))?;
                    }
                }
                _ => return Err(invalid("a plan cell has no field of its own")),
            }
        }

        Ok(())
    }
}

impl Drop for Evaluator<'_> {
    fn drop(&mut self) {
        self.cur.zeroize();
        self.next.zeroize();
        self.coords.zeroize();
    }
}

#[derive(Zeroize, ZeroizeOnDrop)]
struct Witness {
    x: Vec<u32>,
    y: Vec<u32>,
    q: Vec<u32>,
    r: Vec<u32>,
    m: Vec<u32>,
    carries: Vec<u128>,
    borrows: Vec<u32>,
}

impl Witness {
    fn new(g: &Geometry) -> Self {
        let span = g.limbs * g.limb_words;

        Self {
            x: vec![0; span],
            y: vec![0; g.words],
            q: vec![0; g.q_words],
            r: vec![0; span.max(g.r_words)],
            m: vec![0; span],
            carries: vec![0; g.columns + 1],
            borrows: vec![0; span],
        }
    }

    fn load(&mut self, g: &Geometry, call: Option<&ModmulCall>) -> errors::Result<()> {
        self.fill(g, call);

        match self.carry(g) {
            true => Ok(()),
            false => Err(invalid("the witness breaks the column identity")),
        }
    }

    fn fill(&mut self, g: &Geometry, call: Option<&ModmulCall>) {
        let words = g.words;

        self.x.fill(0);
        self.r.fill(0);
        self.m.fill(0);

        match call {
            Some(call) => {
                self.x[..words].copy_from_slice(call.x());
                self.y.copy_from_slice(call.y());
                self.q.copy_from_slice(&call.q);
                self.r[..g.r_words].copy_from_slice(call.result());
                self.m[..call.modulus().len()].copy_from_slice(call.modulus());
            }
            None => {
                self.y.fill(0);
                self.q.fill(0);

                match (g.reduces, g.modulus.is_empty()) {
                    (false, _) => {}
                    (true, true) => self.m[0] = 1,
                    (true, false) => self.m[..words].copy_from_slice(&g.modulus),
                }
            }
        }

        self.borrows.fill(0);

        match g.shape {
            Shape::Single => {
                bigint::borrows(&g.r_max, &self.r[..words], &mut self.borrows[..words]);
            }
            Shape::Systolic => bigint::borrows(&self.r, &self.m, &mut self.borrows),
        }
    }

    fn carry(&mut self, g: &Geometry) -> bool {
        let beta = 1i128 << (g.carry_bits - 1);
        let digit_mask = (1i128 << g.digit) - 1;

        let mut carry = 0i128;
        let mut residue = 0i128;
        let mut range = 0u128;

        self.carries[0] = beta as u128;

        for k in 0..g.columns {
            let mut a = 0u128;
            let mut b = 0u128;

            for i in 0..g.limbs {
                let Some(j) = k.checked_sub(g.limb_digits * i) else {
                    break;
                };

                if j < g.y_digits {
                    a += bigint::bits(&self.x, g.limb * i, g.limb)
                        * bigint::bits(&self.y, g.digit * j, g.digit);
                }

                if j < g.q_digits {
                    b += bigint::bits(&self.m, g.limb * i, g.limb)
                        * bigint::bits(&self.q, g.digit * j, g.digit);
                }
            }

            let r = match k < g.r_digits {
                true => bigint::bits(&self.r, g.digit * k, g.digit),
                false => 0,
            };

            let value = a as i128 - b as i128 - r as i128 + carry;

            residue |= value & digit_mask;
            carry = value >> g.digit;

            let biased = (carry + beta) as u128;

            range |= biased >> g.carry_bits;
            self.carries[k + 1] = biased;
        }

        residue == 0 && carry == 0 && range == 0
    }
}

pub(super) fn generate(
    chiplet: &ModmulChiplet,
    calls: &[ModmulCall],
) -> errors::Result<ColumnTrace> {
    if calls.len() != chiplet.calls {
        return Err(invalid("the trace takes the calls the table was built for"));
    }

    if calls.iter().any(|call| call.params != chiplet.params) {
        return Err(invalid("a call belongs to another table"));
    }

    let num_vars = chiplet.num_rows.trailing_zeros() as usize;

    let mut tb = TraceBuilder::new_secret(&chiplet.layout.physical, num_vars)?;
    let mut eval = Evaluator::new(&chiplet.plan, &chiplet.layout);

    match &chiplet.layout.cols {
        Cols::Single(c) => single(&mut tb, &mut eval, chiplet, c, calls)?,
        Cols::Systolic(c) => systolic(&mut tb, &mut eval, chiplet, c, calls)?,
    }

    Ok(tb.build())
}

fn single(
    tb: &mut TraceBuilder,
    eval: &mut Evaluator<'_>,
    chiplet: &ModmulChiplet,
    c: &SingleCols,
    calls: &[ModmulCall],
) -> errors::Result<()> {
    let g = &chiplet.geometry;

    let mut witness = Witness::new(g);
    let mut carry = Zeroizing::new(vec![0u32; c.carry.count]);
    let mut rows = RowCtx {
        tb,
        eval,
        g,
        c,
        carry: &mut carry,
        calls: calls.len(),
        num_rows: chiplet.num_rows,
    };

    for row in 0..chiplet.num_rows {
        witness.load(g, calls.get(row))?;
        rows.row(row, &witness)?;
    }

    Ok(())
}

fn systolic(
    tb: &mut TraceBuilder,
    eval: &mut Evaluator<'_>,
    chiplet: &ModmulChiplet,
    c: &SystolicCols,
    calls: &[ModmulCall],
) -> errors::Result<()> {
    let g = &chiplet.geometry;
    let per_call = g.rows_per_call;
    let num_rows = chiplet.num_rows;

    let last_call = match num_rows % per_call {
        0 => num_rows / per_call - 1,
        _ => num_rows / per_call,
    };

    let mut current = Witness::new(g);
    let mut previous = Witness::new(g);
    let mut carry = Zeroizing::new(vec![0u32; c.carry.count]);

    eval.prime(c.last.col);
    current.load(g, calls.get(last_call))?;

    let mut rows = RowCtx {
        tb,
        eval,
        g,
        c,
        carry: &mut carry,
        calls: calls.len(),
        num_rows,
    };

    for row in last_call * per_call..num_rows {
        rows.row(row, &current, &previous)?;
    }

    for row in 0..num_rows {
        if row % per_call == 0 {
            mem::swap(&mut previous, &mut current);
            current.load(g, calls.get(row / per_call))?;
        }

        rows.row(row, &current, &previous)?;
    }

    Ok(())
}

fn pack(values: impl Iterator<Item = u128>, width: usize, out: &mut [u32]) {
    out.fill(0);

    for (n, value) in values.enumerate() {
        for t in 0..width {
            let pos = n * width + t;
            out[pos / 32] |= (((value >> t) & 1) as u32) << (pos % 32);
        }
    }
}

fn bit_at(words: &[u32], index: usize) -> u8 {
    ((words[index / 32] >> (index % 32)) & 1) as u8
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::slice;
    use hekate_math::Block256;
    use hekate_program::circuit::{Circuit, CircuitProgram};
    use hekate_program::{Air, FixedShape, ProgramInstance, ProgramWitness};
    use hekate_sdk::preflight::{TableId, preflight};
    use hekate_testkit::cell::{set_bit, xor_b32};
    use hekate_testkit::fault::Fault;

    use crate::atoms::exp_form::ExpBasis;
    use crate::chiplets::modmul::request::ModmulRequest;
    use crate::chiplets::modmul::{
        ModmulParams, PALLAS_P, PALLAS_P_MODULUS, PRODUCT_768, RSA_2048, RSA_3072,
    };

    struct Statement {
        program: CircuitProgram<Block256>,
        chiplet: ModmulChiplet,
        request: ModmulRequest,
        active: usize,
    }

    impl Statement {
        fn new(params: ModmulParams, calls: usize) -> Self {
            let chiplet = ModmulChiplet::new(params, calls).unwrap();
            let mut cx = Circuit::<Block256>::new("ModmulHost", 2).unwrap();

            let request = ModmulRequest::declare(&mut cx, &params, 0);
            let active = cx.column(ColumnType::Bit);

            cx.fix(
                active,
                FixedShape::Cadence {
                    stride: 1,
                    count: calls,
                    origin: 0,
                    values: vec![Block256::ONE],
                },
            );

            request.connect(&mut cx, active).unwrap();
            cx.attach(chiplet.def().unwrap());

            Self {
                program: cx.compile().unwrap(),
                chiplet,
                request,
                active: active.index(),
            }
        }

        fn witness(
            &self,
            calls: &[ModmulCall],
            chiplet: ColumnTrace,
        ) -> (ProgramInstance<Block256>, ProgramWitness<Block256>) {
            let mut tb = TraceBuilder::new(self.program.column_layout(), 1).unwrap();

            for (row, call) in calls.iter().enumerate() {
                self.request.write(&mut tb, row, call).unwrap();
                tb.set_bit(self.active, row, Bit::ONE).unwrap();
            }

            (
                ProgramInstance::new(2, Vec::new()),
                ProgramWitness::new(tb.build()).with_chiplets(vec![chiplet]),
            )
        }

        fn assert_sole_root(
            &self,
            honest: &[ModmulCall],
            forged: &[ModmulCall],
            chiplet: ColumnTrace,
            row: usize,
            root: usize,
        ) {
            let lies = forged
                .iter()
                .filter(|call| {
                    let truth =
                        ModmulCall::new(&call.params, call.x(), call.y(), call.modulus()).unwrap();

                    truth.result() != call.result()
                })
                .count();

            assert_eq!(lies, 1);
            assert_eq!(
                self.chiplet.program.constraint_ast().roots.len(),
                self.chiplet.plan.roots.len()
            );

            let honest_chiplet = self.chiplet.trace(honest).unwrap();
            let (instance, witness) = self.witness(honest, honest_chiplet);
            let report = preflight(&self.program, &instance, &witness).unwrap();

            assert!(report.is_clean(), "{report}");

            let (instance, witness) = self.witness(forged, chiplet);
            let report = preflight(&self.program, &instance, &witness).unwrap();

            Fault {
                constraint_rows: &[(TableId::Chiplet(0), row, None)],
                ..Fault::NONE
            }
            .assert_sole(&report);

            let roots: Vec<usize> = report
                .constraint_violations
                .iter()
                .map(|v| v.constraint_idx)
                .collect();

            assert_eq!(roots, [root]);
        }
    }

    fn decrement(words: &mut [u32]) {
        for word in words.iter_mut() {
            let (value, borrow) = word.overflowing_sub(1);
            *word = value;

            if !borrow {
                break;
            }
        }
    }

    fn add_assign(a: &mut [u32], b: &[u32]) {
        let mut carry = 0u64;
        for (x, &y) in a.iter_mut().zip(b) {
            let sum = u64::from(*x) + u64::from(y) + carry;
            *x = sum as u32;
            carry = sum >> 32;
        }
    }

    fn power_quotient(call: &mut ModmulCall, bits: usize) {
        let modulus = call.modulus().to_vec();

        let mut power = vec![0u32; bits / 32 + 1];
        power[bits / 32] = 1 << (bits % 32);

        let mut acc = vec![0u32; modulus.len() + 1];
        bigint::divrem(&power, &modulus, &mut call.q, &mut acc).unwrap();

        call.r.copy_from_slice(&acc[..modulus.len()]);
    }

    fn sole_root(plan: &Plan, matches: impl Fn(&Root) -> bool) -> usize {
        let roots: Vec<usize> = plan
            .roots
            .iter()
            .enumerate()
            .filter(|(_, root)| matches(root))
            .map(|(i, _)| i)
            .collect();

        assert_eq!(roots.len(), 1);

        roots[0]
    }

    fn cells(plan: &Plan, affine: usize) -> Vec<Cell> {
        plan.terms[plan.affines[affine].terms.range()]
            .iter()
            .map(|term| term.cell)
            .collect()
    }

    fn single_trace(st: &Statement, forged: &Witness) -> ColumnTrace {
        let chiplet = &st.chiplet;
        let g = &chiplet.geometry;

        let Cols::Single(c) = &chiplet.layout.cols else {
            unreachable!();
        };

        let mut padding = Witness::new(g);
        padding.load(g, None).unwrap();

        let num_vars = chiplet.num_rows.trailing_zeros() as usize;

        let mut tb = TraceBuilder::new_secret(&chiplet.layout.physical, num_vars).unwrap();
        let mut eval = Evaluator::new(&chiplet.plan, &chiplet.layout);
        let mut carry = vec![0u32; c.carry.count];
        let mut rows = RowCtx {
            tb: &mut tb,
            eval: &mut eval,
            g,
            c,
            carry: &mut carry,
            calls: 1,
            num_rows: chiplet.num_rows,
        };

        rows.row(0, forged).unwrap();

        for row in 1..chiplet.num_rows {
            rows.row(row, &padding).unwrap();
        }

        tb.build()
    }

    fn systolic_trace(
        st: &Statement,
        calls: &[Witness],
        mut patch: impl FnMut(usize, &mut Evaluator<'_>),
    ) -> ColumnTrace {
        let chiplet = &st.chiplet;
        let g = &chiplet.geometry;
        let per_call = g.rows_per_call;
        let num_rows = chiplet.num_rows;

        let Cols::Systolic(c) = &chiplet.layout.cols else {
            unreachable!();
        };

        let mut padding = Witness::new(g);
        padding.load(g, None).unwrap();

        let zero = Witness::new(g);

        let call = |i: usize| calls.get(i).unwrap_or(&padding);

        let last_call = match num_rows % per_call {
            0 => num_rows / per_call - 1,
            _ => num_rows / per_call,
        };

        let num_vars = num_rows.trailing_zeros() as usize;

        let mut tb = TraceBuilder::new_secret(&chiplet.layout.physical, num_vars).unwrap();
        let mut eval = Evaluator::new(&chiplet.plan, &chiplet.layout);
        let mut carry = vec![0u32; c.carry.count];

        eval.prime(c.last.col);

        let mut rows = RowCtx {
            tb: &mut tb,
            eval: &mut eval,
            g,
            c,
            carry: &mut carry,
            calls: calls.len(),
            num_rows,
        };

        for row in last_call * per_call..num_rows {
            rows.row(row, call(last_call), &zero).unwrap();
        }

        for row in 0..num_rows {
            let i = row / per_call;
            let previous = call(i.checked_sub(1).unwrap_or(last_call));

            patch(row, &mut *rows.eval);
            rows.row(row, call(i), previous).unwrap();
        }

        tb.build()
    }

    #[test]
    fn remainder_past_modulus_rejected() {
        let st = Statement::new(PALLAS_P, 1);

        let mut below = PALLAS_P_MODULUS;
        decrement(&mut below);

        let honest = ModmulCall::new(&PALLAS_P, &below, &below, &PALLAS_P_MODULUS).unwrap();

        let mut forged = ModmulCall::new(&PALLAS_P, &below, &below, &PALLAS_P_MODULUS).unwrap();
        decrement(&mut forged.q);
        add_assign(&mut forged.r, &PALLAS_P_MODULUS);

        let Cols::Single(SingleCols {
            reduction: Some(reduction),
            ..
        }) = &st.chiplet.layout.cols
        else {
            unreachable!();
        };

        let top = 32 * PALLAS_P.words - 1;

        let mut chiplet = st.chiplet.trace(slice::from_ref(&forged)).unwrap();
        xor_b32(
            &mut chiplet,
            reduction.borrow.phys + top / 32,
            0,
            1 << (top % 32),
        );

        let plan = &st.chiplet.plan;
        let carry_in = Cell {
            col: reduction
                .borrow
                .bit(st.chiplet.geometry.width() - 2)
                .index(),
            next: false,
        };

        let root = sole_root(plan, |root| {
            matches!(root.form, Form::Product { .. }) && cells(plan, root.out) == [carry_in]
        });

        st.assert_sole_root(
            slice::from_ref(&honest),
            slice::from_ref(&forged),
            chiplet,
            0,
            root,
        );
    }

    #[test]
    fn remainder_equal_to_modulus_rejected() {
        let st = Statement::new(RSA_2048, 1);

        let modulus = vec![0x9e37_79b9u32; RSA_2048.words];
        let mut one = vec![0u32; RSA_2048.words];
        one[0] = 1;

        let honest = ModmulCall::new(&RSA_2048, &modulus, &one, &modulus).unwrap();
        let mut forged = ModmulCall::new(&RSA_2048, &modulus, &one, &modulus).unwrap();

        forged.q.fill(0);
        forged.r.copy_from_slice(&modulus);

        let chiplet = st.chiplet.trace(slice::from_ref(&forged)).unwrap();

        let Cols::Systolic(c) = &st.chiplet.layout.cols else {
            unreachable!();
        };

        let plan = &st.chiplet.plan;
        let top_borrow = Cell {
            col: c.borrow.bit(st.chiplet.geometry.limb - 1).index(),
            next: false,
        };

        let root = sole_root(plan, |root| match root.form {
            Form::Product { affines, .. } => affines.range().any(|a| {
                plan.affines[a].constant == Block128::ONE && cells(plan, a) == [top_borrow]
            }),
            _ => false,
        });

        st.assert_sole_root(
            slice::from_ref(&honest),
            slice::from_ref(&forged),
            chiplet,
            st.chiplet.rows_per_call() - 1,
            root,
        );
    }

    #[test]
    fn top_column_forge_rejected() {
        let st = Statement::new(PALLAS_P, 1);
        let g = &st.chiplet.geometry;
        let zero = vec![0u32; PALLAS_P.words];

        let honest = ModmulCall::new(&PALLAS_P, &zero, &zero, &PALLAS_P_MODULUS).unwrap();

        let mut forged = ModmulCall::new(&PALLAS_P, &zero, &zero, &PALLAS_P_MODULUS).unwrap();
        power_quotient(&mut forged, g.digit * g.columns);

        let mut witness = Witness::new(g);
        witness.fill(g, Some(&forged));

        assert!(!witness.carry(g));

        let plan = &st.chiplet.plan;
        let root = sole_root(plan, |root| {
            let out = plan.affines[root.out];

            matches!(root.form, Form::Product { .. })
                && out.terms.range().is_empty()
                && out.constant != Block128::ZERO
        });

        st.assert_sole_root(
            slice::from_ref(&honest),
            slice::from_ref(&forged),
            single_trace(&st, &witness),
            0,
            root,
        );
    }

    #[test]
    fn tail_closure_forge_rejected() {
        let st = Statement::new(RSA_3072, 2);
        let g = &st.chiplet.geometry;
        let modulus = vec![0x9e37_79b9u32; RSA_3072.words];
        let zero = vec![0u32; RSA_3072.words];

        let call = || ModmulCall::new(&RSA_3072, &zero, &zero, &modulus).unwrap();

        let honest = [call(), call()];

        let mut forged = [call(), call()];
        power_quotient(&mut forged[0], g.digit * (g.columns + 1));

        let mut first = Witness::new(g);
        first.fill(g, Some(&forged[0]));

        assert!(!first.carry(g));

        let beta = 1u128 << (g.carry_bits - 1);

        assert_eq!(first.carries[g.columns], beta - (1 << g.digit));

        first.carries.push(beta - 1);

        let mut second = Witness::new(g);
        second.load(g, Some(&forged[1])).unwrap();

        let g_beta = ExpBasis::<Block128>::new().unwrap().tower_pow2()[g.carry_bits - 1];

        let plan = &st.chiplet.plan;
        let root = sole_root(plan, |root| match root.form {
            Form::Product { affines, .. } => {
                affines.range().any(|a| plan.affines[a].constant == g_beta)
            }
            _ => false,
        });

        let chiplet = systolic_trace(&st, &[first, second], |_, _| {});
        st.assert_sole_root(&honest, &forged, chiplet, 2 * g.rows_per_call - 1, root);
    }

    #[test]
    fn carry_reset_forge_rejected() {
        let st = Statement::new(RSA_2048, 2);
        let g = &st.chiplet.geometry;
        let per_call = g.rows_per_call;
        let modulus = vec![0x9e37_79b9u32; RSA_2048.words];
        let zero = vec![0u32; RSA_2048.words];

        let mut one = vec![0u32; RSA_2048.words];
        one[0] = 1;

        let call = || ModmulCall::new(&RSA_2048, &zero, &one, &modulus).unwrap();

        let honest = [call(), call()];

        let mut forged = [call(), call()];
        forged[1].r[0] = 1;

        let mut first = Witness::new(g);
        first.load(g, Some(&honest[0])).unwrap();

        let mut second = Witness::new(g);
        second.load(g, Some(&honest[1])).unwrap();

        second.r[0] = 1;

        bigint::borrows(&second.r, &second.m, &mut second.borrows);

        let exp = ExpBasis::<Block128>::new().unwrap().tower_pow2();
        let g_beta = exp[g.carry_bits - 1];
        let forged_in = (g_beta * exp[0]).to_hardware();

        let plan = &st.chiplet.plan;
        let reset = sole_root(plan, |root| match root.form {
            Form::Select { on, .. } => {
                let on = plan.affines[on];

                on.terms.range().is_empty() && on.constant == g_beta
            }
            _ => false,
        });

        let own_in = cells(plan, plan.roots[reset].out)[0].col;

        let chiplet = systolic_trace(&st, &[first, second], |row, eval| {
            if row == per_call {
                eval.cur[own_in] = forged_in;
            }
        });

        st.assert_sole_root(&honest, &forged, chiplet, per_call - 1, reset);
    }

    #[test]
    fn borrow_reset_forge_rejected() {
        let st = Statement::new(RSA_2048, 2);
        let g = &st.chiplet.geometry;
        let per_call = g.rows_per_call;
        let modulus = vec![0x9e37_79b9u32; RSA_2048.words];

        let mut one = vec![0u32; RSA_2048.words];
        one[0] = 1;

        let call = || ModmulCall::new(&RSA_2048, &modulus, &one, &modulus).unwrap();

        let honest = [call(), call()];

        let mut forged = [call(), call()];
        forged[1].q.fill(0);
        forged[1].r.copy_from_slice(&modulus);

        let mut first = Witness::new(g);
        first.load(g, Some(&forged[0])).unwrap();

        let mut second = Witness::new(g);
        second.load(g, Some(&forged[1])).unwrap();
        second.borrows.fill(u32::MAX);

        let Cols::Systolic(c) = &st.chiplet.layout.cols else {
            unreachable!();
        };

        let mut chiplet = systolic_trace(&st, &[first, second], |_, _| {});
        set_bit(&mut chiplet, c.b_in.phys, per_call, Bit::ONE);

        let plan = &st.chiplet.plan;
        let b_in = Cell {
            col: c.b_in.col.index(),
            next: true,
        };

        let root = sole_root(plan, |root| {
            matches!(root.form, Form::Select { .. }) && cells(plan, root.out) == [b_in]
        });

        st.assert_sole_root(&honest, &forged, chiplet, per_call - 1, root);
    }

    #[test]
    fn product_digit_forge_rejected() {
        let st = Statement::new(PRODUCT_768, 1);
        let g = &st.chiplet.geometry;
        let plan = &st.chiplet.plan;

        let x: Vec<u32> = (0..PRODUCT_768.words as u32)
            .map(|i| 0x9e37_79b9 ^ i)
            .collect();
        let honest = ModmulCall::new(&PRODUCT_768, &x, &x, &[]).unwrap();

        let closings: Vec<usize> = plan
            .roots
            .iter()
            .enumerate()
            .filter(|(_, root)| root.assign == Assign::Coords)
            .map(|(i, _)| i)
            .collect();

        for column in [1, g.columns - 2] {
            let bit = g.digit * column;

            let mut forged = ModmulCall::new(&PRODUCT_768, &x, &x, &[]).unwrap();
            forged.r[bit / 32] ^= 1 << (bit % 32);

            let mut witness = Witness::new(g);
            witness.load(g, Some(&honest)).unwrap();
            witness.r[bit / 32] ^= 1 << (bit % 32);

            let gamma = cells(plan, plan.roots[closings[column]].out);
            let root = sole_root(plan, |root| {
                root.assign == Assign::None
                    && matches!(root.form, Form::Product { .. })
                    && cells(plan, root.out) == gamma
            });

            st.assert_sole_root(
                slice::from_ref(&honest),
                slice::from_ref(&forged),
                single_trace(&st, &witness),
                0,
                root,
            );
        }
    }

    #[test]
    fn product_carry_reset_rejected() {
        let st = Statement::new(PRODUCT_768, 1);
        let g = &st.chiplet.geometry;
        let plan = &st.chiplet.plan;

        let top = g.columns - 1;
        let bit = g.digit * top;
        let beta = 1u128 << (g.carry_bits - 1);

        let x: Vec<u32> = (0..PRODUCT_768.words as u32)
            .map(|i| 0x9e37_79b9 ^ i)
            .collect();
        let honest = ModmulCall::new(&PRODUCT_768, &x, &x, &[]).unwrap();

        let mut witness = Witness::new(g);
        witness.load(g, Some(&honest)).unwrap();

        let carry = witness.carries[top] - beta;

        assert_ne!(carry, 0);
        assert_eq!(bigint::bits(&witness.r, bit, g.digit), carry);

        let mut forged = ModmulCall::new(&PRODUCT_768, &x, &x, &[]).unwrap();

        for b in bit..bit + g.digit {
            forged.r[b / 32] &= !(1 << (b % 32));
            witness.r[b / 32] &= !(1 << (b % 32));
        }

        witness.carries[top] = beta;

        let closing = plan
            .roots
            .iter()
            .enumerate()
            .filter(|(_, root)| root.assign == Assign::Coords)
            .map(|(i, _)| i)
            .nth(top - 1)
            .unwrap();

        let gamma = cells(plan, plan.roots[closing].out);
        let root = sole_root(plan, |root| {
            root.assign == Assign::None
                && matches!(root.form, Form::Product { .. })
                && cells(plan, root.out) == gamma
        });

        st.assert_sole_root(
            slice::from_ref(&honest),
            slice::from_ref(&forged),
            single_trace(&st, &witness),
            0,
            root,
        );
    }
}
