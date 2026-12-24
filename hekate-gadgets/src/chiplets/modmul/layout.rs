// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use alloc::vec::Vec;
use hekate_core::trace::ColumnType;
use hekate_math::Block256;
use hekate_program::circuit::{Circuit, Col, ColRange, Packed};

use super::{Geometry, Shape};

type F = Block256;

#[derive(Clone, Copy, Debug)]
pub(super) struct Run {
    pub(super) virt: usize,
    pub(super) phys: usize,
    pub(super) count: usize,
    pub(super) ty: ColumnType,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Words {
    pub(super) phys: usize,
    pub(super) count: usize,
    pub(super) bits: Packed,
    pub(super) whole: ColRange,
}

impl Words {
    pub(super) fn bit(&self, index: usize) -> Col {
        self.bits.bits(index / 32).at(index % 32)
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Plain {
    pub(super) phys: usize,
    pub(super) whole: ColRange,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Shift {
    pub(super) head: Words,
    pub(super) tail: Plain,
}

impl Shift {
    pub(super) fn bit(&self, index: usize) -> Col {
        self.head.bit(index)
    }

    pub(super) fn words(&self) -> impl Iterator<Item = Col> {
        self.head.whole.iter().chain(self.tail.whole.iter())
    }

    pub(super) fn phys(&self, word: usize) -> usize {
        match word < self.head.count {
            true => self.head.phys + word,
            false => self.tail.phys + word - self.head.count,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Flag {
    pub(super) col: Col,
    pub(super) phys: usize,
}

pub(super) struct SingleCols {
    pub(super) x: Words,
    pub(super) y: Words,
    pub(super) r: Words,
    pub(super) carry: Words,
    pub(super) reduction: Option<Reduction>,
    pub(super) emit: Flag,
}

pub(super) struct Reduction {
    pub(super) q: Words,
    pub(super) borrow: Words,
}

pub(super) struct SystolicCols {
    pub(super) y: Words,
    pub(super) q: Words,
    pub(super) x: Shift,
    pub(super) r: Shift,
    pub(super) m: Shift,
    pub(super) carry: Words,
    pub(super) borrow: Words,
    pub(super) b_in: Flag,
    pub(super) last: Flag,
    pub(super) emit: Flag,
    pub(super) idle: Flag,
}

pub(super) enum Cols {
    Single(SingleCols),
    Systolic(SystolicCols),
}

pub(super) struct Layout {
    pub(super) physical: Vec<ColumnType>,
    pub(super) runs: Vec<Run>,
    pub(super) cols: Cols,
    pub(super) num_virtual: usize,
}

impl Layout {
    pub(super) fn emit(&self) -> Flag {
        match &self.cols {
            Cols::Single(c) => c.emit,
            Cols::Systolic(c) => c.emit,
        }
    }

    pub(super) fn bus_values(&self) -> Vec<Col> {
        match &self.cols {
            Cols::Single(c) => {
                c.x.whole
                    .iter()
                    .chain(c.y.whole.iter())
                    .chain(c.r.whole.iter())
                    .collect()
            }
            Cols::Systolic(c) => {
                c.x.words()
                    .chain(c.y.whole.iter())
                    .chain(c.r.words())
                    .chain(c.m.words())
                    .collect()
            }
        }
    }

    pub(super) fn result_column(&self, word: usize) -> usize {
        match &self.cols {
            Cols::Single(c) => c.r.phys + word,
            Cols::Systolic(c) => c.r.phys(word),
        }
    }
}

pub(super) struct Decl<'c> {
    cx: &'c mut Circuit<F>,
    physical: Vec<ColumnType>,
    runs: Vec<Run>,
    num_virtual: usize,
}

impl<'c> Decl<'c> {
    pub(super) fn new(cx: &'c mut Circuit<F>) -> Self {
        Self {
            cx,
            physical: Vec::new(),
            runs: Vec::new(),
            num_virtual: 0,
        }
    }

    pub(super) fn cells(&mut self, count: usize, ty: ColumnType) -> ColRange {
        let phys = self.physical.len();
        let cols = self.cx.columns(count, ty);

        self.physical.extend(core::iter::repeat_n(ty, count));

        self.num_virtual = cols.start() + cols.len();

        match self.runs.last_mut() {
            Some(run)
                if run.ty == ty
                    && run.virt + run.count == cols.start()
                    && run.phys + run.count == phys =>
            {
                run.count += count;
            }
            _ => self.runs.push(Run {
                virt: cols.start(),
                phys,
                count,
                ty,
            }),
        }

        cols
    }

    pub(super) fn finish(self, cols: Cols) -> Layout {
        Layout {
            physical: self.physical,
            runs: self.runs,
            cols,
            num_virtual: self.num_virtual,
        }
    }

    fn words(&mut self, count: usize) -> Words {
        let phys = self.physical.len();
        let bits = self.cx.expand_bits(count, ColumnType::B32);

        self.physical
            .extend(core::iter::repeat_n(ColumnType::B32, count));

        let whole = self.cx.reuse_pass_through(&bits);

        self.num_virtual = whole.start() + whole.len();

        Words {
            phys,
            count,
            bits,
            whole,
        }
    }

    fn plain(&mut self, count: usize) -> Plain {
        let phys = self.physical.len();
        let whole = self.cx.columns(count, ColumnType::B32);

        self.physical
            .extend(core::iter::repeat_n(ColumnType::B32, count));

        self.num_virtual = whole.start() + whole.len();

        Plain { phys, whole }
    }

    fn shift(&mut self, words: usize, head: usize) -> Shift {
        let head = self.words(head);
        let tail = self.plain(words - head.count);

        Shift { head, tail }
    }

    fn flag(&mut self) -> Flag {
        let phys = self.physical.len();
        let col = self.cx.column(ColumnType::Bit);

        self.physical.push(ColumnType::Bit);

        self.num_virtual = col.index() + 1;

        Flag { col, phys }
    }
}

pub(super) fn declare(decl: &mut Decl<'_>, geometry: &Geometry) -> Cols {
    match geometry.shape {
        Shape::Single => {
            let x = decl.words(geometry.words);
            let y = decl.words(geometry.words);
            let r = decl.words(geometry.r_words);
            let q = geometry.reduces.then(|| decl.words(geometry.q_words));
            let carry = decl.words(((geometry.columns - 1) * geometry.carry_bits).div_ceil(32));
            let reduction = q.map(|q| Reduction {
                q,
                borrow: decl.words(geometry.words),
            });

            Cols::Single(SingleCols {
                x,
                y,
                r,
                carry,
                reduction,
                emit: decl.flag(),
            })
        }
        Shape::Systolic => Cols::Systolic(SystolicCols {
            y: decl.words(geometry.words),
            q: decl.words(geometry.q_words),
            x: decl.shift(geometry.words, geometry.limb_words),
            r: decl.shift(geometry.words, geometry.limb_words),
            m: decl.shift(geometry.words, geometry.limb_words),
            carry: decl.words((2 * geometry.limb_digits * geometry.carry_bits).div_ceil(32)),
            borrow: decl.words(geometry.limb_words),
            b_in: decl.flag(),
            last: decl.flag(),
            emit: decl.flag(),
            idle: decl.flag(),
        }),
    }
}
