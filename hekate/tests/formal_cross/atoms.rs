// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use std::ops::Range;

use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder};
use hekate_gadgets::atoms::int_arith::{
    self, BitPacking, ModAdd, ModAddLayout, ModAddWitness, ModReduction, ModReductionLayout,
    ModReductionWitness, MulConst, RangeCheck, SchoolbookMul, SchoolbookMulLayout,
    SchoolbookMulWitness, add_carry_chain, add_carry_chain_with_carry_in, bit_packing, mod_add,
    mod_reduction, mul_const, mul_const_scratch_widths, range_check, schoolbook_mul,
    sub_borrow_chain,
};
use hekate_math::Block32;
use hekate_program::ProgramWitness;
use hekate_program::circuit::{Circuit, Packed};
use hekate_program::constraint::builder::Expr;
use hekate_verifier::prepared::Heights;

use crate::record::{Break, Case, Edit, F};

const NUM_VARS: usize = 3;
const ROWS: usize = 1 << NUM_VARS;
const WIDTH: usize = 4;
const MODULUS: u32 = 13;
const CONSTANT: u32 = 11;
const VACUOUS_BOUND: u32 = 16;
const WORD_BITS: usize = 32;
const WIDE: usize = 40;
const WIDE_MODULUS: [u32; 2] = [5, 1];
const POWER: u32 = 8;

type Chain = (Vec<bool>, Vec<bool>);

#[derive(Default)]
struct Alloc {
    next: usize,
}

impl Alloc {
    fn take(&mut self, count: usize) -> Range<usize> {
        let range = self.next..self.next + count;

        self.next += count;

        range
    }

    fn one(&mut self) -> usize {
        self.take(1).start
    }

    fn each(&mut self, widths: &[usize]) -> Vec<Range<usize>> {
        widths.iter().map(|&w| self.take(w)).collect()
    }
}

/// Bit cells of every atom call, allocated in this order,
/// which `hekate-gadgets/formal/Cross.lean` repeats.
struct Cells {
    x: Range<usize>,
    y: Range<usize>,
    carry_in: usize,
    sum: Range<usize>,
    sum_carries: Range<usize>,
    sum_in: Range<usize>,
    sum_in_carries: Range<usize>,
    diff: Range<usize>,
    diff_borrows: Range<usize>,
    below: Range<usize>,
    vacuous: Range<usize>,
    times: Range<usize>,
    times_results: Vec<Range<usize>>,
    times_carries: Vec<Range<usize>>,
    mod_sum: Range<usize>,
    mod_carries: Range<usize>,
    mod_borrows: Range<usize>,
    mod_flag: usize,
    mod_below: Range<usize>,
    pp0: Range<usize>,
    stage_sums: Vec<Range<usize>>,
    stage_carries: Vec<Range<usize>>,
    product: Range<usize>,
    quotient: Range<usize>,
    remainder: Range<usize>,
    multiple: Range<usize>,
    multiple_results: Vec<Range<usize>>,
    multiple_carries: Vec<Range<usize>>,
    reduce_carries: Range<usize>,
    reduce_below: Range<usize>,
    one_pp0: Range<usize>,
    one_product: Range<usize>,
    wide_x: Range<usize>,
    wide_y: Range<usize>,
    wide_below: Range<usize>,
    wide_sum: Range<usize>,
    wide_carries: Range<usize>,
    wide_borrows: Range<usize>,
    wide_flag: usize,
    wide_mod_below: Range<usize>,
    times_power: Range<usize>,
    times_zero: Range<usize>,
    count: usize,
}

impl Cells {
    fn new() -> errors::Result<Self> {
        let times = mul_const_scratch_widths(WIDTH, CONSTANT);
        let add = ModAddLayout::new(WIDTH, &[MODULUS])?;
        let stages = SchoolbookMulLayout::new(WIDTH, WIDTH)?;
        let reduce = ModReductionLayout::new(WIDTH, stages.product_width, MODULUS)?;
        let one = SchoolbookMulLayout::new(WIDTH, 1)?;
        let wide = ModAddLayout::new(WIDE, &WIDE_MODULUS)?;
        let power = mul_const_scratch_widths(WIDTH, POWER);
        let zero = mul_const_scratch_widths(WIDTH, 0);

        let mut at = Alloc::default();

        Ok(Self {
            x: at.take(WIDTH),
            y: at.take(WIDTH),
            carry_in: at.one(),
            sum: at.take(WIDTH),
            sum_carries: at.take(WIDTH),
            sum_in: at.take(WIDTH),
            sum_in_carries: at.take(WIDTH),
            diff: at.take(WIDTH),
            diff_borrows: at.take(WIDTH),
            below: at.take(WIDTH - 1),
            vacuous: at.take(WIDTH - 1),
            times: at.take(times.result_width),
            times_results: at.each(&times.scratch_result_widths),
            times_carries: at.each(&times.scratch_carry_widths),
            mod_sum: at.take(WIDTH),
            mod_carries: at.take(add.carry_width),
            mod_borrows: at.take(add.borrow_width),
            mod_flag: at.one(),
            mod_below: at.take(add.range_borrow_width),
            pp0: at.take(stages.pp0_width),
            stage_sums: at.each(&stages.sum_widths),
            stage_carries: at.each(&stages.carry_widths),
            product: at.take(stages.product_width),
            quotient: at.take(WIDTH),
            remainder: at.take(WIDTH),
            multiple: at.take(reduce.quot_x_mod_width),
            multiple_results: at.each(&reduce.mul_layout.scratch_result_widths),
            multiple_carries: at.each(&reduce.mul_layout.scratch_carry_widths),
            reduce_carries: at.take(reduce.add_carry_width),
            reduce_below: at.take(reduce.range_borrow_width),
            one_pp0: at.take(one.pp0_width),
            one_product: at.take(one.product_width),
            wide_x: at.take(WIDE),
            wide_y: at.take(WIDE),
            wide_below: at.take(WIDE - 1),
            wide_sum: at.take(WIDE),
            wide_carries: at.take(wide.carry_width),
            wide_borrows: at.take(wide.borrow_width),
            wide_flag: at.one(),
            wide_mod_below: at.take(wide.range_borrow_width),
            times_power: at.take(power.result_width),
            times_zero: at.take(zero.result_width),
            count: at.next,
        })
    }
}

pub fn case() -> errors::Result<Case> {
    let cells = Cells::new()?;
    let words = cells.count.div_ceil(WORD_BITS);

    let mut cx = Circuit::<F>::new("FormalAtoms", ROWS)?;

    let packed = cx.expand_bits(words, ColumnType::B32);
    let word = cx.column(ColumnType::B32);

    constrain(&cx, &cells, packed, word.index())?;

    Ok(Case {
        name: "atoms",
        program: cx.compile()?,
        heights: Heights {
            main_rows: ROWS,
            chiplet_rows: Vec::new(),
        },
        public: Vec::new(),
        witness: ProgramWitness::new(trace(&cells, words)?),
        breaks: breaks(&cells, words),
    })
}

fn constrain(cx: &Circuit<F>, cells: &Cells, packed: Packed, word: usize) -> errors::Result<()> {
    let cs = cx.cs();

    let bit = |k: usize| cs.col(packed.bits(k / WORD_BITS).at(k % WORD_BITS).index());
    let bits = |range: &Range<usize>| range.clone().map(bit).collect::<Vec<_>>();
    let groups = |ranges: &[Range<usize>]| ranges.iter().map(bits).collect::<Vec<_>>();

    let x = bits(&cells.x);
    let y = bits(&cells.y);
    let carry_in = bit(cells.carry_in);

    add_carry_chain(
        cs,
        &int_arith::Chain::new(&x, &y, &bits(&cells.sum), &bits(&cells.sum_carries))?,
    );
    add_carry_chain_with_carry_in(
        cs,
        carry_in,
        &int_arith::Chain::new(&x, &y, &bits(&cells.sum_in), &bits(&cells.sum_in_carries))?,
    );

    sub_borrow_chain(
        cs,
        &int_arith::Chain::new(&x, &y, &bits(&cells.diff), &bits(&cells.diff_borrows))?,
    );

    range_check(cs, &RangeCheck::new(&x, &bits(&cells.below), &[MODULUS])?);
    range_check(
        cs,
        &RangeCheck::new(&y, &bits(&cells.vacuous), &[VACUOUS_BOUND])?,
    );

    let times_results = groups(&cells.times_results);
    let times_carries = groups(&cells.times_carries);

    mul_const(
        cs,
        &MulConst::new(
            &x,
            &bits(&cells.times),
            &slices(&times_results),
            &slices(&times_carries),
            CONSTANT,
        )?,
    );

    mod_add(
        cs,
        &ModAdd::new(
            &x,
            &y,
            &bits(&cells.mod_sum),
            &ModAddWitness {
                carry: &bits(&cells.mod_carries),
                borrow: &bits(&cells.mod_borrows),
                flag: bit(cells.mod_flag),
                range_borrow: &bits(&cells.mod_below),
            },
            &ModAddLayout::new(WIDTH, &[MODULUS])?,
        )?,
    );

    let product = bits(&cells.product);
    let stage_sums = groups(&cells.stage_sums);
    let stage_carries = groups(&cells.stage_carries);

    schoolbook_mul(
        cs,
        &SchoolbookMul::new(
            &x,
            &y,
            &product,
            &SchoolbookMulWitness {
                pp0: &bits(&cells.pp0),
                sums: &slices(&stage_sums),
                carries: &slices(&stage_carries),
            },
        )?,
    );

    let multiple_results = groups(&cells.multiple_results);
    let multiple_carries = groups(&cells.multiple_carries);

    mod_reduction(
        cs,
        &ModReduction::new(
            &product,
            &bits(&cells.quotient),
            &bits(&cells.remainder),
            &ModReductionWitness {
                quot_x_mod_bits: &bits(&cells.multiple),
                mul_scratch_results: &slices(&multiple_results),
                mul_scratch_carries: &slices(&multiple_carries),
                add_carry_bits: &bits(&cells.reduce_carries),
                range_borrow_bits: &bits(&cells.reduce_below),
            },
            MODULUS,
        )?,
    );

    schoolbook_mul(
        cs,
        &SchoolbookMul::new(
            &x,
            &[carry_in],
            &bits(&cells.one_product),
            &SchoolbookMulWitness {
                pp0: &bits(&cells.one_pp0),
                sums: &[],
                carries: &[],
            },
        )?,
    );

    let wide_x = bits(&cells.wide_x);
    let wide_y = bits(&cells.wide_y);

    range_check(
        cs,
        &RangeCheck::new(&wide_x, &bits(&cells.wide_below), &WIDE_MODULUS)?,
    );
    mod_add(
        cs,
        &ModAdd::new(
            &wide_x,
            &wide_y,
            &bits(&cells.wide_sum),
            &ModAddWitness {
                carry: &bits(&cells.wide_carries),
                borrow: &bits(&cells.wide_borrows),
                flag: bit(cells.wide_flag),
                range_borrow: &bits(&cells.wide_mod_below),
            },
            &ModAddLayout::new(WIDE, &WIDE_MODULUS)?,
        )?,
    );

    mul_const(
        cs,
        &MulConst::new(&x, &bits(&cells.times_power), &[], &[], POWER)?,
    );
    mul_const(
        cs,
        &MulConst::new(&x, &bits(&cells.times_zero), &[], &[], 0)?,
    );

    bit_packing(cs, &BitPacking::new(cs.col(word), &x)?);

    Ok(())
}

fn trace(cells: &Cells, words: usize) -> errors::Result<ColumnTrace> {
    let layout = vec![ColumnType::B32; words + 1];
    let mut tb = TraceBuilder::new(&layout, NUM_VARS)?;

    for row in 0..ROWS {
        for (col, value) in pack(&row_bits(cells, row), words).into_iter().enumerate() {
            tb.set_b32(col, row, Block32(value))?;
        }

        tb.set_b32(words, row, Block32(operand(3, 1, row) as u32))?;
    }

    Ok(tb.build())
}

fn row_bits(cells: &Cells, row: usize) -> Vec<bool> {
    let x = operand(3, 1, row);
    let y = operand(5, 2, row);
    let carry_in = (row % 2) as u64;
    let m = u64::from(MODULUS);
    let full = (1 << WIDTH) - 1;

    let below = |bound: u64, value: u64| ripple(bound - 1, value, 0, true, WIDTH).1;

    let mut bits = vec![false; cells.count];

    put(&mut bits, &cells.x, &value_bits(x, WIDTH));
    put(&mut bits, &cells.y, &value_bits(y, WIDTH));

    bits[cells.carry_in] = carry_in == 1;

    let (sum, carries) = ripple(x, y, 0, false, WIDTH);

    put(&mut bits, &cells.sum, &sum);
    put(&mut bits, &cells.sum_carries, &carries);

    let (sum_in, carries_in) = ripple(x, y, carry_in, false, WIDTH);

    put(&mut bits, &cells.sum_in, &sum_in);
    put(&mut bits, &cells.sum_in_carries, &carries_in);

    let (diff, borrows) = ripple(x, y, 0, true, WIDTH);

    put(&mut bits, &cells.diff, &diff);
    put(&mut bits, &cells.diff_borrows, &borrows);
    put(&mut bits, &cells.below, &below(m, x));
    put(&mut bits, &cells.vacuous, &below(full + 1, y));

    let times = mul_const_steps(x, CONSTANT);

    put_steps(
        &mut bits,
        &cells.times,
        &cells.times_results,
        &cells.times_carries,
        &times,
    );

    let flag = x + y >= m;
    let reduced = x + y - u64::from(flag) * m;
    let (mod_sum, mod_borrows) = ripple((x + y) & full, u64::from(flag) * m, 0, true, WIDTH);

    assert_eq!(mod_sum, value_bits(reduced, WIDTH));

    put(&mut bits, &cells.mod_sum, &mod_sum);
    put(&mut bits, &cells.mod_carries, &carries);
    put(&mut bits, &cells.mod_borrows, &mod_borrows);

    bits[cells.mod_flag] = flag;

    put(&mut bits, &cells.mod_below, &below(m, reduced));

    let (pp0, stages) = schoolbook(x, y, WIDTH);

    put(&mut bits, &cells.pp0, &value_bits(pp0, WIDTH));

    for (j, (result, carries)) in stages.iter().enumerate() {
        let target = match cells.stage_sums.get(j) {
            Some(range) => range,
            None => &cells.product,
        };

        put(&mut bits, target, result);
        put(&mut bits, &cells.stage_carries[j], carries);
    }

    let p = x * y;
    let (q, r) = (p / m, p % m);

    put(&mut bits, &cells.quotient, &value_bits(q, WIDTH));
    put(&mut bits, &cells.remainder, &value_bits(r, WIDTH));
    put_steps(
        &mut bits,
        &cells.multiple,
        &cells.multiple_results,
        &cells.multiple_carries,
        &mul_const_steps(q, MODULUS),
    );

    let add_width = cells.reduce_carries.len();
    let (total, add_carries) = ripple(m * q, r, 0, false, add_width);

    assert_eq!(total, value_bits(p, add_width));

    put(&mut bits, &cells.reduce_carries, &add_carries);
    put(&mut bits, &cells.reduce_below, &below(m, r));

    let one = carry_in * x;

    put(&mut bits, &cells.one_pp0, &value_bits(one, WIDTH));
    put(&mut bits, &cells.one_product, &value_bits(one, WIDTH + 1));

    let wide_m = u64::from(WIDE_MODULUS[1]) << 32 | u64::from(WIDE_MODULUS[0]);
    let wide_a = (0x9E37_79B9 * row as u64 + 0xFFFF_FFF0) % wide_m;
    let wide_b = (0x85EB_CA6B * row as u64 + 0x8000_0000) % wide_m;
    let wide_flag = wide_a + wide_b >= wide_m;
    let wide_reduced = wide_a + wide_b - u64::from(wide_flag) * wide_m;
    let (_, wide_carries) = ripple(wide_a, wide_b, 0, false, WIDE);
    let (wide_sum, wide_borrows) = ripple(
        (wide_a + wide_b) & ((1 << WIDE) - 1),
        u64::from(wide_flag) * wide_m,
        0,
        true,
        WIDE,
    );

    put(&mut bits, &cells.wide_x, &value_bits(wide_a, WIDE));
    put(&mut bits, &cells.wide_y, &value_bits(wide_b, WIDE));
    put(
        &mut bits,
        &cells.wide_below,
        &ripple(wide_m - 1, wide_a, 0, true, WIDE).1,
    );
    put(&mut bits, &cells.wide_sum, &wide_sum);
    put(&mut bits, &cells.wide_carries, &wide_carries);
    put(&mut bits, &cells.wide_borrows, &wide_borrows);

    bits[cells.wide_flag] = wide_flag;

    put(
        &mut bits,
        &cells.wide_mod_below,
        &ripple(wide_m - 1, wide_reduced, 0, true, WIDE).1,
    );
    put(
        &mut bits,
        &cells.times_power,
        &value_bits(x * u64::from(POWER), cells.times_power.len()),
    );

    bits
}

fn breaks(cells: &Cells, words: usize) -> Vec<Break> {
    let flip = |name: &'static str, cell: usize, row: usize| {
        let word = pack(&row_bits(cells, row), words)[cell / WORD_BITS] ^ (1 << (cell % WORD_BITS));

        Break {
            name,
            edits: vec![Edit {
                table: 0,
                col: cell / WORD_BITS,
                row,
                value: u128::from(word),
            }],
        }
    };

    vec![
        flip("sum", cells.sum.start, 1),
        flip("carry_in", cells.sum_in.start + 1, 2),
        flip("borrow", cells.diff_borrows.start, 3),
        flip("range", cells.below.start, 4),
        flip("times", cells.times.start + 2, 5),
        flip("mod_add", cells.mod_flag, 2),
        flip("schoolbook", cells.product.start + 3, 6),
        flip("reduction", cells.quotient.start, 7),
        flip("one_bit", cells.one_product.start + WIDTH, 1),
        Break {
            name: "packing",
            edits: vec![Edit {
                table: 0,
                col: words,
                row: 0,
                value: operand(3, 1, 0) as u128 + 1,
            }],
        },
    ]
}

fn mul_const_steps(x: u64, constant: u32) -> Vec<Chain> {
    let layout = mul_const_scratch_widths(WIDTH, constant);
    let digits = &layout.digits;

    let mut acc = x << digits[0].shift;
    let mut steps = Vec::with_capacity(digits.len() - 1);

    for (digit, &width) in digits[1..].iter().zip(&layout.scratch_carry_widths) {
        let term = x << digit.shift;

        steps.push(ripple(acc, term, 0, digit.negative, width));

        acc = match digit.negative {
            true => acc - term,
            false => acc + term,
        };
    }

    steps
}

fn schoolbook(x: u64, y: u64, b_width: usize) -> (u64, Vec<Chain>) {
    let pp0 = (y & 1) * x;

    let mut acc = pp0;
    let mut stages = Vec::with_capacity(b_width - 1);

    for j in 1..b_width {
        let term = ((y >> j) & 1) * (x << j);

        stages.push(ripple(acc, term, 0, false, WIDTH + j + 1));

        acc += term;
    }

    (pp0, stages)
}

fn ripple(a: u64, b: u64, carry_in: u64, subtract: bool, width: usize) -> Chain {
    let mut carry = carry_in as i64;
    let mut out = Vec::with_capacity(width);
    let mut carries = Vec::with_capacity(width);

    for k in 0..width {
        let (ak, bk) = (((a >> k) & 1) as i64, ((b >> k) & 1) as i64);

        let t = match subtract {
            true => ak - bk - carry,
            false => ak + bk + carry,
        };

        carry = match subtract {
            true => i64::from(t < 0),
            false => t >> 1,
        };

        out.push(t.rem_euclid(2) == 1);
        carries.push(carry == 1);
    }

    (out, carries)
}

fn put_steps(
    bits: &mut [bool],
    result: &Range<usize>,
    results: &[Range<usize>],
    carries: &[Range<usize>],
    steps: &[Chain],
) {
    for (j, (step_result, step_carries)) in steps.iter().enumerate() {
        let target = match results.get(j) {
            Some(range) => range,
            None => result,
        };

        put(bits, target, step_result);
        put(bits, &carries[j], step_carries);
    }
}

fn put(bits: &mut [bool], range: &Range<usize>, src: &[bool]) {
    let (head, tail) = src.split_at(range.len().min(src.len()));

    assert!(
        tail.iter().all(|&b| !b),
        "{range:?}: set bit past the cells"
    );

    bits[range.start..range.start + head.len()].copy_from_slice(head);
}

fn value_bits(value: u64, width: usize) -> Vec<bool> {
    assert!(value >> width == 0, "{value} overflows {width} bits");

    (0..width).map(|k| (value >> k) & 1 == 1).collect()
}

fn pack(bits: &[bool], words: usize) -> Vec<u32> {
    let mut out = vec![0u32; words];
    for (k, _) in bits.iter().enumerate().filter(|(_, b)| **b) {
        out[k / WORD_BITS] |= 1 << (k % WORD_BITS);
    }

    out
}

fn operand(step: usize, offset: usize, row: usize) -> u64 {
    ((step * row + offset) % MODULUS as usize) as u64
}

fn slices<'a, 'b>(groups: &'b [Vec<Expr<'a, F>>]) -> Vec<&'b [Expr<'a, F>]> {
    groups.iter().map(Vec::as_slice).collect()
}
