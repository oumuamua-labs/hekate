// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Products of big integers, each call proving `r = x · y mod M` with
//! `r < M` for any `x` and `y` of the table's width, those past `M`
//! included, or in unreduced tables the whole product `r = x · y`.
//! Host tables request products over the table's bus with `ModmulRequest`.
//! The modulus is constant in the constraints of fixed tables, and under
//! public moduli each call carries its words, which the host must pin.
//!
//! # Examples
//!
//! ```
//! use hekate_core::trace::{ColumnType, TraceBuilder};
//! use hekate_gadgets::chiplets::modmul::request::ModmulRequest;
//! use hekate_gadgets::chiplets::modmul::{
//!     ModmulCall, ModmulChiplet, PALLAS_P, PALLAS_P_MODULUS,
//! };
//! use hekate_math::{Bit, Block256, TowerField};
//! use hekate_program::circuit::Circuit;
//! use hekate_program::{Air, FixedShape, ProgramWitness};
//!
//! # fn main() -> hekate_core::errors::Result<()> {
//! let mut two = [0u32; 8];
//! two[0] = 2;
//!
//! let mut three = [0u32; 8];
//! three[0] = 3;
//!
//! let mut minus_one = PALLAS_P_MODULUS;
//! minus_one[0] -= 1;
//!
//! // 2 · 3 and (p - 1) · (p - 1) modulo the Pallas base prime
//! let p = &PALLAS_P_MODULUS;
//! let calls = [
//!     ModmulCall::new(&PALLAS_P, &two, &three, p)?,
//!     ModmulCall::new(&PALLAS_P, &minus_one, &minus_one, p)?,
//! ];
//!
//! assert_eq!(calls[0].result(), &[6, 0, 0, 0, 0, 0, 0, 0]);
//! assert_eq!(calls[1].result(), &[1, 0, 0, 0, 0, 0, 0, 0]);
//!
//! // Host table requesting one product on each of its active rows
//! let rows = calls.len().next_power_of_two();
//! let mut cx = Circuit::<Block256>::new("Host", rows)?;
//!
//! let request = ModmulRequest::declare(&mut cx, &PALLAS_P, 0);
//! let active = cx.column(ColumnType::Bit);
//!
//! cx.fix(
//!     active,
//!     FixedShape::Cadence {
//!         stride: 1,
//!         count: calls.len(),
//!         origin: 0,
//!         values: vec![Block256::ONE],
//!     },
//! );
//!
//! request.connect(&mut cx, active)?;
//!
//! // The modmul table answers every request of the program
//! let chiplet = ModmulChiplet::new(PALLAS_P, calls.len())?;
//! cx.attach(chiplet.def()?);
//!
//! let program = cx.compile()?;
//!
//! // Each call's words and its active bit on the call's row
//! let num_vars = rows.trailing_zeros() as usize;
//! let mut tb = TraceBuilder::new(program.column_layout(), num_vars)?;
//!
//! for (row, call) in calls.iter().enumerate() {
//!     request.write(&mut tb, row, call)?;
//!     tb.set_bit(ModmulRequest::columns(&PALLAS_P), row, Bit::ONE)?;
//! }
//!
//! let chiplets = vec![chiplet.trace(&calls)?];
//! let witness: ProgramWitness<Block256> =
//!     ProgramWitness::new(tb.build()).with_chiplets(chiplets);
//! # let _ = (program, witness);
//! # Ok(())
//! # }
//! ```

pub mod air;
pub mod request;

mod bigint;
mod layout;
mod trace;

use alloc::vec;
use alloc::vec::Vec;
use hekate_core::errors::{self, Error};
use hekate_core::trace::{ColumnTrace, ColumnType};
use hekate_math::{Block128, Block256, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram};
use hekate_program::permutation::{BusKind, ChallengeLabel, Service, ServiceSlot};
use hekate_program::{Air, CadenceSegment, FixedShape};
use zeroize::{Zeroize, ZeroizeOnDrop};

use crate::atoms::exp_form::ExpBasis;
use air::{Consts, Plan};
use layout::{Cols, Layout};

type F = Block256;

const X_LABEL: ChallengeLabel = b"kappa_modmul_x";
const Y_LABEL: ChallengeLabel = b"kappa_modmul_y";
const R_LABEL: ChallengeLabel = b"kappa_modmul_r";
const M_LABEL: ChallengeLabel = b"kappa_modmul_m";

const RELATION_BITS: u32 = 127;

const MIN_ROWS: usize = 2;
const MAX_ROWS: usize = 1 << 24;

/// Products modulo public 2048-bit moduli, 22 rows each.
pub const RSA_2048: ModmulParams = ModmulParams {
    name: "ModmulRsa2048",
    bus_id: "modmul_rsa2048",
    words: 64,
    digit_bits: 24,
    limb_digits: 4,
    limbs_per_row: 1,
    degree: 5,
    modulus: Modulus::Public,
};

/// Products modulo public 3072-bit moduli, 48 rows each.
pub const RSA_3072: ModmulParams = ModmulParams {
    name: "ModmulRsa3072",
    bus_id: "modmul_rsa3072",
    words: 96,
    digit_bits: 32,
    limb_digits: 2,
    limbs_per_row: 1,
    degree: 5,
    modulus: Modulus::Public,
};

/// Products modulo public 4096-bit moduli, 43 rows each.
pub const RSA_4096: ModmulParams = ModmulParams {
    name: "ModmulRsa4096",
    bus_id: "modmul_rsa4096",
    words: 128,
    digit_bits: 16,
    limb_digits: 6,
    limbs_per_row: 1,
    degree: 5,
    modulus: Modulus::Public,
};

/// Pallas base field prime, little-endian words.
pub const PALLAS_P_MODULUS: [u32; 8] = [
    0x0000_0001,
    0x992d_30ed,
    0x094c_f91b,
    0x2246_98fc,
    0x0000_0000,
    0x0000_0000,
    0x0000_0000,
    0x4000_0000,
];

/// Pallas scalar field prime, little-endian words.
pub const PALLAS_Q_MODULUS: [u32; 8] = [
    0x0000_0001,
    0x8c46_eb21,
    0x0994_a8dd,
    0x2246_98fc,
    0x0000_0000,
    0x0000_0000,
    0x0000_0000,
    0x4000_0000,
];

/// Products modulo the Pallas base prime, one per row.
pub const PALLAS_P: ModmulParams = ModmulParams {
    name: "ModmulPallasP",
    bus_id: "modmul_pallas_p",
    words: 8,
    digit_bits: 32,
    limb_digits: 2,
    limbs_per_row: 4,
    degree: 9,
    modulus: Modulus::Fixed(&PALLAS_P_MODULUS),
};

/// Products modulo the Pallas scalar prime, one per row.
pub const PALLAS_Q: ModmulParams = ModmulParams {
    name: "ModmulPallasQ",
    bus_id: "modmul_pallas_q",
    words: 8,
    digit_bits: 32,
    limb_digits: 2,
    limbs_per_row: 4,
    degree: 9,
    modulus: Modulus::Fixed(&PALLAS_Q_MODULUS),
};

/// Whole 64-bit products of 32-bit operands, one per row.
/// A proof-of-concept preset for an external study.
pub const PRODUCT_64: ModmulParams = ModmulParams {
    name: "ModmulProduct64",
    bus_id: "modmul_product64",
    words: 1,
    digit_bits: 16,
    limb_digits: 2,
    limbs_per_row: 1,
    degree: 9,
    modulus: Modulus::Unreduced,
};

/// Whole 768-bit products of 384-bit operands, one per row.
/// A proof-of-concept preset for an external study.
pub const PRODUCT_768: ModmulParams = ModmulParams {
    name: "ModmulProduct768",
    bus_id: "modmul_product768",
    words: 12,
    digit_bits: 24,
    limb_digits: 4,
    limbs_per_row: 4,
    degree: 9,
    modulus: Modulus::Unreduced,
};

/// Whole 7,040-bit products of 3,520-bit operands, one per row.
/// A proof-of-concept preset for an external study.
pub const PRODUCT_7040: ModmulParams = ModmulParams {
    name: "ModmulProduct7040",
    bus_id: "modmul_product7040",
    words: 110,
    digit_bits: 24,
    limb_digits: 4,
    limbs_per_row: 37,
    degree: 9,
    modulus: Modulus::Unreduced,
};

/// Source of the modulus one table multiplies under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Modulus {
    /// Constant built into the table's constraints.
    Fixed(&'static [u32]),

    /// Words each call carries on the bus, top bit set.
    Public,

    /// No modulus, the result holding the whole product.
    Unreduced,
}

/// Widths, degree and modulus source of one modmul table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModmulParams {
    /// Table name in the program.
    pub name: &'static str,

    /// Bus the table answers requests on. Its key carries no mode or fixed
    /// modulus, and its endpoints must share mode, words and modulus.
    pub bus_id: &'static str,

    /// Operand width in 32-bit words.
    pub words: usize,

    /// Bits per digit of y, q and r.
    pub digit_bits: usize,

    /// Digits per limb of x and M.
    pub limb_digits: usize,

    /// Limbs each row multiplies, every limb under
    /// fixed moduli and in unreduced tables.
    pub limbs_per_row: usize,

    /// Highest constraint degree, odd, from 5 to 13.
    pub degree: usize,

    /// Fixed constant, per-call public words or none.
    pub modulus: Modulus,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Single,
    Systolic,
}

#[derive(Clone, Debug)]
struct Geometry {
    shape: Shape,
    words: usize,
    digit: usize,
    limb_digits: usize,
    limb: usize,
    limb_words: usize,
    limbs: usize,
    rows_per_call: usize,
    degree: usize,
    reduces: bool,
    modulus: Vec<u32>,
    modulus_limbs: Vec<u128>,
    r_max: Vec<u32>,
    r_words: usize,
    q_words: usize,
    q_bits: usize,
    y_digits: usize,
    q_digits: usize,
    r_digits: usize,
    columns: usize,
    slots: usize,
    carry_bits: usize,
    coord_bits: usize,
}

impl Geometry {
    fn new(params: &ModmulParams) -> errors::Result<Self> {
        if params.words == 0 || params.words > 1024 {
            return Err(invalid("operands take 1 to 1024 words"));
        }

        let width = 32 * params.words;
        let digit = params.digit_bits;
        let limb = params.limb_digits * digit;

        if !(8..=32).contains(&digit) || !digit.is_multiple_of(8) {
            return Err(invalid("digits must be 8, 16, 24 or 32 bits"));
        }

        if params.limb_digits == 0 || !limb.is_multiple_of(32) || limb > 96 {
            return Err(invalid("limbs must be whole words of at most 96 bits"));
        }

        if params.degree < 5 || params.degree > 13 || params.degree.is_multiple_of(2) {
            return Err(invalid("degree must be odd, from 5 to 13"));
        }

        let limbs = width.div_ceil(limb);

        if params.limbs_per_row == 0 || !limbs.is_multiple_of(params.limbs_per_row) {
            return Err(invalid("limbs per row must divide the limb count"));
        }

        let rows_per_call = limbs / params.limbs_per_row;

        let shape = match (rows_per_call, params.modulus) {
            (1, Modulus::Fixed(_) | Modulus::Unreduced) => Shape::Single,
            (2.., Modulus::Public) if params.limbs_per_row == 1 => Shape::Systolic,
            (_, Modulus::Unreduced) => {
                return Err(invalid("unreduced product takes one call per row"));
            }
            _ => {
                return Err(invalid(
                    "fixed modulus takes one call per row, a public one a limb per row",
                ));
            }
        };

        let modulus = match params.modulus {
            Modulus::Fixed(limbs) if limbs.len() == params.words => limbs.to_vec(),
            Modulus::Fixed(_) => {
                return Err(invalid("fixed modulus takes the operand width"));
            }
            Modulus::Public | Modulus::Unreduced => Vec::new(),
        };

        let q_bits = match params.modulus {
            Modulus::Fixed(_) => {
                let modulus_bits = bigint::bit_length(&modulus);

                if modulus_bits < 2 {
                    return Err(invalid("a fixed modulus must be at least 2"));
                }

                2 * width + 1 - modulus_bits
            }
            Modulus::Public => width + 1,
            Modulus::Unreduced => 0,
        };

        let modulus_limbs: Vec<u128> = match params.modulus {
            Modulus::Fixed(_) => (0..limbs)
                .map(|i| bigint::bits(&modulus, limb * i, limb))
                .collect(),
            Modulus::Public | Modulus::Unreduced => Vec::new(),
        };

        let mut r_max = modulus.clone();
        let mut borrow = 1u64;

        for word in r_max.iter_mut() {
            let d = u64::from(*word).wrapping_sub(borrow);

            *word = d as u32;
            borrow = d >> 63;
        }

        let q_words = q_bits.div_ceil(32);
        let r_words = result_words(params);
        let y_digits = width.div_ceil(digit);
        let q_digits = q_bits.div_ceil(digit);
        let r_digits = (32 * r_words).div_ceil(digit);
        let slots = y_digits.max(q_digits);

        let m_limbs = match params.modulus {
            Modulus::Fixed(_) => modulus_limbs
                .iter()
                .rposition(|&limb| limb != 0)
                .map_or(0, |i| i + 1),
            Modulus::Public => limbs,
            Modulus::Unreduced => 0,
        };

        let a_top = params.limb_digits * (limbs - 1) + y_digits - 1;

        let top = match m_limbs {
            0 => a_top,
            _ => a_top.max(params.limb_digits * (m_limbs - 1) + q_digits - 1),
        };

        let columns = top.max(r_digits - 1) + 1;

        let tail = slots.saturating_sub(params.limb_digits);

        if shape == Shape::Systolic && tail < params.limb_digits {
            return Err(invalid(
                "the tail spans fewer columns than one row finalizes",
            ));
        }

        if shape == Shape::Systolic && tail > params.limb_digits * rows_per_call {
            return Err(invalid("the tail outruns the next call's rows"));
        }

        let mut geometry = Self {
            shape,
            words: params.words,
            digit,
            limb_digits: params.limb_digits,
            limb,
            limb_words: limb / 32,
            limbs,
            rows_per_call,
            degree: params.degree,
            reduces: params.modulus != Modulus::Unreduced,
            modulus,
            modulus_limbs,
            r_max,
            r_words,
            q_words,
            q_bits,
            y_digits,
            q_digits,
            r_digits,
            columns,
            slots,
            carry_bits: 0,
            coord_bits: 1 << digit.trailing_zeros().min(5),
        };

        geometry.carry_bits = geometry.bound_carries()?;

        Ok(geometry)
    }

    fn width(&self) -> usize {
        32 * self.words
    }

    fn present(total: usize, piece: usize, index: usize) -> usize {
        total.saturating_sub(piece * index).min(piece)
    }

    fn y_digit_bits(&self, j: usize) -> usize {
        Self::present(self.width(), self.digit, j)
    }

    fn q_digit_bits(&self, j: usize) -> usize {
        Self::present(self.q_bits, self.digit, j)
    }

    fn r_digit_bits(&self, k: usize) -> usize {
        Self::present(32 * self.r_words, self.digit, k)
    }

    fn limb_bits(&self, i: usize) -> usize {
        Self::present(self.width(), self.limb, i)
    }

    fn modulus_limb_max(&self, i: usize) -> u128 {
        match self.modulus_limbs.get(i) {
            Some(&limb) => limb,
            None if self.reduces && self.modulus.is_empty() => mask(self.limb_bits(i)),
            None => 0,
        }
    }

    fn bound_carries(&self) -> errors::Result<usize> {
        let overflow = || invalid("column bound overflows 128 bits");

        let mut sides = Vec::with_capacity(self.columns);
        let mut carry = 0u128;

        for k in 0..self.columns {
            let mut a = 0u128;
            let mut b = mask(self.r_digit_bits(k));

            for i in 0..self.limbs {
                let Some(j) = k.checked_sub(self.limb_digits * i) else {
                    break;
                };

                if j < self.y_digits {
                    let term = mask(self.limb_bits(i))
                        .checked_mul(mask(self.y_digit_bits(j)))
                        .ok_or_else(overflow)?;

                    a = a.checked_add(term).ok_or_else(overflow)?;
                }

                if j < self.q_digits {
                    let term = self
                        .modulus_limb_max(i)
                        .checked_mul(mask(self.q_digit_bits(j)))
                        .ok_or_else(overflow)?;

                    b = b.checked_add(term).ok_or_else(overflow)?;
                }
            }

            let side = a.max(b);
            let value = side.checked_add(carry).ok_or_else(overflow)?;

            carry = carry.max(value >> self.digit);
            sides.push(side);
        }

        let carry_bits = (u128::BITS - carry.leading_zeros()) as usize + 1;

        if carry_bits + self.digit > RELATION_BITS as usize {
            return Err(invalid("carry bias outruns the exponent table"));
        }

        let reach = (1u128 << (carry_bits - 1))
            .checked_mul((1u128 << self.digit) + 1)
            .ok_or_else(overflow)?;

        for side in sides {
            let bound = side.checked_add(reach).ok_or_else(overflow)?;

            if bound >> RELATION_BITS != 0 {
                return Err(invalid(
                    "column relation can reach 2^127 for an admitted witness",
                ));
            }
        }

        Ok(carry_bits)
    }

    fn coord_type(&self) -> ColumnType {
        match self.coord_bits {
            8 => ColumnType::B8,
            16 => ColumnType::B16,
            _ => ColumnType::B32,
        }
    }

    fn coords(&self) -> usize {
        128 / self.coord_bits
    }

    fn usable_calls(&self, rows: usize) -> usize {
        let whole = rows / self.rows_per_call;

        match rows % self.rows_per_call {
            0 => whole,
            _ => whole.saturating_sub(1),
        }
    }
}

/// Table proving modular or whole products, with the
/// plan its constraints, trace and prover kernel share.
pub struct ModmulChiplet {
    params: ModmulParams,
    geometry: Geometry,
    program: CircuitProgram<F>,
    layout: Layout,
    plan: Plan,
    calls: usize,
    num_rows: usize,
}

impl ModmulChiplet {
    /// Builds the table that serves `calls` products in the fewest rows.
    pub fn new(params: ModmulParams, calls: usize) -> errors::Result<Self> {
        let geometry = Geometry::new(&params)?;
        let num_rows = table_rows(&geometry, calls)?;
        let basis = ExpBasis::<Block128>::new()?;
        let consts = Consts::new(&basis, &geometry);

        let mut cx = Circuit::<F>::new(params.name, num_rows)?;

        let (layout, plan) = {
            let mut decl = layout::Decl::new(&mut cx);

            let cols = layout::declare(&mut decl, &geometry);
            let plan = air::plan(&mut decl, &geometry, &cols, &consts);

            (decl.finish(cols), plan)
        };

        fix_selectors(&mut cx, &geometry, &layout.cols, calls, num_rows);

        let values: Vec<usize> = layout.bus_values().iter().map(|c| c.index()).collect();
        let spec = service(&params).respond(&values, layout.emit().col.index())?;

        cx.bus(params.bus_id, spec);

        air::emit(cx.cs(), &plan);

        let program = cx.compile()?;

        if program.column_layout() != layout.physical.as_slice() {
            return Err(Error::Protocol {
                protocol: "modmul_chiplet",
                message: "physical layout diverged from the circuit declaration",
            });
        }

        Ok(Self {
            params,
            geometry,
            program,
            layout,
            plan,
            calls,
            num_rows,
        })
    }

    /// Reads the parameters the table was built from.
    pub fn params(&self) -> &ModmulParams {
        &self.params
    }

    /// Counts the products the table serves.
    pub fn calls(&self) -> usize {
        self.calls
    }

    /// Counts the rows the table commits.
    pub fn num_rows(&self) -> usize {
        self.num_rows
    }

    /// Counts the rows one product spans.
    pub fn rows_per_call(&self) -> usize {
        self.geometry.rows_per_call
    }

    /// Reads the plan the constraints, trace and kernel share.
    pub fn plan(&self) -> &Plan {
        &self.plan
    }

    /// Reads the table's compiled program.
    pub fn program(&self) -> &CircuitProgram<F> {
        &self.program
    }

    /// Snapshots the table for hosts to attach.
    pub fn def(&self) -> errors::Result<ChipletDef<F>> {
        ChipletDef::from_air(&self.program)
    }

    /// Lists the table's physical column types.
    pub fn column_layout(&self) -> &[ColumnType] {
        &self.layout.physical
    }

    /// Finds the physical column of the emit selector.
    pub fn emit_column(&self) -> usize {
        self.layout.emit().phys
    }

    /// Finds the row on which product `index` meets the bus.
    pub fn emit_row(&self, index: usize) -> usize {
        index * self.geometry.rows_per_call
    }

    /// Finds the physical column of result word `word` on emit rows.
    pub fn result_column(&self, word: usize) -> usize {
        self.layout.result_column(word)
    }

    /// Traces `calls` into the table, in bus order.
    pub fn trace(&self, calls: &[ModmulCall]) -> errors::Result<ColumnTrace> {
        trace::generate(self, calls)
    }
}

/// One product `x · y mod M` with its quotient, or the
/// whole `x · y` in unreduced tables, wiped on drop.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct ModmulCall {
    #[zeroize(skip)]
    params: ModmulParams,
    x: Vec<u32>,
    y: Vec<u32>,
    modulus: Vec<u32>,
    q: Vec<u32>,
    r: Vec<u32>,
}

impl ModmulCall {
    /// Computes `x · y mod modulus` and its quotient, branch-free, or
    /// the whole `x · y` in unreduced tables, where `modulus` is empty.
    pub fn new(
        params: &ModmulParams,
        x: &[u32],
        y: &[u32],
        modulus: &[u32],
    ) -> errors::Result<Self> {
        let words = params.words;

        let modulus_words = match params.modulus {
            Modulus::Unreduced if !modulus.is_empty() => {
                return Err(invalid("unreduced product takes no modulus"));
            }
            Modulus::Unreduced => 0,
            Modulus::Fixed(_) | Modulus::Public => words,
        };

        if x.len() != words || y.len() != words || modulus.len() != modulus_words {
            return Err(invalid("operands and modulus take the table's width"));
        }

        let modulus_bits = bigint::bit_length(modulus);

        let public = match params.modulus {
            Modulus::Fixed(fixed) if fixed != modulus => {
                return Err(invalid("fixed table proves its own modulus only"));
            }
            Modulus::Fixed(_) | Modulus::Unreduced => Vec::new(),
            Modulus::Public if modulus_bits != 32 * words => {
                return Err(invalid("public modulus needs its top bit set"));
            }
            Modulus::Public => modulus.to_vec(),
        };

        let mut product = vec![0u32; 2 * words];

        bigint::mul(x, y, &mut product);

        let (q, r) = match params.modulus {
            Modulus::Unreduced => (Vec::new(), product),
            Modulus::Fixed(_) | Modulus::Public => {
                let mut q = vec![0u32; quotient_words(words, modulus_bits)];
                let mut acc = vec![0u32; words + 1];

                let divided = bigint::divrem(&product, modulus, &mut q, &mut acc);

                product.zeroize();

                if let Err(error) = divided {
                    q.zeroize();
                    acc.zeroize();

                    return Err(error);
                }

                acc.truncate(words);

                (q, acc)
            }
        };

        Ok(Self {
            params: *params,
            x: x.to_vec(),
            y: y.to_vec(),
            modulus: public,
            q,
            r,
        })
    }

    /// Reads the left operand.
    pub fn x(&self) -> &[u32] {
        &self.x
    }

    /// Reads the right operand.
    pub fn y(&self) -> &[u32] {
        &self.y
    }

    /// Reads the modulus, empty in unreduced tables.
    pub fn modulus(&self) -> &[u32] {
        match self.params.modulus {
            Modulus::Fixed(fixed) => fixed,
            Modulus::Public | Modulus::Unreduced => &self.modulus,
        }
    }

    /// Reads `x · y mod M`, or the whole `x · y` in unreduced tables.
    pub fn result(&self) -> &[u32] {
        &self.r
    }
}

/// Builds the bus schema hosts request products of `params` on.
pub fn service(params: &ModmulParams) -> Service {
    let groups = [
        (X_LABEL, params.words),
        (Y_LABEL, params.words),
        (R_LABEL, result_words(params)),
        (M_LABEL, public_words(params)),
    ];

    let mut slots = Vec::with_capacity(groups.iter().map(|&(_, words)| words).sum::<usize>() + 1);
    for (label, words) in groups {
        slots.extend(core::iter::repeat_n(ServiceSlot::Value(label), words));
    }

    slots.push(ServiceSlot::EmitRank);

    Service {
        bus_id: params.bus_id,
        kind: BusKind::Permutation,
        slots,
    }
}

fn result_words(params: &ModmulParams) -> usize {
    match params.modulus {
        Modulus::Unreduced => 2 * params.words,
        Modulus::Fixed(_) | Modulus::Public => params.words,
    }
}

fn public_words(params: &ModmulParams) -> usize {
    match params.modulus {
        Modulus::Public => params.words,
        Modulus::Fixed(_) | Modulus::Unreduced => 0,
    }
}

fn quotient_words(words: usize, modulus_bits: usize) -> usize {
    (64 * words + 1 - modulus_bits).div_ceil(32)
}

fn table_rows(geometry: &Geometry, calls: usize) -> errors::Result<usize> {
    if calls == 0 {
        return Err(invalid("a table serves at least one call"));
    }

    let mut rows = geometry.rows_per_call.next_power_of_two().max(MIN_ROWS);
    while geometry.usable_calls(rows) < calls {
        rows *= 2;

        if rows > MAX_ROWS {
            return Err(invalid("the calls need more than 2^24 rows"));
        }
    }

    Ok(rows)
}

fn fix_selectors(cx: &mut Circuit<F>, geometry: &Geometry, cols: &Cols, calls: usize, rows: usize) {
    match cols {
        Cols::Single(c) => {
            cx.fix(
                c.emit.col,
                FixedShape::Cadence {
                    stride: 1,
                    count: calls,
                    origin: 0,
                    values: vec![F::ONE],
                },
            );
        }
        Cols::Systolic(c) => {
            let per_call = geometry.rows_per_call;
            let whole = rows / per_call;
            let partial = rows % per_call;

            let closing = |len: usize| {
                let mut values = vec![F::ZERO; len];
                values[len - 1] = F::ONE;

                values
            };

            let opening = |len: usize| {
                let mut values = vec![F::ZERO; len];
                values[0] = F::ONE;

                values
            };

            let last = match partial {
                0 => FixedShape::Cadence {
                    stride: per_call,
                    count: whole,
                    origin: 0,
                    values: closing(per_call),
                },
                _ => FixedShape::Segments(vec![
                    CadenceSegment {
                        stride: per_call,
                        count: whole,
                        origin: 0,
                        values: closing(per_call),
                    },
                    CadenceSegment {
                        stride: partial,
                        count: 1,
                        origin: whole * per_call,
                        values: closing(partial),
                    },
                ]),
            };

            let idle = match partial {
                0 => FixedShape::Cadence {
                    stride: per_call,
                    count: whole - calls,
                    origin: calls * per_call,
                    values: opening(per_call),
                },
                _ => FixedShape::Segments(vec![
                    CadenceSegment {
                        stride: per_call,
                        count: whole - calls,
                        origin: calls * per_call,
                        values: opening(per_call),
                    },
                    CadenceSegment {
                        stride: partial,
                        count: 1,
                        origin: whole * per_call,
                        values: opening(partial),
                    },
                ]),
            };

            cx.fix(c.last.col, last);
            cx.fix(
                c.emit.col,
                FixedShape::Cadence {
                    stride: per_call,
                    count: calls,
                    origin: 0,
                    values: opening(per_call),
                },
            );
            cx.fix(c.idle.col, idle);
        }
    }
}

fn mask(bits: usize) -> u128 {
    match bits {
        0 => 0,
        128.. => u128::MAX,
        _ => (1u128 << bits) - 1,
    }
}

fn invalid(message: &'static str) -> Error {
    Error::Protocol {
        protocol: "modmul_chiplet",
        message,
    }
}
