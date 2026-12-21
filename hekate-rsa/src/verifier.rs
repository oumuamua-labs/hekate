// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Checks of RSA PKCS#1 v1.5 signatures over SHA-256 digests, proved by
//! two tables the host attaches. The driver raises each signature to the
//! public exponent by square-and-multiply through the modmul table and
//! compares the result with the digest's encoding. Hosts request each
//! check with the modulus and digest words, and the signature stays secret.
//!
//! # Examples
//!
//! ```
//! use hekate_core::trace::{ColumnType, TraceBuilder};
//! use hekate_math::{Bit, Block32, Block256, TowerField};
//! use hekate_program::circuit::{Circuit, Col};
//! use hekate_program::{Air, FixedShape, ProgramInstance, ProgramWitness};
//! use hekate_rsa::verifier::{self, RSA_2048};
//! use hekate_rsa::{DIGEST_WORDS, RsaInput, RsaVerifier};
//! use hekate_sha2::sha256_words;
//!
//! # const N: [u32; 64] = [
//! #     0x3a4cd3af, 0x66d45f4b, 0x3f3be64e, 0xb2e418a0,
//! #     0x742ea128, 0x27e345b9, 0xb108f0a3, 0xa6f8429a,
//! #     0xc72689b4, 0x4f8f7e38, 0xce80a527, 0x87411f36,
//! #     0xcd98948c, 0x519ea53b, 0x22687894, 0x0d4d92f2,
//! #     0xf08075d6, 0xcaf97b9b, 0xdce5fffe, 0x4acd311e,
//! #     0x99604ca5, 0xf033bd1e, 0x7bd5b173, 0x62685cef,
//! #     0x7a14f624, 0x8124d7ad, 0xd86c706c, 0x3c5cf329,
//! #     0x0326fe04, 0xa25d9739, 0xb32f3618, 0x62616eef,
//! #     0x0be6d55d, 0x798e6118, 0x7c955161, 0x96e68b02,
//! #     0x9c992aa1, 0xe26db0b1, 0xabcb78c9, 0x8902c9c6,
//! #     0xc69ebade, 0x34836040, 0xb993f3f6, 0x61c9132d,
//! #     0x36f6db51, 0x513061eb, 0xd14ee03a, 0x730ec5b8,
//! #     0x2416eb11, 0x6103a696, 0xf50eccc4, 0x52d8f47f,
//! #     0xbd54d737, 0x8933ec2a, 0x052eeb80, 0x86caea5c,
//! #     0x042752d0, 0x75c552d8, 0x5646de60, 0xf0c63af4,
//! #     0xde43815a, 0x4823c34e, 0x7e65c266, 0xd116244d,
//! # ];
//! # const S: [u32; 64] = [
//! #     0x7897deff, 0x54c0389d, 0x6369e349, 0x1d7ff0df,
//! #     0x41b31683, 0x993e97c4, 0x5fe7fabc, 0x2ae01b48,
//! #     0xbcce59d5, 0xe7e1adcb, 0xd5bd2f3a, 0xf1b9a348,
//! #     0xd4919224, 0xe507d801, 0x60fcca30, 0x459ba412,
//! #     0x206c7dcd, 0xae3fb65d, 0x607ae10d, 0x0ef5293c,
//! #     0x1b9f6745, 0x3a114648, 0x671f96db, 0xb341eab5,
//! #     0x98cd1f12, 0x8960b317, 0x0c67d850, 0x0dfc05c8,
//! #     0x531c86be, 0xe8ccea73, 0xff2f2e3a, 0x5aef901c,
//! #     0xd99089a1, 0xd2ffe09c, 0x78aaf7aa, 0x40a51646,
//! #     0x9cd6c6e1, 0x5a8cd9a3, 0xc2b15955, 0xcbb79a47,
//! #     0x1837ca53, 0xaf04db30, 0xf580b968, 0xfc839ed3,
//! #     0x3061abc2, 0x84475224, 0x7218c6fb, 0x1fabca0e,
//! #     0x58467859, 0x726b3d7f, 0xc33b246f, 0xc660be0d,
//! #     0x230dd49c, 0x25e755a6, 0xca114abf, 0x5cdc2d7e,
//! #     0x0e97d198, 0x77101fcc, 0xcf5a2b1f, 0x53e60c09,
//! #     0x5e0682b7, 0x1ed8bd9b, 0x6c7f6532, 0x9f1e9450,
//! # ];
//! # fn main() -> hekate_core::errors::Result<()> {
//! // RSA-2048 key N with e = 65537, its signature S over bytes 0 to 199
//! let message: Vec<u8> = (0..200).collect();
//! let digest = sha256_words(&message);
//!
//! let input = RsaInput {
//!     modulus: &N,
//!     signature: &S,
//!     digest: &digest,
//! };
//!
//! let rsa = RsaVerifier::new(RSA_2048, 65537, 1)?;
//!
//! // Host table requesting one check and publishing its modulus and digest
//! let mut cx = Circuit::<Block256>::new("Host", 2)?;
//!
//! let modulus = cx.columns(RSA_2048.modmul.words, ColumnType::B32);
//! let words = cx.columns(DIGEST_WORDS, ColumnType::B32);
//! let active = cx.column(ColumnType::Bit);
//!
//! cx.fix(
//!     active,
//!     FixedShape::Cadence {
//!         stride: 1,
//!         count: 1,
//!         origin: 0,
//!         values: vec![Block256::ONE],
//!     },
//! );
//!
//! let values: Vec<Col> = modulus.iter().chain(words.iter()).collect();
//!
//! cx.call(&verifier::service(&RSA_2048), &values, active)?;
//!
//! for &col in &values {
//!     cx.publish(col, 0);
//! }
//!
//! // The idle row's words are pinned to zero
//! let cs = cx.cs();
//! let idle = cs.one() + cs.col(active.index());
//!
//! for &col in &values {
//!     cs.assert_zero_when(idle, cs.col(col.index()));
//! }
//!
//! // Both tables join under one namespace, the request bus kept outside it
//! cx.attach_namespaced("rsa", rsa.defs()?, &[RSA_2048.bus_id])?;
//!
//! let program = cx.compile()?;
//!
//! let public: Vec<Block256> = N
//!     .iter()
//!     .chain(&digest)
//!     .map(|&word| Block256::from(u128::from(word)))
//!     .collect();
//!
//! let instance = ProgramInstance::new(2, public);
//!
//! // Host words on row 0, then the tables' traces in `defs` order
//! let mut tb = TraceBuilder::new(program.column_layout(), 1)?;
//!
//! for (col, &word) in values.iter().zip(N.iter().chain(&digest)) {
//!     tb.set_b32(col.index(), 0, Block32::from(word))?;
//! }
//!
//! tb.set_bit(active.index(), 0, Bit::ONE)?;
//!
//! let witness: ProgramWitness<Block256> =
//!     ProgramWitness::new(tb.build()).with_chiplets(rsa.trace(&[input])?);
//! # let _ = (program, instance, witness);
//! # Ok(())
//! # }
//! ```

use alloc::vec;
use alloc::vec::Vec;
use hekate_core::errors::{self, Error};
use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder};
use hekate_gadgets::chiplets::modmul::request::ModmulRequest;
use hekate_gadgets::chiplets::modmul::{self, ModmulCall, ModmulChiplet, ModmulParams};
use hekate_math::{Bit, Block32, Block256, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram, Col, ColRange};
use hekate_program::constraint::builder::ConstraintSystem;
use hekate_program::permutation::{BusKind, ChallengeLabel, Service, ServiceSlot};
use hekate_program::{Air, FixedShape};

use crate::pkcs1::{DIGEST_WORDS, digest_word_of_limb, encode_sha256};

type F = Block256;

const MODULUS_LABEL: ChallengeLabel = b"kappa_rsa_modulus";
const DIGEST_LABEL: ChallengeLabel = b"kappa_rsa_digest";

/// Signatures under 2048-bit moduli.
pub const RSA_2048: RsaParams = RsaParams {
    name: "Rsa2048",
    bus_id: "rsa2048",
    modmul: modmul::RSA_2048,
};

/// Signatures under 3072-bit moduli.
pub const RSA_3072: RsaParams = RsaParams {
    name: "Rsa3072",
    bus_id: "rsa3072",
    modmul: modmul::RSA_3072,
};

/// Signatures under 4096-bit moduli.
pub const RSA_4096: RsaParams = RsaParams {
    name: "Rsa4096",
    bus_id: "rsa4096",
    modmul: modmul::RSA_4096,
};

/// Names, bus and modmul table of one RSA width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RsaParams {
    /// Driver table name in the program.
    pub name: &'static str,

    /// Bus the verifier answers requests on.
    pub bus_id: &'static str,

    /// Modmul table the driver multiplies through.
    pub modmul: ModmulParams,
}

/// One signature with the modulus and digest it is checked against.
#[derive(Clone, Copy)]
pub struct RsaInput<'a> {
    /// Modulus words, little-endian, top bit set.
    pub modulus: &'a [u32],

    /// Signature words, little-endian.
    pub signature: &'a [u32],

    /// SHA-256 digest, big-endian words from `H[0]`.
    pub digest: &'a [u32; DIGEST_WORDS],
}

/// Tables proving `s^e mod N` equals the PKCS#1 v1.5 encoding
/// of each requested digest, under one public exponent `e`.
pub struct RsaVerifier {
    params: RsaParams,
    multiplies: Vec<bool>,
    signatures: usize,
    rows: usize,
    driver: CircuitProgram<F>,
    cols: DriverCols,
    modmul: ModmulChiplet,
}

impl RsaVerifier {
    /// Builds the tables for `signatures` checks, each raising its
    /// signature to `exponent`, which must be odd and at least 3.
    pub fn new(params: RsaParams, exponent: u64, signatures: usize) -> errors::Result<Self> {
        if exponent < 3 || exponent.is_multiple_of(2) {
            return Err(invalid("exponent must be odd and at least 3"));
        }

        if signatures == 0 {
            return Err(invalid("a verifier checks at least one signature"));
        }

        let multiplies = schedule(exponent);
        let calls = signatures
            .checked_mul(multiplies.len())
            .ok_or(invalid("too many signatures for one table"))?;

        let rows = calls.next_power_of_two().max(2);
        let modmul = ModmulChiplet::new(params.modmul, calls)?;

        let mut cx = Circuit::<F>::new(params.name, rows)?;

        let cols = DriverCols::declare(&mut cx, &params.modmul)?;

        cols.fix(&mut cx, &multiplies, signatures);
        cols.request.connect(&mut cx, cols.active)?;

        let values: Vec<usize> = cols
            .modulus
            .iter()
            .chain(cols.digest.iter())
            .map(|c| c.index())
            .collect();

        let spec = service(&params).respond(&values, cols.first.index())?;

        cx.bus(params.bus_id, spec);

        let mut encoding = vec![0u32; params.modmul.words];
        encode_sha256(&[0; DIGEST_WORDS], &mut encoding)?;

        cols.constrain(cx.cs(), &encoding);

        let driver = cx.compile()?;

        if driver.column_layout() != layout(&params.modmul).as_slice() {
            return Err(invalid(
                "driver layout diverged from the circuit declaration",
            ));
        }

        Ok(Self {
            params,
            multiplies,
            signatures,
            rows,
            driver,
            cols,
            modmul,
        })
    }

    /// Reads the parameters the tables were built from.
    pub fn params(&self) -> &RsaParams {
        &self.params
    }

    /// Snapshots the driver and modmul tables
    /// in the order `trace` returns their traces.
    pub fn defs(&self) -> errors::Result<Vec<ChipletDef<F>>> {
        Ok(vec![
            ChipletDef::from_air(&self.driver)?,
            self.modmul.def()?,
        ])
    }

    /// Traces both tables for one input per check, in request order,
    /// failing signatures included, which the proof then rejects.
    pub fn trace(&self, inputs: &[RsaInput<'_>]) -> errors::Result<Vec<ColumnTrace>> {
        if inputs.len() != self.signatures {
            return Err(invalid("one input per signature"));
        }

        let params = &self.params.modmul;
        let steps = self.multiplies.len();
        let cols = &self.cols;

        let num_vars = self.rows.trailing_zeros() as usize;

        let mut tb = TraceBuilder::new_secret(self.driver.column_layout(), num_vars)?;
        let mut calls: Vec<ModmulCall> = Vec::with_capacity(inputs.len() * steps);

        for (c, input) in inputs.iter().enumerate() {
            for (t, &multiplies) in self.multiplies.iter().enumerate() {
                let call = match calls.last() {
                    Some(previous) if t > 0 => {
                        let x = previous.result();
                        let y = match multiplies {
                            true => input.signature,
                            false => x,
                        };

                        ModmulCall::new(params, x, y, input.modulus)?
                    }
                    _ => ModmulCall::new(params, input.signature, input.signature, input.modulus)?,
                };

                let row = c * steps + t;

                cols.request.write(&mut tb, row, &call)?;

                if t == 0 {
                    let top = Block32::from(input.modulus[params.words - 1]);
                    tb.set_b32(cols.inverse.index(), row, top.invert())?;
                }

                for (col, &word) in cols.signature.iter().zip(input.signature) {
                    tb.set_b32(col.index(), row, Block32::from(word))?;
                }

                for (col, &word) in cols.digest.iter().zip(input.digest) {
                    tb.set_b32(col.index(), row, Block32::from(word))?;
                }

                let flags = [
                    (cols.first, t == 0),
                    (cols.last, t + 1 == steps),
                    (
                        cols.multiplies_next,
                        self.multiplies.get(t + 1) == Some(&true),
                    ),
                    (cols.active, true),
                ];

                for (col, set) in flags {
                    if set {
                        tb.set_bit(col.index(), row, Bit::ONE)?;
                    }
                }

                calls.push(call);
            }
        }

        let modmul = self.modmul.trace(&calls)?;

        Ok(vec![tb.build(), modmul])
    }
}

/// Columns of the driver table, its modmul request first.
struct DriverCols {
    request: ModmulRequest,
    modulus: ColRange,
    signature: ColRange,
    digest: ColRange,
    first: Col,
    last: Col,
    multiplies_next: Col,
    active: Col,
    inverse: Col,
}

impl DriverCols {
    /// Declares the driver's columns on `cx`.
    fn declare(cx: &mut Circuit<F>, params: &ModmulParams) -> errors::Result<Self> {
        let request = ModmulRequest::declare(cx, params, 0);

        let Some(modulus) = request.modulus else {
            return Err(invalid("RSA requests carry the modulus on the bus"));
        };

        let signature = cx.columns(params.words, ColumnType::B32);
        let digest = cx.columns(DIGEST_WORDS, ColumnType::B32);

        let first = cx.column(ColumnType::Bit);
        let last = cx.column(ColumnType::Bit);
        let multiplies_next = cx.column(ColumnType::Bit);
        let active = cx.column(ColumnType::Bit);
        let inverse = cx.column(ColumnType::B32);

        Ok(Self {
            request,
            modulus,
            signature,
            digest,
            first,
            last,
            multiplies_next,
            active,
            inverse,
        })
    }

    /// Pins the selectors to the call schedule of every check.
    fn fix(&self, cx: &mut Circuit<F>, multiplies: &[bool], signatures: usize) {
        let steps = multiplies.len();

        let next = |t: usize| multiplies.get(t + 1) == Some(&true);

        cx.fix(self.first, per_check(steps, signatures, |t| t == 0));
        cx.fix(self.last, per_check(steps, signatures, |t| t + 1 == steps));
        cx.fix(self.multiplies_next, per_check(steps, signatures, next));
        cx.fix(self.active, per_check(steps, signatures, |_| true));
    }

    /// Chains each check's calls from `s` to the encoding of its digest.
    fn constrain(&self, cs: &ConstraintSystem<F>, encoding: &[u32]) {
        let col = |c: Col| cs.col(c.index());
        let next = |c: Col| cs.next(c.index());

        let request = &self.request;

        let first = col(self.first);
        let last = col(self.last);
        let chain = col(self.active) + last;
        let multiplies = col(self.multiplies_next);

        let top = col(self.modulus.at(self.modulus.len() - 1));
        let inverse = col(self.inverse);

        cs.constrain_named("modulus_nonzero", first * (top * inverse + cs.one()));
        cs.assert_zero_when(first + cs.one(), inverse);

        let idle = col(self.active) + cs.one();

        for word in self.signature.iter().chain(self.digest.iter()) {
            cs.assert_zero_when(idle, col(word));
        }

        for (j, &constant) in encoding.iter().enumerate() {
            let s = col(self.signature.at(j));
            let r = col(request.result.at(j));

            cs.assert_zero_when(first, col(request.x.at(j)) + s);
            cs.assert_zero_when(first, col(request.y.at(j)) + s);

            cs.assert_zero_when(chain, next(request.x.at(j)) + r);
            cs.assert_zero_when(chain, next(request.y.at(j)) + r + multiplies * (s + r));
            cs.assert_zero_when(chain, next(self.signature.at(j)) + s);
            cs.assert_zero_when(chain, next(self.modulus.at(j)) + col(self.modulus.at(j)));

            let encoded = match j < DIGEST_WORDS {
                true => col(self.digest.at(digest_word_of_limb(j))),
                false => cs.constant(F::from(u128::from(constant))),
            };

            cs.constrain_named("pkcs1_encoding", last * (r + encoded));
        }

        for k in 0..DIGEST_WORDS {
            let word = self.digest.at(k);
            cs.assert_zero_when(chain, next(word) + col(word));
        }
    }
}

/// Builds the bus schema hosts request checks on, each call
/// carrying the modulus words and then the digest words.
pub fn service(params: &RsaParams) -> Service {
    let words = params.modmul.words;
    let mut slots = Vec::with_capacity(words + DIGEST_WORDS + 1);

    slots.extend(core::iter::repeat_n(
        ServiceSlot::Value(MODULUS_LABEL),
        words,
    ));
    slots.extend(core::iter::repeat_n(
        ServiceSlot::Value(DIGEST_LABEL),
        DIGEST_WORDS,
    ));
    slots.push(ServiceSlot::EmitRank);

    Service {
        bus_id: params.bus_id,
        kind: BusKind::Permutation,
        slots,
    }
}

/// Lists the driver's physical column types.
fn layout(params: &ModmulParams) -> Vec<ColumnType> {
    let mut layout = ModmulRequest::layout(params);

    layout.extend(core::iter::repeat_n(
        ColumnType::B32,
        params.words + DIGEST_WORDS,
    ));
    layout.extend([ColumnType::Bit; 4]);
    layout.push(ColumnType::B32);

    layout
}

/// Builds the selector `set` marks on the calls of every check.
fn per_check(steps: usize, signatures: usize, set: impl Fn(usize) -> bool) -> FixedShape<F> {
    FixedShape::Cadence {
        stride: steps,
        count: signatures,
        origin: 0,
        values: (0..steps).map(|t| F::from(u128::from(set(t)))).collect(),
    }
}

/// Lists the calls of square-and-multiply over `exponent`,
/// true where a call multiplies by the signature.
fn schedule(exponent: u64) -> Vec<bool> {
    let top = u64::BITS - 1 - exponent.leading_zeros();

    let mut multiplies = Vec::with_capacity(2 * top as usize);
    for bit in (0..top).rev() {
        multiplies.push(false);

        if (exponent >> bit) & 1 == 1 {
            multiplies.push(true);
        }
    }

    multiplies
}

fn invalid(message: &'static str) -> Error {
    Error::Protocol {
        protocol: "rsa_verifier",
        message,
    }
}
