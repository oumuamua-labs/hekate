// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Trace mutation fuzzer for Hekate, the Rust zero-knowledge proof engine.
//!
//! An honest trace passes even when a constraint is missing, and a test that
//! only proves honest traces never notices. Scribble tampers with the trace
//! and runs `hekate_sdk::preflight` on each changed copy. A copy that still
//! passes is one that a cheating prover could use as well.
//!
//! [`assert_all_caught`] fails the test if one of its random tampers passes.
//! [`escaped_bit_flips`] flips each bit in turn and lists the flips that pass.
//! [`check_single_mutation`] tries one tamper that you choose.
//!
//! - [Preflight: tests that tamper on purpose][tests]
//!
//! [tests]: https://oumuamua.dev/hekate/docs/basics/preflight#keep-it-in-your-tests

#![forbid(unsafe_code)]

pub mod apply;
pub mod check;
pub mod config;
pub mod mutation;
pub mod prelude;
pub mod strategy;
pub mod sweep;
pub mod target;

pub use prelude::*;
