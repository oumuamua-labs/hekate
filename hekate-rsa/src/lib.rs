// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! RSA PKCS#1 v1.5 signature verification for Hekate,
//! the Rust zero-knowledge proof engine.
//!
//! [`RsaVerifier`] builds the tables proving that `s^e mod N` equals the
//! RFC 8017 §9.2 encoding of each requested SHA-256 digest, under 2048,
//! 3072 and 4096-bit moduli. Hosts request any number of checks over its
//! bus with the modulus and digest words, and signatures stay in the
//! witness. [`encode_sha256`] computes that encoding natively.
//!
//! - [RSA-2048 PKCS#1 v1.5 Verification][rsa]: what the proof
//!   states and how the tables split the work
//!
//! [rsa]: https://oumuamua.dev/primitives/signatures/rsa

#![cfg_attr(not(feature = "std"), no_std)]

extern crate alloc;

pub mod pkcs1;
pub mod verifier;

pub use pkcs1::{DIGEST_INFO_SHA256, DIGEST_WORDS, encode_sha256};
pub use verifier::{RsaInput, RsaParams, RsaVerifier};
