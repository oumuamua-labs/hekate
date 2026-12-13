// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Known answers `formal/tools/Cross.lean` holds the Lean model to:
//! each case's program and traces, breaks with the verdicts of
//! preflight and of the verifier on each break's proof in three
//! configs, and the verifier's transcript of each honest proof.

mod buses;
mod keccak;
mod plain;
mod record;
mod rules;

#[test]
fn rules() {
    record::check(rules::case().unwrap());
}

#[test]
fn buses() {
    record::check(buses::case().unwrap());
}

#[test]
fn keccak() {
    record::check(keccak::case().unwrap());
}

#[test]
fn plain() {
    record::check(plain::case().unwrap());
}

#[test]
fn data() {
    record::check_data(&[
        rules::case().unwrap().name,
        buses::case().unwrap().name,
        keccak::case().unwrap().name,
        plain::case().unwrap().name,
    ]);
}
