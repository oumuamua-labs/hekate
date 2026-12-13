// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! Input is one byte picking the config, then proof bytes for
//! `deserialize_proof` and the verifier. Any panic is a finding.

#![no_main]

use std::sync::LazyLock;

use hekate_fuzz::{Case, F, cases};
use hekate_sdk::deserialize_proof;
use libfuzzer_sys::fuzz_target;

static CASES: LazyLock<Vec<Case>> =
    LazyLock::new(|| cases().expect("fuzz statement compiles and prepares"));

fuzz_target!(|data: &[u8]| {
    let Some((&pick, bytes)) = data.split_first() else {
        return;
    };

    let case = &CASES[usize::from(pick) % CASES.len()];

    if let Ok(proof) = deserialize_proof::<F>(bytes) {
        let _ = case.verify(&proof);
    }
});
