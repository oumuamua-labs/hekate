// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use std::error::Error;
use std::fs;
use std::path::Path;

use hekate_fuzz::{LABEL, cases, witness};
use hekate_prover_sys::prove;
use hekate_sdk::{preflight, serialize_proof_bytes};

/// Arbitrary blinding seed, which the cdylib mixes with fresh OS bytes.
const BLINDING: [u8; 32] = [0x5A; 32];

fn main() -> Result<(), Box<dyn Error>> {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("corpus")
        .join("verify");

    let witness = witness()?;

    fs::create_dir_all(&corpus)?;

    for (pick, case) in cases()?.iter().enumerate() {
        let report = preflight(&case.program, &case.instance, &witness)?;

        if !report.is_clean() {
            return Err(format!("{}: witness fails preflight\n{report}", case.name).into());
        }

        let proof = prove(
            LABEL,
            &case.program,
            &case.instance,
            &witness,
            &case.config,
            BLINDING,
            None,
        )?;

        case.verify(&proof)
            .map_err(|rejection| format!("{}: seed proof rejected: {rejection:?}", case.name))?;

        let mut seed = vec![u8::try_from(pick)?];
        seed.extend(serialize_proof_bytes(&proof));

        fs::write(corpus.join(case.name), &seed)?;

        println!("{}: {} bytes", case.name, seed.len());
    }

    Ok(())
}
