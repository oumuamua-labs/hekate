# hekate-rsa

[![Crates.io](https://img.shields.io/crates/v/hekate-rsa.svg)](https://crates.io/crates/hekate-rsa)
[![Docs.rs](https://docs.rs/hekate-rsa/badge.svg)](https://docs.rs/hekate-rsa)
[![CI](https://github.com/oumuamua-labs/hekate/actions/workflows/ci.yml/badge.svg)](https://github.com/oumuamua-labs/hekate/actions/workflows/ci.yml)
[![License: AGPL-3.0-only](https://img.shields.io/badge/License-AGPL--3.0--only-blue.svg)](https://github.com/oumuamua-labs/hekate/blob/main/hekate-rsa/LICENSE)

*Copyright (c) 2026 Andrei Kochergin and Oumuamua Labs.*

RSA PKCS#1 v1.5 signature verification in zero knowledge for [Hekate](https://oumuamua.dev/hekate), the Rust
zero-knowledge proof engine. `RsaVerifier` proves that `s^e mod N` equals the RFC 8017 §9.2 encoding of a SHA-256
digest, for 2048, 3072 and 4096-bit moduli and any odd public exponent from 3. A host table requests each check with
the modulus and digest words, and the signature stays in the witness.

A driver table raises the signature to `e` by square-and-multiply through the modular multiplication table of
`hekate-gadgets`, 17 products for e = 65537 and 2 for e = 3, and compares the result with the encoding.

## ⚠️ Security Warning

This crate has not been independently audited and may contain bugs and security flaws.

## Usage

```bash
cargo add hekate-rsa hekate-core hekate-math hekate-program
```

One RSA-2048 check with e = 65537, publishing the modulus and the digest:

```rust
use hekate_core::errors;
use hekate_core::trace::ColumnTrace;
use hekate_math::{Block256, TowerField};
use hekate_program::FixedShape;
use hekate_program::circuit::{Circuit, CircuitProgram, Col};
use hekate_program::define_columns;
use hekate_rsa::verifier::{self, RSA_2048};
use hekate_rsa::{RsaInput, RsaVerifier};

type F = Block256;

define_columns! {
    HostColumns {
        MODULUS: [B32; 64],
        DIGEST: [B32; 8],
        SEL: Bit,
    }
}

fn verify(
    modulus: &[u32; 64],
    signature: &[u32; 64],
    digest: &[u32; 8],
) -> errors::Result<(CircuitProgram<F>, Vec<ColumnTrace>)> {
    // One RSA-2048 check with e = 65537
    let rsa = RsaVerifier::new(RSA_2048, 65537, 1)?;

    // The driver and modmul traces, which hold the signature
    let traces = rsa.trace(&[RsaInput {
        modulus,
        signature,
        digest,
    }])?;

    let mut cx = Circuit::<F>::new("Host", 2)?;

    let host = cx.schema(&HostColumns::build_layout());

    let sel = host.at(HostColumns::SEL);

    // SEL is 1 on the request row
    cx.fix(
        sel,
        FixedShape::Cadence {
            stride: 1,
            count: 1,
            origin: 0,
            values: vec![F::ONE],
        },
    );

    // The request carries the modulus words, then the digest words
    let modulus_cols = (0..64).map(|i| host.at(HostColumns::MODULUS + i));
    let digest_cols = (0..8).map(|i| host.at(HostColumns::DIGEST + i));
    let request: Vec<Col> = modulus_cols.chain(digest_cols).collect();

    cx.call(&verifier::service(&RSA_2048), &request, sel)?;

    // Public: the modulus and the digest
    for &col in &request {
        cx.publish(col, 0);
    }

    // The idle row's words are pinned to zero
    let cs = cx.cs();
    let idle = cs.one() + cs.col(sel.index());

    for &col in &request {
        cs.assert_zero_when(idle, cs.col(col.index()));
    }

    // The RSA tables; only the request bus meets the host
    cx.attach_namespaced("rsa", rsa.defs()?, &[RSA_2048.bus_id])?;

    Ok((cx.compile()?, traces))
}
```

`modulus` and `signature` are 64 little-endian 32-bit limbs, and `digest` holds the SHA-256 state words from `H[0]`.
The host trace holds the modulus and digest words on row 0 with `SEL` set, the instance publishes them in that order,
and `traces` are the chiplet traces in `defs()` order.

A host that keeps the message secret computes the digest in its own table.
[`rsa_pkcs1.rs`](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/rsa_pkcs1.rs) chains SHA-256 over
the message blocks that way, for RSA-2048 with e = 65537 or 3, RSA-3072 and RSA-4096, picked by `--key`.

## Documentation

- [RSA-2048 PKCS#1 v1.5 Verification](https://oumuamua.dev/primitives/signatures/rsa): what the proof states, how the
  tables split the work, and proving time, proof size and memory
- [SHA-256](https://oumuamua.dev/primitives/hashing/sha2): the chiplet that hashes the message
- [API reference](https://docs.rs/hekate-rsa)

## License

AGPL-3.0-only. See [LICENSE](https://github.com/oumuamua-labs/hekate/blob/main/hekate-rsa/LICENSE) and
[NOTICE](https://github.com/oumuamua-labs/hekate/blob/main/hekate-rsa/NOTICE).
Commercial licenses are available from Oumuamua Labs <info@oumuamua.dev>.
