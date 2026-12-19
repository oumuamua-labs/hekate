# Hekate ZK Engine

[![Quick Start](https://img.shields.io/badge/tutorial-quick%20start-informational)](https://oumuamua.dev/hekate/docs/getting-started/your-first-zk-program)
[![Hekate overview](https://img.shields.io/badge/overview-hekate-informational)](https://oumuamua.dev/hekate)
[![License: AGPL-3.0](https://img.shields.io/badge/License-AGPL--3.0-blue.svg)](./LICENSE)
[![project chat](https://img.shields.io/badge/telegram-join_chat-brightgreen.svg)](https://t.me/hekatezk)

*Copyright (c) 2026 Andrei Kochergin and Oumuamua Labs.*

Hekate is a general-purpose zero-knowledge proof system for proving where the data lives: on the user's own device or at
the edge. You write your ZK program in Rust as tables and AIR constraints, and Hekate takes care of the field, the
commitment and zero knowledge. The default configuration gives 128 bits of security.

The engine is built from binary tower field arithmetic machine-checked in Verus, BaseFold commitments, Sumcheck and
logUp buses between tables and chiplets. It is not a VM, and you pay only for what you prove. Every challenge is drawn
from GF(2^256). At the default 128 bits the fold counts its queries at the Johnson radius, and at a target the Johnson
bound cannot reach, such as 220 bits, at the unique decoding radius. A Lean 4 model in [`formal/`](formal/README.md)
states what an accepted proof certifies, and its main theorem is checked by machine.

Learn more: [oumuamua.dev/hekate](https://oumuamua.dev/hekate)

> [!IMPORTANT]
> Hekate's open code is AGPL-3.0; its signed prover ships as free binaries for macOS (Apple Silicon),
> Linux (ARM64, glibc), iOS (ARM64, device and simulator), and Android (ARM64).
> Experiments, research, personal projects and products released under the AGPL are free.
> A commercial license lets you ship closed-source products, or open-source products under a license of your
> choice, such as MIT or Apache-2.0.

> [!NOTE]
> [`hekate-mobile`](https://github.com/oumuamua-labs/hekate-mobile) compiles a Rust prover into a signed
> iOS `.xcframework` and Android `.aar` behind a typed Swift / Kotlin API, one `await` per proof, zero ZK
> terminology across the boundary. Shipping ZK to edge devices? Start there, with the Swift and Kotlin
> guides at [oumuamua.dev/mobile](https://oumuamua.dev/mobile).

> [!WARNING]
> This workspace is under aggressive development. APIs, ABIs, and cryptographic signatures will break
> without notice. Treat it as pre-production software. Every failure we find gets a public postmortem: what broke, how
> we found it and what fixed it.

### Hardware Support

| Architecture | Status     | Instructions        |
|:-------------|:-----------|:--------------------|
| aarch64      | Production | PMULL, NEON         |
| x86_64       | Planned    | PCLMULQDQ (roadmap) |
| WASM         | Planned    | Software multiply   |

---

## ⚠️ Security Warning

This workspace has not been independently audited and may contain bugs and security flaws.

The failures fixed in 0.31.0 to 0.40.0 are written up as postmortems:
[0.32](docs/postmortem-0.32.md), [0.33](docs/postmortem-0.33.md), [0.34](docs/postmortem-0.34.md),
[0.35](docs/postmortem-0.35.md), [0.36](docs/postmortem-0.36.md), [0.37](docs/postmortem-0.37.md),
[0.38](docs/postmortem-0.38.md) and [0.40](docs/postmortem-0.40.md). Each states
what broke, how it was found, what fixed it and what the release still does not promise.
[Soundness and Security](https://oumuamua.dev/hekate/docs/advanced/soundness-and-security) collects the
guarantees a proof gives today and the checks that stay with you.

USE AT YOUR OWN RISK!

---

## Getting Started

The guides at [oumuamua.dev/hekate/docs](https://oumuamua.dev/hekate/docs), in reading order:

- [Installation](https://oumuamua.dev/hekate/docs/getting-started/installation), the crates, the signed prover binary,
  supported targets
- [Your First ZK Program](https://oumuamua.dev/hekate/docs/getting-started/your-first-zk-program), a private payment
  proved end-to-end
- [System Architecture](https://oumuamua.dev/hekate/docs/basics/system-architecture), binary tower fields, Sumcheck,
  the fold commitment, what the verifier trusts
- [Prover Engine](https://oumuamua.dev/hekate/docs/basics/prover-engine), commit every table, prove the constraints
  with Sumcheck, open the commitments
- [AIR Constraints](https://oumuamua.dev/hekate/docs/basics/air-constraints), constraints over two rows, boundaries,
  gadgets, degree
- [Execution Trace](https://oumuamua.dev/hekate/docs/basics/execution-trace), column types, padding rows, wiping
  secrets
- [Verifier Logic](https://oumuamua.dev/hekate/docs/basics/verifier-logic), pinning the program id, one proof, a
  prepared program, a batch
- [logUp Buses](https://oumuamua.dev/hekate/docs/basics/logup-buses), a multiset check as a sum of fractions, a bus of
  your own
- [Cryptographic Chiplets](https://oumuamua.dev/hekate/docs/basics/cryptographic-chiplets), the chiplet set, calling a
  chiplet, a chiplet of your own
- [PIOP Protocol](https://oumuamua.dev/hekate/docs/advanced/piop-protocol), multilinear columns, Sumcheck down to one
  point, the commitment
- [Zero Knowledge](https://oumuamua.dev/hekate/docs/advanced/zero-knowledge), how a proof hides the witness, and the
  [ring-switching paper](https://eprint.iacr.org/2026/2754) behind packed bit columns
- [Soundness and Security](https://oumuamua.dev/hekate/docs/advanced/soundness-and-security), threat model, adversarial
  test suite, Fiat-Shamir binding

---

## Crates

Hekate is not one crate. The prover is the engine; the math and protocol core, chiplets, mobile toolchain,
the fuzzer and the test oracles ship as independent crates you compose as
needed. [System Architecture](https://oumuamua.dev/hekate/docs/basics/system-architecture#the-crates)
draws all of them as one stack, and each chiplet has a page at
[oumuamua.dev/primitives](https://oumuamua.dev/primitives) stating what it proves, which values a program can
publish and what stays outside the proof.

| Crate                                                                                      | Role                                                                                                        |
|:-------------------------------------------------------------------------------------------|:------------------------------------------------------------------------------------------------------------|
| [`hekate-math`](https://github.com/oumuamua-labs/hekate-math)                              | Binary tower field arithmetic, constant-time, PMULL on aarch64. The mathematical core.                      |
| [`hekate-crypto`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-crypto)         | Hash functions (BLAKE3, SHA-256, SHA3-256, SHAKE256), Merkle trees and the Fiat-Shamir transcript.          |
| [`hekate-core`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-core)             | `Config` and its security estimate, execution traces and proof types.                                       |
| [`hekate-program`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-program)       | Circuit DSL: columns, constraints, fixed columns, public inputs, chiplets, logUp buses and program ids.     |
| [`hekate-verifier`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-verifier)     | Verifier in pure Rust. Runs no prover code and names the first failing check in a typed `Rejection`.        |
| [`hekate-sdk`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-sdk)               | Preflight diagnostics, the proof wire format and the bundle the prover binary reads.                        |
| [`hekate-prover-sys`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-prover-sys) | Open FFI shim. Links the signed prover cdylib over a stable C ABI; the only crate that can call the prover. |
| [`hekate-gadgets`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-gadgets)       | Base AIR chiplets: 32- and 64-bit integer arithmetic, RAM, ROM and modular multiplication.                  |
| [`hekate-keccak`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-keccak)         | Keccak-f[1600] chiplet plus SHA-3 / SHAKE. Virtual packing, ~8x memory savings.                             |
| [`hekate-aes`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-aes)               | AES-128 / AES-256 round-function chiplet (FIPS 197) with an S-box ROM.                                      |
| [`hekate-sha2`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-sha2)             | SHA-256 compression chiplet (FIPS 180-4). Bit-expanded B32 columns, degree 2, 1-16 rounds per row.          |
| [`hekate-rsa`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-rsa)               | RSA PKCS#1 v1.5 signature verification (RFC 8017) at 2048 to 4096 bits over the modmul chiplet.             |
| [`hekate-pqc`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-pqc)               | ML-KEM KeyGen, Encaps and Decaps and ML-DSA verification (FIPS 203 / 204) over NTT, Sampler, Codec tables.  |
| [`hekate-mobile`](https://github.com/oumuamua-labs/hekate-mobile)                          | Wraps a Rust prover into a signed iOS `.xcframework` / Android `.aar` with a typed Swift / Kotlin API.      |
| [`hekate-scribble`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-scribble)     | Trace-mutation fuzzer. Tampers a valid trace, panics if your constraints miss the tamper.                   |
| [`hekate-testkit`](https://github.com/oumuamua-labs/hekate/tree/main/hekate-testkit)       | Test oracles. Honest statements must verify, and forged traces must fail with the `Rejection` you predict.  |

---

## Examples

End-to-end programs that prove and verify with `hekate-prover-sys` and `hekate-verifier`. Each file is a self-contained
binary you can run with `cargo run --release --example <name>`.

- [ML-DSA signature verification](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/mldsa.rs) (FIPS 204;
  44 / 65 / 87 levels)
- [Batched ML-DSA verification](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/mldsa_batch.rs)
  (FIPS 204; a batch of signatures under as many keys in one proof)
- [RSA PKCS#1 v1.5 verification](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/rsa_pkcs1.rs)
  (RFC 8017 over the SHA-256 and modmul chiplets; 2048 / 3072 / 4096-bit keys)
- [Pallas base-field multiplication](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/modmul_pallas.rs)
  (8,192 products of secret operands via `ModmulChiplet`)
- [ML-KEM sender](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/mlkem_sender.rs) (FIPS 203
  Encaps with an AES-256-CTR payload; 512 / 768 / 1024 levels)
- [ML-KEM receiver](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/mlkem_receiver.rs) (FIPS 203
  KeyGen chained into Decaps; 512 / 768 / 1024 levels)
- [AES-128 / AES-256 block proving](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/aes.rs) (FIPS 197)
- [Keccak kernel](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/keccak.rs) (CPU AIR
  with embedded f1600 permutation)
- [SHA-256 compression](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/sha256.rs) (FIPS 180-4;
  1, 2, 4, 8 or 16 rounds per row)
- [32-bit integer arithmetic](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/arith.rs) (add / sub /
  and / xor / not / lt via `IntArithmeticChiplet`)
- [Fibonacci on a chiplet table](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/fibonacci.rs)
  (`IntArithmeticChiplet` mounted as the program's own table, no bus)
- [Raw 32-bit Fibonacci](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/fibonacci_raw.rs)
  (a bit-sliced carry chain in the CPU AIR, no chiplet; the integer-arithmetic benchmark)
- [RAM read/write proof](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/ram.rs) (offline-memory
  consistency via `RamChiplet`)
- [ROM instruction fetch](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/rom.rs) (fetches
  matched against a ROM table via `RomChiplet`)
- [Three chiplets on one CPU](https://github.com/oumuamua-labs/hekate/blob/main/hekate/examples/many_chiplets.rs)
  (ROM, integer arithmetic and RAM, each on its own bus)

---

## Performance

Proving time, verification time, proof size and peak memory for the hashing, signature, encryption and
integer-arithmetic examples are at [oumuamua.dev/hekate/benchmarks](https://oumuamua.dev/hekate/benchmarks),
in zero-knowledge and base mode (`--no-zk`), with the machine, the build features and the command behind
each run.

---

## License

AGPL-3.0-only. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

Linking against the proprietary prover shared library is covered by the
[prover linking exception](LICENSE-EXCEPTION), an additional permission under AGPL section 7.

Commercial licenses are available from Oumuamua Labs <info@oumuamua.dev>. The Free, Pro and Enterprise tiers
are compared at [oumuamua.dev/hekate/pricing](https://oumuamua.dev/hekate/pricing).

Hekate does not accept external code contributions. See [CONTRIBUTING](CONTRIBUTING.md).
