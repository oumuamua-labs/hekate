# Trusted base

The theorems under `formal/` are proved in Lean, and they speak of Hekate
only as far as their assumptions hold. This file lists each assumption,
why it is trusted and what guards it. Lean's kernel checks everything else.

The assumptions are of three kinds. The checker and its libraries decide what counts
as a proof. Results proved on paper and the hash's properties are what the main theorem
starts from. The transcriptions tie the model's definitions to the Rust they read.

## The checker

Every proof here is checked by the kernel of Lean 4.36.0, a small checker trusted
as the pinned toolchain ships it. The gate checks every declaration, with all
it rests on, a second time in Lean's kernel from an empty environment and a third
time in nanoda, an independent kernel. Every declaration rests on `propext`,
`Classical.choice` and `Quot.sound` alone, as the toolchain's `Init` declares them.

The relation uses definitions from Lean core and Mathlib v4.36.0, among
them `BitVec`'s arithmetic, shifts and comparisons, `QuadraticAlgebra`,
`Field`, `Fintype` and `Finset.sum`. They are trusted as reviewed libraries
used as published, and the toolchain and `lake-manifest.json` pin them.

## What the main theorem starts from

`Accepted`, in `Hekate/Soundness.lean`, holds what an accepted proof gives,
one field per fact, and `HekateTests/Accepted.lean` meets every field
at once for a two-table program. Two fields are refusals the verifier's
code makes. The other four rest on the soundness of the zerocheck and the
binding of every claim to the committed columns, argued on paper as below.

| Field | What it holds | Source |
|---|---|---|
| `admits` | The program and the heights pass the verifier's refusals | The code, `PreparedProgram::checked` and `verify_prepared` |
| `tags` | The `Permutation` buses' tags are nonzero and distinct | The code, `validate_bus_tags` |
| `main`, `chiplets` | Every table's rules hold on its committed trace | The zerocheck's soundness and the binding |
| `perm`, `lookup` | Each bus group's identities hold at the drawn challenges | The sums the verifier checks, on `h` columns the zerocheck and the binding fix |

The note *Soundness of a zerocheck with a univariate skip* proves the zerocheck in base
mode for the code at commit `23cd827`, and the skip lanes, the powers of α and the claims
have changed since. Under zero knowledge the zerocheck hands its final check to the outer
zero-knowledge argument, whose soundness rests on reviewed derivations without a written
proof. The note *Zero-knowledge folding of tables of different heights* proves the binding
at unique decoding, under zero knowledge given that argument, and *Folding tables of
different heights at the Johnson radius* proves it at the radius `Config::prod()` runs at.
There the roots fix up to ν candidate traces, and every bound of the main theorem grows by
the factor ν (`candidates_sat_or_cancel` in `Hekate/Join.lean`). *Column types under ring
switching* proves, for the construction it states, that the binding holds each committed
cell to its column's field, the rule of `Sat` the commitment enforces in place of the AIR.

The transcript's challenges are modeled as a random oracle, the Fiat-Shamir
step Hekate's notes assume. A prover making at most Q hash queries lands its
challenges in a set S fixed before them with probability at most Q·|S|/|F|ᵏ,
where k is the number of challenges S constrains and nothing the prover chooses
is absorbed between them, and F is GF(2²⁵⁶), which `hekate_prover_sys::prove`
fixes for every proof. A challenge reads the leading bytes of its digest as its
coordinates (`from_uniform_bytes`), which takes a uniform digest to a uniform
element. `Hekate/Soundness.lean` bounds the size of every set the main theorem
names, and `Hekate/Join.lean` proves each one fixed by the bytes absorbed before γ,
with only values those bytes determine absorbed until the last bus point is drawn.

The hash the verifier runs with, `DefaultHasher` unless a deployment picks
another `Hasher`, is assumed collision resistant, the assumption every
hash-based commitment rests on. `Hekate/Merkle.lean` reduces the binding of
every accepted Merkle opening to it, and under it a program id names one stream.

## The transcriptions

Each definition that reads Rust cites the item it follows. Lean cannot
read the Rust, and four guards check that each definition still says what
its item does. The pins fail the gate when a cited item changes, until
its transcription is reviewed, and the fingerprints fail it when a transcribed
definition changes, until that change is reviewed. Known answers have the
kernel decide values that hekate and hekate-math computed. The cross-check
runs `Sat` and the transcript's order against hekate's own preflight and verifier,
on five programs that together reach every rule and every branch of that order.

| Transcription | Follows | Checked against |
|---|---|---|
| The tower, `Hekate/Tower/` | hekate-math's GF(2⁸) modulus and multiply loop, the rule X² = X + τ and every τ | FIPS-197's products and hekate-math's own test values, in `HekateTests/Tower.lean` |
| The relation, `Hekate/Air/` | Each rule as hekate's verifier and the code it runs define it | Controls of every rule in `HekateTests/`, hekate's own constants in `Rank.lean`, and the cross-check on the honest traces of five admitted programs and on edits that break or keep their constraints, boundaries, fixed columns and buses, each with preflight's verdict and the verifier's on its proof in three configurations |
| The transcript, `Hekate/Transcript/` | Its byte framing and the verifier's order of absorbs and draws | The bytes hekate's own transcript test builds, in `HekateTests/Transcript.lean`, and the cross-check, which matches the operations the verifier records for fifteen proofs under 32-byte digests to `scheduleOps`, deriving from the program its statement, every table's rows, columns and pins, the zerocheck points, the bus columns, the lookup heights and points, the fold's steps and queries, the masks and the fixed root, and reading the rest from the recording |
| The preimage, `Hekate/Preimage.lean` | The writer in `hekate_program::digest`, the serialization of `Block128` and `Block256`, and `VirtualExpander`'s placement | The writer's bytes for three of `hekate-program`'s test programs, decoded in `HekateTests/Preimage.lean` |
| The Merkle check, `Hekate/Merkle.lean` | `MerkleTree::verify_batch` at both arities, its layer and its node hash | Honest and tampered multiproofs over toy trees, and four multiproofs `prove_batch` writes, with `verify_batch`'s verdict on each and on a change of each, in `HekateTests/Merkle.lean` |

Every row is also pinned and fingerprinted. The tower transcribes
hekate-math's definitions, and hekate-math is trusted to compute that tower
on every path it runs, which its Verus proofs and its own gate hold it to.

The guards leave three things to review. A pin covers the cited item alone, and a
change in code the item calls fails the gate only where the known answers or the
cross-check reach it. A transcription error that both endpoints of a bus share
cancels in the balance and leaves every verdict of the cross-check unchanged. The
cross-check decides in Lean's interpreter, outside the kernel, and no theorem rests on it.
