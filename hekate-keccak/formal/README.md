# formal

A program that sends lanes to hekate's `KeccakChiplet` relies on getting
Keccak-f[1600] of them back, and the chiplet's table must force the
permutation on every trace the verifier accepts. This package proves
that it does, in Lean 4, on the model in `../../formal`. Its theorem
`table_permutes` states that on every trace the table holds on, each block's
lanes on its last row are Keccak-f[1600] of its lanes on its first row.

`Sat` in the root model requires each chiplet's table to hold on its
trace, which for this chiplet is the theorem's hypothesis. The lanes are
the cells the bus key reads, each read whole (`lanes_toNat`), and the
table's admission gives the height the theorem needs (`fit_of_admits`).
The theorem is then a statement about the values the chiplet answers with.

## The table

`HekateKeccak/Chiplet.lean` transcribes `table blocks`, the chiplet of `blocks`
permutations as the verifier reads it, and cites each item it follows. A
block of 25 rows holds the state before each of the 24 rounds, then the
output. The committed columns are the 25 lanes, a round word and two selectors,
which the expander reads as the 1600 state bits, 32 round bits, the lanes
again whole and the selectors. Cadences of stride 25 pin the round selector
to the round rows, the other selector to each block's first and last rows,
and one round bit to each round's row. On a round row each of the 1600 roots
sets one bit of the next row to the round's output bit at its position.

The arena is the package's own. It shares each column parity and each θ
bit as hekate's arena does, in another order, and its roots are hekate's as
polynomials in the cells, which a trace satisfies exactly where it satisfies
the code's. `Cross.lean` checks that equality on a program hekate's code writes.

## The proof

`HekateKeccak/Permutation.lean` states Keccak-f[1600] from FIPS 202, 24
rounds of θ, ρ, π, χ and ι on 25 lanes of 64 bits, and `round_bit` reads each
bit of a round's output off its input's bits. `HekateKeccak/Computes.lean`
evaluates the arena node by node and shows that a root vanishing on a
round row makes the next row's bit the value `round_bit` gives, field
sums and products of 0 and 1 being exclusive or and conjunction. The 24
round rows of a block compose the 24 rounds, which is `table_permutes`.

## What it assumes

Besides the root model's trusted base, which `../../formal/TRUSTED.md`
lists, the theorem trusts that `Chiplet.lean` builds the table hekate's
code builds and that `Permutation.lean` states FIPS 202. `Cross.lean`
holds both to the program that the test `formal_cross` of the `hekate`
crate writes into `../../formal/data/keccak.txt`, one call of Keccak-f[1600]
on the zero state. The program's chiplet must equal `table 1` in every
part, its roots expanded into monomials, and `permute` must give the
permutation of the zero state that RustCrypto's `keccak` computes. The count
of blocks enters the table only through its cadences, which the pins hold to
`KeccakChiplet::fixed_columns`, and the pins reopen the review of each cited
item that changes. The check runs in Lean's interpreter on this one program,
and the kernel checks every step from `table blocks` and `permute` on.

## The gate

The theorem speaks of the chiplet only while the transcription matches
the code it cites and the proof rests on Lean's kernel alone. `./check.sh`
holds both through these checks, steps 1 to 4 in order and the rest at once,
by the tools of `../../formal/tools`, whose controls run in the root's gate.

1. The escape scan refuses every construct that escapes
   the kernel or runs code while the package builds.
2. The pins resolve every item the transcription cites and fail when one
   changes, until the transcription is reviewed and `pins.txt` rewritten.
3. The manifest must name the model's revision of every dependency.
4. `lake build` builds the package with every warning an error.
5. The axiom audit admits no axiom beyond
   `propext`, `Classical.choice` and `Quot.sound`.
6. The fingerprints fail when the table, its lanes, the
   permutation or the theorem's statement changes, until
   the change is reviewed and `fingerprints.txt` rewritten.
7. Lean's kernel and nanoda check the whole build again from nothing.
8. `Cross.lean` holds the table and the permutation to the program in
   `../../formal/data/keccak.txt`, and `table 1` must hold on its honest trace.
9. A control plants a fault for each check of `Cross.lean` in a copy
   of that file and requires the check to refuse it with its own message.

The package is `hekate-keccak` in Lake, versioned with the release of
hekate-keccak it transcribes and requiring the model in `../../formal`.
It shares the model's packages directory, where Lake keeps one revision
of each dependency for both builds, and step 3 holds the two manifests
to the same revisions. `lake exe cache get` in `../../formal` fetches
Mathlib's build for both.
