# formal

The atoms of `hekate_gadgets::atoms` check integer arithmetic in a binary
field, where the sum of two cells is their exclusive or and says nothing
of the integers they hold. The PQC tables add, multiply and reduce their
coefficients with them, and the modmul chiplet reads its integers off the
powers of one field element. A verifier that accepts a trace learns only
that the roots vanish on it. This package proves, in Lean 4 on the model
in `../../formal`, that vanishing roots force the integer equation each
atom means, and that the modmul chiplet answers every product request
with X·Y mod M whenever M is nonzero, and with the whole product X·Y
in a table that does not reduce.

The theorems read their operand cells as bits. `Sat` in the root model
holds every committed cell to its column's field, and the note [*Column
types under ring switching*](https://oumuamua.dev/blog/column-types-ring-switching)
proves that the commitment enforces this
rule. The cells of a `Bit` column and the bits expanded from a packed
word are then 0 or 1, and a table that feeds an atom such cells gets the
atom's equation on every trace the verifier accepts.

## The atoms

The integer atoms are assembled from carry and borrow chains, which give
the sum or the difference of two integers with its carry or borrow out
(`chain_add`, `chain_sub`). On these chains the package proves the range
check against bounds of one limb or several (`rangeCheck_lt`), the
reading of words off their bits (`bitPacking_toNat`), multiplication by
public constants (`mulConst_eq`) and of two integers (`schoolbookMul_eq`),
and the two modular atoms, `mod_add` (`modAdd_eq`) and `mod_reduction`
(`modReduction_eq`).

## The modmul chiplet

Programs that verify RSA signatures, compute over the Pallas field or
multiply wide integers take their products from the modmul chiplet and
build on the results. The verifier learns only that the chiplet's constraints vanish
on its trace, and the proofs in `HekateGadgets/Modmul/` show that this
forces the right product. They read each column of X·Y = M·Q + R off
powers of one field element of order 2¹²⁸ − 1, the way the chiplet
checks it, and sum the columns of every call. `table_multiplies` then
gives R = X·Y mod M on every call a reducing table answers and R = X·Y
on every call to one that does not, and `request_multiplies` carries
that product to every request on the bus, which lets each program rely
on the results it uses. On the rows without a call the pins fix the key,
and `single_idle` and `systolic_idle` give X = Y = R = 0 there, with
M = 1 on the first row of each block past the calls of a table of
calls of several rows, up to the height the table is built for.

## What it assumes

Besides the root model's trusted base, which `../../formal/TRUSTED.md`
lists, the theorems trust that each transcription builds the roots the
code builds. `Cross.lean` holds them to the program that the test
`formal_cross` of the `hekate` crate writes into
`../../formal/data/atoms.txt`, one main table that calls every atom of
`int_arith` on every branch the transcriptions take, its bit cells in
the order the test's `Cells`
allocates them. The table's roots must be the transcriptions' as
polynomials in the cells, and every cell they read as a bit must lie in
a bit column. The pins hold that order and every other item the
transcriptions cite, and they reopen the review of each one that changes.

A caller reaches an atom only through the constructor that checks
the shape of its cells, and each theorem takes that check as
its hypothesis, a predicate such as `ChainShape` for `Chain::new`.
An atom that runs another hands it widths its own constructor checked,
and its proof derives the inner predicate. The predicates build no
roots for the cross-check, and only the pins hold them to the code.

The modmul theorems hold for any table that matches the transcription's
in every field and in the values of its roots. `Cross.lean` checks that
the tables hekate's code writes for `data/modmul.txt` match it, the
roots by their plans and by their values at one pseudo-random point.
The theorems also take the modulus of each reducing table nonzero and
the modmul chiplet as the only table answering its bus, two conditions
the program that attaches the chiplet decides.

## The gate

The theorems speak of hekate only while the transcriptions match the code
they cite and the proofs rest on Lean's kernel alone. `./check.sh` guards
both, mostly through the tools of `../../formal/tools`, whose controls
run in the root's gate.

For the proofs, the gate refuses every construct that escapes the kernel
or runs code while the package builds, builds the package with every
warning an error, admits no axiom beyond `propext`, `Classical.choice`
and `Quot.sound`, and has Lean's kernel and nanoda check the whole build
again from nothing. The manifest keeps the package on the revision
of every dependency the model uses.

For the transcriptions, the pins fail when an item they cite changes,
and the fingerprints when a transcription or a theorem's statement
changes, each until a review rewrites its file. `Cross.lean` runs the
checks of "What it assumes" on both records, and the gate plants faults
in copies of them, each of which the check must refuse with its own
message.

The package is `hekate-gadgets` in Lake, versioned with the release of
hekate-gadgets it transcribes and requiring the model in `../../formal`.
It shares the model's packages directory, where Lake keeps one revision
of each dependency for both builds, and the gate holds the two manifests
to the same revisions. `lake exe cache get` in `../../formal` fetches
Mathlib's build for both.

## The modmul record

`Cross.lean` holds the modmul transcription to `data/modmul.txt`,
which may change only when the chiplet changes on purpose. The test
`formal_cross` fails when the code stops matching the record and names
the first line that differs. If no deliberate change explains it,
the code has a bug, which is fixed in the code. Otherwise the command
below, run from the workspace root with the prover cdylib
that `hekate-prover-sys` pins, rewrites the record and then fails.
The transcription in `HekateGadgets/Modmul/Chiplet.lean` follows
the diff until `./check.sh` passes, and the code change, the record
and the transcription go into one commit.

```
HEKATE_FORMAL_WRITE=1 cargo test --profile quick -p hekate \
  --features transcript-trace --test formal_cross -- modmul --exact
```
