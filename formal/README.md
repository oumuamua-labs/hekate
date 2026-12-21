# formal

A Hekate proof is worth what the verifier's acceptance certifies. This package
states that certificate in Lean 4 as `Sat`, a relation on a program's traces
read rule by rule from the verifier's code. Its main theorem proves that an
accepted proof certifies `Sat` unless its challenges land in sets the committed
tables fix before the challenges are drawn, and it bounds the size of those sets.

The theorem's hypothesis is `Accepted`, what the verifier's checks give through
the soundness of the zerocheck and the binding of the commitment. Lean's kernel
checks every step after it, and at every change CI holds each rule to
the Rust it is read from. The step to `Accepted` is argued on paper for now,
and the zerocheck, the binding and the outer argument still lack Lean proofs.

## The statement

A program is a main table and its chiplets, each with its own trace, joined
by buses. `Sat` holds for a program, its public inputs and the heights of
its tables when the program passes the checks the verifier makes before
it reads a trace, and traces of those heights satisfy every rule below.

Inside a table, every cell lies in the field its column type declares,
and every constraint vanishes on every row, the row after the last
being row 0. Each boundary pins its cell to a public input or a
constant, and each fixed column equals the shape the program gives it.

Between tables, the buses balance. Over all `Permutation` buses together,
the multiplicities with which the endpoints emit each key sum to zero,
and each `Lookup` bus balances position by position. In characteristic
two, with selectors of 0 and 1, a multiplicity counts modulo two, as it
does in the sums the verifier checks. On an ordered bus each key carries
its rank, and `response_of_request` in `Hekate/Pairing.lean` proves that
every request emitted once meets a response row carrying its key.

`Hekate/Air/` states each rule in its own file, citing the verifier code
it is read from, and `Sat.lean` gathers the rules over a whole program.

## The proof

The verifier checks sums at random challenges, while `Sat` asserts rules
on every row and every key. The proof bridges the two in five steps.

1. `Hekate/Tower/` builds GF(2⁸) to GF(2²⁵⁶) as hekate-math
   computes them and proves each one a field, which makes
   every later statement one about the arithmetic Hekate runs.
2. `Hekate/Soundness/` proves logUp's lemma in characteristic two. The bus
   sums vanish at the drawn challenges only where the bus rules hold or the
   challenges land in sets the committed tables fix, and `sat_or_cancel`
   derives `Sat` from `Accepted` outside those sets, whose size it bounds.
3. `Hekate/Transcript/` transcribes the transcript's byte framing and the order
   in which the verifier absorbs and draws. `Hekate/Join.lean` proves from them
   that the bytes absorbed before the first bus challenge fix every one of those
   sets, and in the random-oracle model their size then bounds a probability.
4. `Hekate/Preimage.lean` proves that the stream a program id hashes names exactly
   one program, which makes `Sat` a statement about the program the verifier pins.
5. `Hekate/Merkle.lean` proves that a Merkle opening the verifier
   accepts shows the committed leaf unless the hash collides, which
   is the Merkle step of the binding `Accepted` takes from the notes.

Together the steps give the package's statement. If the verifier accepts
a proof for the program it pins by its id, that program satisfies `Sat`
on the committed traces, under a collision-resistant hash. The error is
the chance that `Accepted` fails, which the notes bound for their constructions,
save for the outer argument, plus the probability the random-oracle model gives
the bounded sets, times the number of candidate traces the roots fix at the
radius in force. `HekateTests/Accepted.lean` meets every field of `Accepted` at
once for a two-table program, which shows that the hypothesis can hold.

## Proving a chiplet

Hosts trust chiplets' answers only as far as proofs reach their own
requests. Each chiplet's package proves one theorem about its table,
that the key of every response row of nonzero multiplicity has the
chiplet's property, such as holding products reduced modulo M. Under
`Sat`, `request_answers` turns that theorem into the same property of
every key the host requests once on the bus, the fact the host relies on.

## What it assumes

The prover is the adversary and picks the traces, the public values and
every chiplet height the verifier admits. The program is the one the
verifier pins by its id, and what it computes is its author's to audit.

`Accepted` is the one assumption about the protocol. Besides it the theorems
trust Lean's kernel and the Mathlib definitions they use, hekate-math's
arithmetic, the transcript as a random oracle, the collision resistance of
the hash, and the faithfulness of each transcription to the code it cites.
[TRUSTED.md](TRUSTED.md) gives the reason for each and the guard that holds it.

## The gate

The theorems speak of hekate only while each transcription matches
the code it cites and each proof rests on Lean's kernel alone.
`./check.sh` holds both through the checks below, the first three in
order and the rest at once. Naming jobs runs only those after the first
three, and `./check.sh cross` runs step 7 with its planted controls.

1. `tools/escape_scan.py` refuses every construct that
   escapes the kernel or runs code while the model builds.
2. `tools/pins.py` resolves every Rust item a definition cites and fails when
   one changes, until its transcription is reviewed and `pins.txt` rewritten.
3. `lake build` builds the model and `HekateTests/` with every warning
   an error. The tests check each rule on small values, show the properties
   the relation lacks because the verifier lacks them, and decide
   known answers computed by hekate-math and by hekate's own tests.
4. `tools/axioms.sh` admits no axiom beyond
   `propext`, `Classical.choice` and `Quot.sound`.
5. `tools/fingerprints.py` fails when a definition the theorems trust
   changes, until it is reviewed and `fingerprints.txt` rewritten.
6. `tools/kernels.sh` checks the whole build again from
   nothing, in Lean's kernel and in nanoda, an independent one.
7. `tools/Cross.lean` runs `Sat` and the transcript's order against
   hekate's own preflight and verifier, on the known answers in `data/` from
   five programs that together reach every rule and every branch of that order.
8. `tools/controls.sh` plants a fault for each check of the tools and
   `check.sh` for each check of step 7, and every check must catch its fault.

`formal/` is one Lake package, `hekate`, versioned with the crates it
transcribes and requiring Mathlib alone. Its Lean toolchain is the one
`lean-toolchain` names, which elan installs, and `lake exe cache get` fetches
Mathlib's build. `cargo fetch --locked` fills Cargo's cache, where the pins read
hekate-math by the lock's checksum, and the gate's scripts run on Python 3.11.4 or later.

## The known answers

The files in `data/` record what hekate's code does on the five cross-check
programs, and the test `formal_cross` of the `hekate` crate, run under its feature
`transcript-trace`, fails when the code stops doing it, naming the first line that
differs. They change only with a code change made on purpose, in these steps.

1. Find the code change that explains the first differing line.
   If no change made on purpose explains it, the code has a bug,
   which is fixed in the code with the data left as they are.
2. From the workspace root, rewrite the files with the prover cdylib that
   `hekate-prover-sys` pins. `HEKATE_PROVER_DYLIB_DIR` can point at a local copy.
   The run rewrites each file and then fails, naming the first line that moved.

   ```
   HEKATE_FORMAL_WRITE=1 cargo test --profile quick -p hekate \
     --features transcript-trace --test formal_cross
   ```

3. Read the diff of every file the run rewrote and check that
   every changed line follows from that change.
4. Run `./check.sh` from `formal/`. If the verifier now checks less
   than `Sat` states, or draws a challenge before what it must follow,
   the change weakens what a proof certifies and goes to review as a
   soundness question. Otherwise the transcription is updated, and its
   pins and fingerprints are reviewed as for any change to a cited item.
5. Commit the code change, the rewritten data and the model together.

A change to the model alone runs against the committed data, and a failure there means a
transcription has left the code. A new rule of the relation or a new branch of the order
fails the coverage check until `rules.rs` or `buses.rs` in `hekate/tests/formal_cross/`
reaches it, with the data rewritten as above. The files are never edited by hand.
