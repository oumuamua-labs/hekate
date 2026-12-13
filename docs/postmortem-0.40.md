# Half a mask and a weight of one: a postmortem of the outer argument

From v0.34 to v0.39 a zero-knowledge proof from Hekate gave away part of what it was meant to hide, and from v0.35
a cheating prover could have the verifier accept a zero-knowledge proof of a false statement. In our measurement one
proof of a secret column of 1,024 bits gave up every bit, and a forged proof passes every time, with no guessing.
Both defects sat in the outer argument, which checks the verifier's arithmetic on hidden values and runs only under
zero knowledge, and v0.40 closes both at 1 to 6 percent of proof size.

Under zero knowledge a Hekate proof sends its scalars under a one-time pad, and the outer argument, a zk-Ligero
argument, proves on the hidden values each check the verifier would run in the clear. The hidden values are
committed as rows of a Reed-Solomon code `RS[n, k]` in Merkle trees, each row a polynomial `p_i` of degree below k
whose values on a message domain `W` of k points hold l data cells and `t + 1` filler cells, and the verifier opens
the same t random columns of every tree. On those columns an interleaved test checks that the committed rows are
codewords, a linear test checks the affine rows `a_i · x = b_i` of the statement, and a quadratic test checks its
multiplication triples. Each test sends a response, a combination of committed rows, and a committed mask row keeps
that response independent of the hidden values. Both defects lived in these masks, the leak in how two of them were
committed and the forgery in how the linear test weighed its rows against one of them.

## Who is affected

No customer runs Hekate in production yet, and the pilots and teams building on it have been notified and are not
affected. The versions themselves carry the defects as follows.

| Running        | Exposed to               | Action                         |
|:---------------|:-------------------------|:-------------------------------|
| v0.34          | The leak                 | Upgrade to v0.40 and re-prove. |
| v0.35 to v0.39 | The leak and the forgery | Upgrade to v0.40 and re-prove. |
| v0.40          | None known               | Current.                       |

Base mode runs no outer argument and is untouched in every version. No proof crosses into v0.40, since its
transcript draws new challenges and its proof wire moves from version 9 to 10. Upgrading protects new proofs only,
and a zero-knowledge proof made under v0.34 to v0.39 keeps what its openings gave away, while one accepted by a
verifier from v0.35 to v0.39 is no evidence for the statement of its first table or for the buses its claimed sums
enter.

## The leak

The leak came from committing each mask in a code too small for it. The linear and quadratic responses are sums of
products of two polynomials of degree below k and have degree below 2k, twice the bound of the row code, and each of
their masks was therefore committed as two rows of the row code,

```
u′ = low + Z_k · high,    Z_k(X) = ∏_{ζ ∈ W} (X − ζ),    deg low, deg high < k.
```

The linear test's response is `q = u′ + Σ_i R_i · p_i`, where `R_i` interpolates the public weights of row i on `W`.
The verifier needs one value of `u′` a column, yet every opening gave it both `low` and `high`.

Every polynomial of degree below 2k splits uniquely as `f = f_lo + Z_k · f_hi` with both halves of degree below k.
The verifier holds all of `q`, and at an opened column `x` it holds `low(x)`, which gives

```
q_lo(x) − low(x) = s_lo(x),    s_lo = the low half of Σ_i R_i · p_i.
```

Since `Z_k` vanishes on `W`, `s_lo` agrees there with `Σ_i R_i · p_i`. At a data position `ζ` that is the weighted
sum of the hidden values in position `ζ`, and at a filler position it is zero, because the weights are. Each opened
column thus handed the holder of a proof one linear functional of the hidden values, `s_lo(x) = Σ_ζ L_ζ(x) · s_lo(ζ)`
over the data positions, with public Lagrange coefficients `L_ζ(x)` and no filler cell or mask in it.

A proof fixed up to `min(t, l − 1)` such functionals of its pads, claims and wires beyond the one total the linear
test makes public. At 128 bits that is 99 on a small statement, where k is 256 and the 99 are every per-position
sum, and 155 on a large one, where k is 512, and at 220 bits it is 244 and 266. What they reveal depends on the
statement, and a secret column of bits is the worst case, since there the leak is linear over GF(2). We measured on
zero-knowledge proofs of 2^10 rows under `Config::prod()`, made in process by prover v0.17 on the development tree
after v0.39, which carries the same split. From the bytes of one real Fibonacci proof, at k = 256, l = 100 and
t = 155, the 151 distinct values of `s_lo(x)` lie in the 100-dimensional span of its data positions, where uniform
values would fill the space, and a few hundred field operations recover all 100 per-position sums. At fixed
challenges one proof of a 1,024-bit secret column gave up all 1,024 bits, and two witnesses of `X·Y = 0`, one with
`X` random and `Y` zero and one the reverse, were told apart from their openings.

The quadratic test opened products of the triples' filler cells the same way, a nonlinear leak of the wires that we
did not measure. The split cost no soundness, since every mask row sat under the interleaved test, and it escaped
our hiding suite, whose simulator drew the opened low rows uniform while no test read the openings and the responses
together. It shipped in v0.34 with the first masked product responses. Ligero commits one mask per test in the
larger code and does not leak this way, and the split was ours.

## The forgery

The forgery came from a batch whose first weight was 1. Since v0.35 the linear test has weighed its affine rows by a
tensor of `m = ⌈log2 rows⌉` challenges `r_1, …, r_m`, where v0.34 drew one challenge for each row, and row i takes
the product of the challenges at the bits set in i,

```
s_i = ∏_{j ∈ bits(i)} r_j,    s_0 = 1.
```

The verifier accepts when the response sums over `W` to the batched target. With `σ = Σ_{ζ ∈ W} u_lin(ζ)` the sum
of the linear mask and `v_i = b_i − a_i · x` the residual of row i, that condition reads

```
σ = Σ_i s_i · v_i.
```

The prover writes `σ` into the mask before any `r_j` exists, and no other check reads it. A statement wrong only in
its first row has `v_0 = Δ ≠ 0` and every other residual zero, the right side is then `Δ` for every challenge, and a
prover that writes `σ = Δ` passes every time.

The first row belongs to the first table in the proof's order, the first chiplet or, in a program without chiplets,
the main table. When that table has no product level, the row is its whole final ZeroCheck check, its constraints,
boundary values, public inputs and bus terms together, and a prover that runs its own sumcheck can push an error in
any of them into that row. With product levels the row is the first level's left operand. We forged a one-table
program whose trace holds 7 in every row against a boundary that claims 8 in its first row, and the verifier
accepted the proof.

The reach goes past the first table. Its claimed bus sums enter that row through the ZeroCheck's initial claim, and
they also enter the program's bus sums, which must cancel. A prover that shifts one of them to cancel an imbalance
anywhere on a bus passes the bus check and pushes the shift into the first row. When the first table has no product
level, every Permutation relation of the program is then unproven if the table carries a Permutation column, and
every Lookup relation it takes part in. This follows from the same algebra, and we have not run it as a forgery.

The tensor came as a performance change, and its written bound was the Schwartz–Zippel lemma for the batch against
zero,

```
Pr[ Σ_i s_i · v_i = 0 ] ≤ m / |F|    when some v_i ≠ 0,
```

while the test compares the batch with `σ`. When only `v_0` is nonzero the batch is the constant `v_0`, which no
challenge moves, and the prover sets `σ` to it. Our rejection tests ran the honest prover on violating witnesses, and the honest
prover writes `σ = 0`, which made each of those tests reject for a reason a cheating prover does not share.

## How we found out

Both defects came out of one piece of work on the outer argument. v0.39 shipped on 17 November 2026 with no finding,
and two days later a correction to our notes recorded that no document proved the outer argument sound or
zero-knowledge as shipped. On 27 November we opened the work to derive both from the code, term by term. On
28 November the derivation reached the three tests and the opening and found every opening handing over both rows of
each product mask. A probe on the production row builders confirmed it the same day, the measurements above
followed, and the fix was designed and approved before the day ended.

The forgery surfaced on 29 November in a security review of that fix, run before it was committed. The review read
the linear batch in the code against the soundness terms we had just written into our notes, and those notes printed
the bound from v0.35. That bound applies Schwartz–Zippel to the batch alone, while the test compares the batch with a
sum the prover writes, and the first weight was 1. The checklist that review runs already carried the rule of the
v0.38 postmortem that "a constant looks the same at every point", but named it for two batches, the ZeroCheck's and
the pool's, and this was a third. We ran the forgery the same day, and the verifier accepted it.

## The fix

Three changes close the two defects. The masks of the linear and quadratic tests become rows of `RS[n, 2k]`,
committed as their 2k values on a domain twice the size of `W`. The linear mask is uniform with zero sum on `W`, the
quadratic mask is uniform and zero on the data positions, and a third row is a uniform blind `β`. Each test reads its
mask as one value a column, which leaves no second row for an opening to hand over.

The masks get an interleaved test of their own. After the data rows' test, `outer_r_data` and `outer_w_data`, the
verifier draws two weights `γ_1, γ_2` with `outer_r_mask` and reads `w = β + γ_1 · u_lin + γ_2 · u_quad` of degree
below 2k as `outer_w_mask`, which puts every committed row under one proximity test, as Ligero's soundness argument
assumes. Its query term at the distance `e = (n − 2k)/2` is `((n + 2k)/2n)^t`, which at rate 1/16 is `(9/16)^t`,
`2^−128.7` at the 155 queries of 128 bits and `2^−220.8` at the 266 of 220 bits, and the estimator charged it already.

The linear test draws one more `outer_r_lin`, a scale `ρ`, and weighs row i by `ρ · s_i`. Acceptance then needs
`σ = ρ · S(r)` with `S(r) = Σ_i s_i · v_i`, and for `(σ, S) ≠ (0, 0)` the polynomial `ρ · S(r) − σ` is nonzero of
degree at most `m + 1`, which bounds the error by

```
(⌈log2 rows⌉ + 1) / |F|.
```

## What it cost

Zero-knowledge proofs grow by 1 to 6 percent across fifteen workloads, from ML-KEM and ML-DSA to fibonacci at 2^26,
since the masks' response adds 2k coefficients while each opened column carries one row fewer, and the scale adds a
challenge and no bytes. These are best of three on an Apple M3 Max with all cores, `std parallel blake3 table-math
public` and `Config::prod()`, the tracing public prover library v0.18 against v0.17. Base mode is unchanged.

## How the fix is checked

- The forged proof is rejected at the linear test, and with the constant first weight restored it verifies again.
  Armed on an honest witness, the forger changes nothing and the proof verifies.
- A mask committed outside `RS[n, 2k]` is rejected at the masks' interleaved test.
- A rank check writes the openings and the four responses as a linear map of the hidden values at fixed challenges
  and finds no direction beyond the public target, and it finds one when the old layout's low row is added back.
- The measurements above, rerun on the fixed prover in the suite, find the opened values spanning their full
  space, the two witnesses of `X·Y = 0` giving proofs in one span, the secret column giving up no bit, and no claim
  recoverable from a real proof beyond its public rows.
- The quadratic test compares its batch with a mask the prover fixes first as well, and a forgery that breaks an
  unused triple and writes its residual into that mask is rejected. With that triple's weight forced to 1 it
  verifies.
- On the shipped builders, a filler direction that keeps the whole view moves every unopened leaf of the three
  trees, at 128 and 220 bits.
- The transcript absorbs all four responses before it draws the queries.
- 1,347 tests in hekate, run through the rebuilt prover library, and 289 in the prover pass.

## What changes for integrators

The fix leaves circuits, the circuit API and `program_id` as they are, and every zero-knowledge proof is made again.
A verifier outside this workspace that replays the outer argument draws `outer_r_data` and `outer_r_mask` after the
AUX root and one more `outer_r_lin`, and reads `data_interleaved` and `mask_interleaved` in wire format 10 where it
read one interleaved response.

## What this release does not promise

Upgrading does not reach a proof made or accepted under v0.34 to v0.39. The outer argument's soundness and hiding are
derived term by term in our notes and pinned by the tests above, and their written proof is still to come. This
workspace has not had an independent audit.

## Coverage

The earlier postmortems are [v0.38](postmortem-0.38.md), [v0.37](postmortem-0.37.md), [v0.36](postmortem-0.36.md),
[v0.35](postmortem-0.35.md), [v0.34](postmortem-0.34.md), [v0.33](postmortem-0.33.md) and
[v0.32](postmortem-0.32.md). This one covers `hekate-core`, `hekate-program`, `hekate-verifier` and `hekate-sdk`, all
open, and the closed prover, which reaches users as a signed shared library rebuilt for this fix.

## For other implementers

Commit each mask in the code its response needs. A mask split into two rows of a smaller code is opened twice at
every column, and the half the verifier never needed carries the data.

Judge hiding on the whole view at once. Values that each look uniform can still fix the data together, and our
suite passed the split masks because it drew the opened low rows uniform and never read them beside the responses.

Give every weight of a batch a fresh challenge when the batch is compared with a value the prover fixed first. A
tensor of challenges saves draws, but its first weight `s_0` is 1, and a constant weight hands that row's error to
whatever the prover wrote. One more challenge multiplied into every weight closes it at the cost of one draw.

Test rejection with a cheating prover. Run on a wrong witness, the honest one still commits a zero mask sum, and no
test built on it reaches the value a forger would choose.

Carry a rule to every place its shape occurs. The v0.38 postmortem stated this one for two batches, and the third
waited for a review that took it there.