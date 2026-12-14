-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Sat
public import Hekate.Preimage

/-!
# The Keccak chiplet

A statement about a program that calls Keccak-f[1600] through hekate's `KeccakChiplet` must name
the table the chiplet adds to the program, and this file defines it: `table blocks`, the chiplet
of `blocks` permutations as the verifier reads it. `ChipletDef::from_air` copies that table from
the chiplet's `Air` implementation, and each part below transcribes the item it comes from.

The chiplet keeps one permutation in a block of 25 rows: the state before each of the 24 rounds,
then the output. Its committed columns are the state's 25 lanes, a round word and two selectors,
and its expander reads them as 1659 virtual columns: the 1600 state bits, 32 round bits, the lanes
again whole for the bus, and the selectors. Cadences of stride 25 over the blocks pin the round
selector to the round rows, the input and output selector to each block's first and last rows,
and one round bit to each round's row. On a round row the constraints make every bit of the next
row the round's output bit: χ of θ of the current state, read through ρ and π, plus ι's constant
from the round bits. The bus endpoint answers each block twice, on its first row with the input
and on its last with the output, each emit with its rank.

The arena is this file's own: it shares each column parity and each θ bit as
hekate's does, in another order, and its roots are hekate's as polynomials in the
cells, which the package's `Cross.lean` checks on a program hekate's code writes.
Its nodes sit in sections at fixed offsets, which lets `HekateKeccak.Computes`
name the node at each index and prove that the table computes Keccak-f[1600].
-/

@[expose] public section

namespace HekateKeccak

open Hekate

/-- `hekate_keccak::KeccakChiplet::BUS_ID`. -/
def busId : String := "keccak_link"

/-- `hekate_keccak::KeccakChiplet::BLOCK_ROWS`: the 24 round rows, then the output row. -/
def blockRows : ℕ := 25

/-- `hekate_keccak::KeccakChiplet::ROUND_CONSTANTS`, FIPS 202 §3.2.5, round 0 first. -/
def iotaConstants : List ℕ :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `hekate_keccak::KeccakChiplet::RHO_OFFSETS`, FIPS 202 §3.2.2: lane `(x, y)`'s rotation. -/
def rhoOffsets (x y : ℕ) : ℕ :=
  (([[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56],
    [27, 20, 39, 8, 14]] : List (List ℕ))[x]?.bind (·[y]?)).getD 0

/-- `hekate_keccak::KeccakChiplet::get_bit_col`: bit `z` of lane `(x, y)`, among the state's 1600
bits, which open the virtual layout. -/
def getBitCol (x y z : ℕ) : ℕ := (y * 5 + x) * 64 + z

/-- `hekate_keccak::KeccakChiplet::get_round_col`: round `r`'s bit, among the 32 after the state's
bits. -/
def getRoundCol (r : ℕ) : ℕ := 1600 + r

/-- `hekate_keccak::KeccakChiplet::get_lane_col`: lane `(x, y)` whole, among the 25 after the round
bits. -/
def getLaneCol (x y : ℕ) : ℕ := 1632 + (y * 5 + x)

/-- `hekate_keccak::KeccakColumns`'s round selector, after the lanes. -/
def sRound : ℕ := 1657

/-- `hekate_keccak::KeccakColumns`'s last column, selecting each block's input and output rows. -/
def sInOut : ℕ := 1658

/-- `hekate_keccak::KeccakChiplet::physical_layout` over `hekate_keccak::PhysKeccakColumns`: the
25 lanes, the round word, the round selector and the input and output selector. -/
def physicalLayout : List ColumnType := List.replicate 25 .b64 ++ [.b32, .bit, .bit]

/-- `hekate_keccak::KeccakChiplet::expand_into` at physical column 0, as
`hekate_keccak::KeccakChiplet::virtual_expander` calls it: each lane and the round word into bits,
the lanes again whole, then the selectors. -/
def builders : List Preimage.Entry :=
  [.expandBits 25 .b64, .expandBits 1 .b32, .reusePassThrough 0 25 .b64, .controlBits 2]

/-- The expander the builders make, each fresh entry at the next physical column. -/
def expander : Expander := ⟨Preimage.compile 0 builders⟩

/-- The virtual columns the expander makes, in order. -/
def virtualLayout : List ColumnType :=
  expander.entries.flatMap fun e => Preimage.virtualColumns e.kind

/-- `hekate_keccak::KeccakChiplet::fixed_columns` for `blocks` permutations: the round selector,
the input and output selector, then the 32 round bits, each a cadence of one value per row of a
block, repeated over the blocks from row 0. -/
def fixedColumns (blocks : ℕ) : List FixedColumn :=
  let rounds := iotaConstants.length
  let shape (on : ℕ → Bool) : FixedShape :=
    .cadence blockRows blocks 0 ((List.range blockRows).map fun off => if on off then 1 else 0)
  ⟨sRound, shape fun off => decide (off < rounds)⟩ ::
    ⟨sInOut, shape fun off => off == 0 || off == blockRows - 1⟩ ::
    (List.range 32).map fun r => ⟨getRoundCol r, shape fun off => decide (r < rounds) && off == r⟩

/-- `hekate_keccak::KeccakChiplet::linking_spec`: what `hekate_program::permutation::Service::spec`
builds for `Service::respond` on the schema `hekate_keccak::KeccakChiplet::service` declares, the
25 lanes in order and then the response's rank, under the input and output selector, with no
receive selector (`hekate_program::permutation::PermutationCheckSpec::new`). -/
def linkingSpec : BusSpec where
  kind := .permutation
  sources := ((List.range 25).map fun lane => .column (getLaneCol (lane % 5) (lane / 5))) ++
    [.emitRank .response]
  selector := some sInOut
  recvSelector := none

namespace Arena

/-- Where the round selector sits, first in the arena. -/
def selector : ℕ := 0

/-- Where the state's 1600 bits on the current row start, after the round selector. -/
def bits : ℕ := 1

/-- Where the state's 1600 bits on the next row start. -/
def nexts : ℕ := 1601

/-- Where the 24 round bits start. -/
def rounds : ℕ := 3201

/-- Where the 320 column parities start, one per column and depth. -/
def parities : ℕ := 3225

/-- Where θ's 1600 outputs start, one per state bit. -/
def thetas : ℕ := 3545

/-- Where χ's 1600 products start. -/
def products : ℕ := 5145

/-- Where the 1600 roots' bodies start. -/
def bodies : ℕ := 6745

/-- Where the 1600 roots start. -/
def roots : ℕ := 8345

/-- The arena's length. -/
def size : ℕ := 9945

/-- χ's input at `(x, y, z)`: θ's output at the bit π and ρ move there, FIPS 202 §3.2.2 and
§3.2.3, as `hekate_keccak::KeccakChiplet::constraint_ast` reads it. -/
def chiIn (x y z : ℕ) : ℕ :=
  thetas + getBitCol ((x + 3 * y) % 5) x ((z + 64 - rhoOffsets ((x + 3 * y) % 5) x) % 64)

/-- The round bits ι adds to bit `z` of lane `(x, y)`: on lane `(0, 0)`, those of the rounds whose
constant has bit `z`. -/
def flips (x y z : ℕ) : List ℕ :=
  if x = 0 ∧ y = 0 then
    ((List.range iotaConstants.length).filter fun r =>
      (iotaConstants[r]?.getD 0).testBit z).map (rounds + ·)
  else []

/-- Node `i`, by section: the round selector; the state's bit `c` on the current row, then on the
next; the round bits; the parity of column `x` at depth `z`, at `x · 64 + z`; θ's output at state
bit `c`, the bit plus the parities of `(x - 1, z)` and `(x + 1, z - 1)`; χ's product at `c`; the
body of `c`'s root, the next row's bit plus χ's output plus the flips; and the root, the round
selector times its body. -/
def node (i : ℕ) : ConstraintExpr GF256 :=
  if i < bits then .cell ⟨sRound, false⟩
  else if i < nexts then .cell ⟨i - bits, false⟩
  else if i < rounds then .cell ⟨i - nexts, true⟩
  else if i < parities then .cell ⟨getRoundCol (i - rounds), false⟩
  else if i < thetas then
    .sum ((List.range 5).map fun y =>
      bits + getBitCol ((i - parities) / 64) y ((i - parities) % 64))
  else if i < products then
    .sum [bits + (i - thetas),
      parities + ((i - thetas) / 64 % 5 + 4) % 5 * 64 + (i - thetas) % 64,
      parities + ((i - thetas) / 64 % 5 + 1) % 5 * 64 + ((i - thetas) % 64 + 63) % 64]
  else if i < bodies then
    .mul (chiIn (((i - products) / 64 % 5 + 1) % 5) ((i - products) / 64 / 5) ((i - products) % 64))
      (chiIn (((i - products) / 64 % 5 + 2) % 5) ((i - products) / 64 / 5) ((i - products) % 64))
  else if i < roots then
    .sum ([nexts + (i - bodies),
      chiIn ((i - bodies) / 64 % 5) ((i - bodies) / 64 / 5) ((i - bodies) % 64),
      chiIn (((i - bodies) / 64 % 5 + 2) % 5) ((i - bodies) / 64 / 5) ((i - bodies) % 64),
      products + (i - bodies)] ++
      flips ((i - bodies) / 64 % 5) ((i - bodies) / 64 / 5) ((i - bodies) % 64))
  else .mul selector (bodies + (i - roots))

end Arena

/-- `hekate_keccak::KeccakChiplet::constraint_ast`: the parity of column `x` at depth `z` sums its
five bits, θ adds the parities of `(x - 1, z)` and `(x + 1, z - 1)` to each bit, and χ reads θ's
output through π and ρ, FIPS 202 §3.2.1 to §3.2.4. Each root holds on the round rows, under
`hekate_program::constraint::builder::ConstraintSystem::assert_zero_when`: the next row's bit
`(x, y, z)` plus χ's output, plus on lane `(0, 0)` the bits of the rounds whose constant has bit
`z`, which add ι's constant. -/
def constraintAst : ConstraintAst GF256 :=
  ⟨((List.range Arena.size).map Arena.node).toArray, (List.range 1600).map (Arena.roots + ·)⟩

/-- `hekate_program::chiplet::ChipletDef::from_air` on `hekate_keccak::KeccakChiplet::new` for
`blocks` permutations, as the verifier reads it: the chiplet declares no boundary, and its one bus
is the one `hekate_keccak::KeccakChiplet::permutation_checks` gives. -/
def table (blocks : ℕ) : Table where
  layout := physicalLayout
  virtualLayout := virtualLayout
  expander := some expander
  ast := constraintAst
  boundaries := []
  fixed := fixedColumns blocks
  buses := [(busId, linkingSpec)]

end HekateKeccak
