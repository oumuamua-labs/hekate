-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Sat
public import Hekate.Preimage
public import HekateGadgets.ExpForm
public import HekateGadgets.IntArith.Range

/-!
# The modmul chiplet

Programs that verify RSA signatures, compute over the Pallas field or multiply wide
integers send their products to hekate's `ModmulChiplet` and rely on its table for
the results. This file writes that table in Lean as `table params calls`, with every
column, constraint, pinned selector and bus endpoint in the order of `ModmulChiplet::new`.
`HekateGadgets.Modmul.Multiplies` proves from it that every call the table answers carries
X·Y mod M for nonzero M when the table reduces, and the whole product X·Y when it does not.
-/

@[expose] public section

namespace HekateGadgets.Modmul

open Hekate Coords IntArith

/-! ## Parameters -/

/-- The source of a table's modulus (`hekate_gadgets::chiplets::modmul::Modulus`), fixed in its
constraints, sent by each call on the bus, or none when the result holds the whole product. -/
inductive Modulus where
  | fixed (words : List ℕ)
  | onBus
  | unreduced
deriving DecidableEq

/-- `hekate_gadgets::chiplets::modmul::ModmulParams`, the name, bus, operand words, digit and limb
widths, limbs per row, degree bound and modulus each modmul table is built from. -/
structure Params where
  name : String
  busId : String
  words : ℕ
  digitBits : ℕ
  limbDigits : ℕ
  limbsPerRow : ℕ
  degree : ℕ
  modulus : Modulus
deriving DecidableEq

/-- Products modulo public 2048-bit moduli, a call to 22
rows (`hekate_gadgets::chiplets::modmul::RSA_2048`). -/
def rsa2048 : Params := ⟨"ModmulRsa2048", "modmul_rsa2048", 64, 24, 4, 1, 5, .onBus⟩

/-- Products modulo public 3072-bit moduli, a call to 48
rows (`hekate_gadgets::chiplets::modmul::RSA_3072`). -/
def rsa3072 : Params := ⟨"ModmulRsa3072", "modmul_rsa3072", 96, 32, 2, 1, 5, .onBus⟩

/-- Products modulo public 4096-bit moduli, a call to 43
rows (`hekate_gadgets::chiplets::modmul::RSA_4096`). -/
def rsa4096 : Params := ⟨"ModmulRsa4096", "modmul_rsa4096", 128, 16, 6, 1, 5, .onBus⟩

/-- The Pallas base prime in little-endian 32-bit words
(`hekate_gadgets::chiplets::modmul::PALLAS_P_MODULUS`). -/
def pallasPModulus : List ℕ :=
  [0x00000001, 0x992d30ed, 0x094cf91b, 0x224698fc, 0x00000000, 0x00000000, 0x00000000,
    0x40000000]

/-- The Pallas scalar prime in little-endian 32-bit words
(`hekate_gadgets::chiplets::modmul::PALLAS_Q_MODULUS`). -/
def pallasQModulus : List ℕ :=
  [0x00000001, 0x8c46eb21, 0x0994a8dd, 0x224698fc, 0x00000000, 0x00000000, 0x00000000,
    0x40000000]

/-- Products modulo the Pallas base prime, a call to each
row (`hekate_gadgets::chiplets::modmul::PALLAS_P`). -/
def pallasP : Params :=
  ⟨"ModmulPallasP", "modmul_pallas_p", 8, 32, 2, 4, 9, .fixed pallasPModulus⟩

/-- Products modulo the Pallas scalar prime, a call to each
row (`hekate_gadgets::chiplets::modmul::PALLAS_Q`). -/
def pallasQ : Params :=
  ⟨"ModmulPallasQ", "modmul_pallas_q", 8, 32, 2, 4, 9, .fixed pallasQModulus⟩

/-- Whole products of 32-bit operands, one call to each
row (`hekate_gadgets::chiplets::modmul::PRODUCT_64`). -/
def product64 : Params := ⟨"ModmulProduct64", "modmul_product64", 1, 16, 2, 1, 9, .unreduced⟩

/-- Whole products of 384-bit operands, one call to each
row (`hekate_gadgets::chiplets::modmul::PRODUCT_768`). -/
def product768 : Params :=
  ⟨"ModmulProduct768", "modmul_product768", 12, 24, 4, 4, 9, .unreduced⟩

/-- Whole products of 3,520-bit operands, one call to each
row (`hekate_gadgets::chiplets::modmul::PRODUCT_7040`). -/
def product7040 : Params :=
  ⟨"ModmulProduct7040", "modmul_product7040", 110, 24, 4, 37, 9, .unreduced⟩

/-- Exponent of the bound 2¹²⁷ that every column relation stays below, under the order of G
(`hekate_gadgets::chiplets::modmul::RELATION_BITS`). -/
def relationBits : ℕ := 127

/-- The fewest rows a table takes (`hekate_gadgets::chiplets::modmul::MIN_ROWS`). -/
def minRows : ℕ := 2

/-- The most rows a table takes (`hekate_gadgets::chiplets::modmul::MAX_ROWS`). -/
def maxRows : ℕ := 2 ^ 24

/-- Words of each call's result, twice the operand words when the table
does not reduce (`hekate_gadgets::chiplets::modmul::result_words`). -/
def resultWords (p : Params) : ℕ :=
  match p.modulus with
  | .unreduced => 2 * p.words
  | .fixed _ | .onBus => p.words

/-! ## Geometry -/

/-- The largest number `bits` bits hold, capped at 128 bits
as in a `u128` (`hekate_gadgets::chiplets::modmul::mask`). -/
def mask (bits : ℕ) : ℕ := 2 ^ min bits 128 - 1

/-- The bits a number takes, as `u128::BITS` less its leading zeros counts them. -/
def bitWidth (n : ℕ) : ℕ := if n = 0 then 0 else n.log2 + 1

/-- The bit length of the integer little-endian words spell
(`hekate_gadgets::chiplets::modmul::bigint::bit_length`). -/
def bitLength (words : List ℕ) : ℕ := bitWidth (limbsValue words)

/-- Bits `start` to `start + len` of the integer the words spell, which cut
a fixed modulus into limbs (`hekate_gadgets::chiplets::modmul::bigint::bits`). -/
def bits (words : List ℕ) (start len : ℕ) : ℕ := limbsValue words / 2 ^ start % 2 ^ min len 128

/-- The words of the integer less `borrow`, a word that runs below zero borrowing from the next,
as `hekate_gadgets::chiplets::modmul::Geometry::new` takes `r_max = M − 1` from the modulus. -/
def decrement : List ℕ → ℕ → List ℕ
  | [], _ => []
  | w :: ws, borrow =>
    if borrow ≤ w then (w - borrow) :: decrement ws 0 else (2 ^ 32 - 1) :: decrement ws 1

/-- The bits of a `total`-bit integer that fall in piece `index` when pieces take `piece` bits,
which sizes each digit and limb (`hekate_gadgets::chiplets::modmul::Geometry::present`). -/
def present (total piece index : ℕ) : ℕ := min (total - piece * index) piece

/-- How many entries a list has up to its last nonzero one, as
`rposition` finds the highest limb of a fixed modulus in use. -/
def lastNonzero (l : List ℕ) : ℕ := l.length - (l.reverse.takeWhile fun v => v == 0).length

/-- Width of carry coordinate cells, the largest of 8, 16 and 32 dividing the digit width, which
on admitted widths is the code's `1 << digit.trailing_zeros().min(5)`. -/
def coordWidth (digit : ℕ) : ℕ := if digit % 32 = 0 then 32 else if digit % 16 = 0 then 16 else 8

/-- A `u128` sum or product, none past 128 bits, where `checked_add` and `checked_mul` refuse it. -/
def checked (v : ℕ) : Option ℕ := if v < 2 ^ 128 then some v else none

/-- How a table lays out its calls, several rows to a call when calls carry their
modulus and a call to each row otherwise (`hekate_gadgets::chiplets::modmul::Shape`). -/
inductive Shape where
  | single
  | systolic
deriving DecidableEq

/-- The widths and counts that every column, constant and root of
a table derives from (`hekate_gadgets::chiplets::modmul::Geometry`). -/
structure Geometry where
  shape : Shape
  words : ℕ
  digit : ℕ
  limbDigits : ℕ
  limb : ℕ
  limbWords : ℕ
  limbs : ℕ
  rowsPerCall : ℕ
  degree : ℕ
  reduces : Bool
  modulus : List ℕ
  modulusLimbs : List ℕ
  rMax : List ℕ
  rWords : ℕ
  qWords : ℕ
  qBits : ℕ
  yDigits : ℕ
  qDigits : ℕ
  rDigits : ℕ
  columns : ℕ
  slots : ℕ
  carryBits : ℕ
  coordBits : ℕ

namespace Geometry

/-- The operand width in bits (`hekate_gadgets::chiplets::modmul::Geometry::width`). -/
def width (g : Geometry) : ℕ := 32 * g.words

/-- The bits of y in digit `j` (`hekate_gadgets::chiplets::modmul::Geometry::y_digit_bits`). -/
def yDigitBits (g : Geometry) (j : ℕ) : ℕ := present g.width g.digit j

/-- The bits of q in digit `j` (`hekate_gadgets::chiplets::modmul::Geometry::q_digit_bits`). -/
def qDigitBits (g : Geometry) (j : ℕ) : ℕ := present g.qBits g.digit j

/-- The bits of r in digit `k` (`hekate_gadgets::chiplets::modmul::Geometry::r_digit_bits`). -/
def rDigitBits (g : Geometry) (k : ℕ) : ℕ := present (32 * g.rWords) g.digit k

/-- The bits of x in limb `i`, and of M when calls carry it
(`hekate_gadgets::chiplets::modmul::Geometry::limb_bits`). -/
def limbBits (g : Geometry) (i : ℕ) : ℕ := present g.width g.limb i

/-- Maximum of limb `i` of M, the limb when M is fixed, all its bits when calls carry M and 0 when
the table does not reduce (`hekate_gadgets::chiplets::modmul::Geometry::modulus_limb_max`). -/
def modulusLimbMax (g : Geometry) (i : ℕ) : ℕ :=
  match g.modulusLimbs[i]? with
  | some limb => limb
  | none => if g.reduces ∧ g.modulus = [] then mask (g.limbBits i) else 0

/-- Largest values the products of x and y, and of M and q with r's digit, give column `k`, none
past 128 bits (`hekate_gadgets::chiplets::modmul::Geometry::bound_carries`). -/
def columnSides (g : Geometry) (k : ℕ) : Option (ℕ × ℕ) :=
  ((List.range g.limbs).takeWhile fun i => g.limbDigits * i ≤ k).foldlM
    (fun (a, b) i => do
      let j := k - g.limbDigits * i
      let a ← if j < g.yDigits then
          checked (mask (g.limbBits i) * mask (g.yDigitBits j)) >>= fun t => checked (a + t)
        else pure a
      let b ← if j < g.qDigits then
          checked (g.modulusLimbMax i * mask (g.qDigitBits j)) >>= fun t => checked (b + t)
        else pure b
      pure (a, b))
    (0, mask (g.rDigitBits k))

/-- Carry width, one bit past the largest carry any column passes on, none when some column
relation could reach 2¹²⁷ (`hekate_gadgets::chiplets::modmul::Geometry::bound_carries`). -/
def boundCarries (g : Geometry) : Option ℕ := do
  let (sides, carry) ← (List.range g.columns).foldlM
    (fun (sides, carry) k => do
      let (a, b) ← g.columnSides k
      let value ← checked (max a b + carry)
      pure (sides ++ [max a b], max carry (value / 2 ^ g.digit)))
    (([] : List ℕ), 0)
  let carryBits := bitWidth carry + 1
  if relationBits < carryBits + g.digit then failure
  let reach ← checked (2 ^ (carryBits - 1) * (2 ^ g.digit + 1))
  if sides.all fun side => side + reach < 2 ^ relationBits then pure carryBits else failure

/-- The type of the cells that hold a carry's coordinates
(`hekate_gadgets::chiplets::modmul::Geometry::coord_type`). -/
def coordType (g : Geometry) : ColumnType :=
  if g.coordBits = 8 then .b8 else if g.coordBits = 16 then .b16 else .b32

/-- The coordinate cells one carry takes, 128 bits over the coordinate
width (`hekate_gadgets::chiplets::modmul::Geometry::coords`). -/
def coords (g : Geometry) : ℕ := 128 / g.coordBits

/-- Calls that `rows` rows serve, one per full slot of `rows_per_call` rows, less one when the rows
end mid-slot (`hekate_gadgets::chiplets::modmul::Geometry::usable_calls`). -/
def usableCalls (g : Geometry) (rows : ℕ) : ℕ :=
  if rows % g.rowsPerCall = 0 then rows / g.rowsPerCall else rows / g.rowsPerCall - 1

/-- Geometry of `p`, none where `hekate_gadgets::chiplets::modmul::Geometry::new` refuses `p` for
widths, digits, limbs, degree or modulus out of range or column relations that could reach 2¹²⁷. -/
def new (p : Params) : Option Geometry := do
  if p.words = 0 ∨ 1024 < p.words then failure
  let width := 32 * p.words
  let digit := p.digitBits
  let limb := p.limbDigits * digit
  if ¬(8 ≤ digit ∧ digit ≤ 32) ∨ digit % 8 ≠ 0 then failure
  if p.limbDigits = 0 ∨ limb % 32 ≠ 0 ∨ 96 < limb then failure
  if p.degree < 5 ∨ 13 < p.degree ∨ p.degree % 2 = 0 then failure
  let limbs := (width + limb - 1) / limb
  if p.limbsPerRow = 0 ∨ limbs % p.limbsPerRow ≠ 0 then failure
  let rowsPerCall := limbs / p.limbsPerRow
  let shape ← match rowsPerCall, p.modulus with
    | 1, .fixed _ | 1, .unreduced => some Shape.single
    | _ + 2, .onBus => if p.limbsPerRow = 1 then some Shape.systolic else none
    | _, _ => none
  let modulus ← match p.modulus with
    | .fixed ws => if ws.length = p.words then some ws else none
    | .onBus | .unreduced => some []
  let qBits ← match p.modulus with
    | .fixed _ =>
      if bitLength modulus < 2 then none else some (2 * width + 1 - bitLength modulus)
    | .onBus => some (width + 1)
    | .unreduced => some 0
  let modulusLimbs := match p.modulus with
    | .fixed _ => (List.range limbs).map fun i => bits modulus (limb * i) limb
    | .onBus | .unreduced => []
  let rWords := resultWords p
  let yDigits := (width + digit - 1) / digit
  let qDigits := (qBits + digit - 1) / digit
  let rDigits := (32 * rWords + digit - 1) / digit
  let slots := max yDigits qDigits
  let mLimbs := match p.modulus with
    | .fixed _ => lastNonzero modulusLimbs
    | .onBus => limbs
    | .unreduced => 0
  let aTop := p.limbDigits * (limbs - 1) + yDigits - 1
  let top := if mLimbs = 0 then aTop else max aTop (p.limbDigits * (mLimbs - 1) + qDigits - 1)
  let tail := slots - p.limbDigits
  if shape = .systolic ∧ tail < p.limbDigits then failure
  if shape = .systolic ∧ p.limbDigits * rowsPerCall < tail then failure
  let g : Geometry := {
    shape := shape
    words := p.words
    digit := digit
    limbDigits := p.limbDigits
    limb := limb
    limbWords := limb / 32
    limbs := limbs
    rowsPerCall := rowsPerCall
    degree := p.degree
    reduces := p.modulus != .unreduced
    modulus := modulus
    modulusLimbs := modulusLimbs
    rMax := decrement modulus 1
    rWords := rWords
    qWords := (qBits + 31) / 32
    qBits := qBits
    yDigits := yDigits
    qDigits := qDigits
    rDigits := rDigits
    columns := max top (rDigits - 1) + 1
    slots := slots
    carryBits := 0
    coordBits := coordWidth digit }
  let carryBits ← g.boundCarries
  pure { g with carryBits := carryBits }

end Geometry

/-! ## Constants -/

/-- An element of GF(2¹²⁸) raised to 2^k on its coordinates,
by `k mod 128` squarings as hekate-math's `frobenius` raises it. -/
def frobenius (x k : ℕ) : ℕ := (fun y => mul128 y y)^[k % 128] x

/-- G^(2^t) in slot `t` on its coordinates, the power a bit of weight 2^t puts
into an exponent (`hekate_gadgets::atoms::exp_form::ExpBasis::tower_pow2`). -/
def pow2 : List ℕ := List.iterate (fun x => mul128 x x) (toNat generator) groupBits

/-- G^(−2^t) in slot `t`, the inverse of the slot of
`pow2`, which takes a bit's weight out of an exponent. -/
def npow2 : List ℕ := pow2.map inv128

/-- The field constants of a table's roots (`hekate_gadgets::chiplets::modmul::air::Consts`). -/
structure Consts where
  kappa : ℕ
  gBeta : ℕ
  frobGBeta : ℕ
  basis : List ℕ
  frobBasis : List ℕ
  fixedSteps : List (List ℕ)

/-- Field constants of geometry `g` (`hekate_gadgets::chiplets::modmul::air::Consts::new`), among
them the carry bias, its step between columns and the steps that subtract fixed modulus limbs. -/
def Consts.new (g : Geometry) : Consts :=
  let beta := g.carryBits - 1
  let basis := (List.range g.coords).map fun i => 2 ^ (g.coordBits * i)
  { kappa := mul128 (pow2.getD (beta + g.digit) 0) (npow2.getD beta 0)
    gBeta := pow2.getD beta 0
    frobGBeta := pow2.getD (beta + g.digit) 0
    basis := basis
    frobBasis := basis.map fun b => frobenius b g.digit
    fixedSteps := g.modulusLimbs.map fun limb =>
      if limb = 0 then [] else
        let inverse := ((List.range groupBits).filter fun t => limb.testBit t).foldl
          (fun acc t => mul128 acc (npow2.getD t 0)) 1
        (List.range g.digit).map fun s => frobenius inverse s ^^^ 1 }

/-! ## Columns -/

/-- Columns declared on `hekate_program::circuit::Circuit`, which make the table's layout and
expander, with `pending` the open run of `hekate_program::circuit::Circuit::columns`. -/
structure Circ where
  physical : List ColumnType
  numVirtual : ℕ
  pending : Option (ColumnType × ℕ)
  entries : List Preimage.Entry

namespace Circ

/-- The expander entry a closed run becomes, control bits for `Bit` columns and
pass-through columns otherwise (`hekate_program::circuit::Circuit::flush_run`). -/
def run : Option (ColumnType × ℕ) → List Preimage.Entry
  | none => []
  | some (.bit, count) => [.controlBits count]
  | some (ty, count) => [.passThrough count ty]

/-- The open run closed into its entry (`hekate_program::circuit::Circuit::flush_pending`). -/
def flush (c : Circ) : Circ := { c with pending := none, entries := c.entries ++ run c.pending }

/-- `count` new columns of type `ty`, read whole, with the first one's virtual index, joined
to the open run when it has their type (`hekate_program::circuit::Circuit::columns`). -/
def columns (count : ℕ) (ty : ColumnType) (c : Circ) : ℕ × Circ :=
  let grown := { c with
    physical := c.physical ++ List.replicate count ty
    numVirtual := c.numVirtual + count }
  (c.numVirtual, match c.pending with
    | some (t, n) =>
      if t = ty then { grown with pending := some (ty, n + count) }
      else { grown with pending := some (ty, count), entries := c.entries ++ run (some (t, n)) }
    | none => { grown with pending := some (ty, count) })

/-- `count` new columns whose bits the constraints read, with their first physical column
and their first bit's virtual column (`hekate_program::circuit::Circuit::expand_bits`). -/
def expandBits (count : ℕ) (storage : ColumnType) (c : Circ) : (ℕ × ℕ) × Circ :=
  let c := c.flush
  ((c.physical.length, c.numVirtual), { c with
    physical := c.physical ++ List.replicate count storage
    numVirtual := c.numVirtual + count * storage.width
    entries := c.entries ++ [.expandBits count storage] })

/-- Virtual columns that read the `count` committed columns from `start` whole, with
the first one's index (`hekate_program::circuit::Circuit::reuse_pass_through`). -/
def reusePassThrough (start count : ℕ) (storage : ColumnType) (c : Circ) : ℕ × Circ :=
  let c := c.flush
  (c.numVirtual, { c with
    numVirtual := c.numVirtual + count
    entries := c.entries ++ [.reusePassThrough start count storage] })

end Circ

/-- Words whose bits the constraints read and which the bus reads
whole (`hekate_gadgets::chiplets::modmul::layout::Words`). -/
structure Words where
  phys : ℕ
  count : ℕ
  bits : ℕ
  whole : ℕ

/-- The virtual column of bit `i`, counting from the first word's
lowest bit (`hekate_gadgets::chiplets::modmul::layout::Words::bit`). -/
def Words.bit (w : Words) (i : ℕ) : ℕ := w.bits + i

/-- The virtual columns that read the words whole, the ones a call's key holds. -/
def Words.cols (w : Words) : List ℕ := (List.range w.count).map (w.whole + ·)

/-- Words read only whole (`hekate_gadgets::chiplets::modmul::layout::Plain`). -/
structure Plain where
  phys : ℕ
  whole : ℕ
  count : ℕ

/-- A register of words whose first limb, its head, the constraints read in bits and
whose rest they read whole (`hekate_gadgets::chiplets::modmul::layout::Shift`). -/
structure Shift where
  head : Words
  tail : Plain

/-- The virtual column of bit `i` of the head, counting from its lowest bit
(`hekate_gadgets::chiplets::modmul::layout::Shift::bit`). -/
def Shift.bit (s : Shift) (i : ℕ) : ℕ := s.head.bit i

/-- The register's words read whole, the head's and then the rest's
(`hekate_gadgets::chiplets::modmul::layout::Shift::words`). -/
def Shift.cols (s : Shift) : List ℕ :=
  s.head.cols ++ (List.range s.tail.count).map (s.tail.whole + ·)

/-- A `Bit` column (`hekate_gadgets::chiplets::modmul::layout::Flag`). -/
structure Flag where
  col : ℕ
  phys : ℕ

/-- The quotient and the borrow chain of r < M, committed when the table
reduces (`hekate_gadgets::chiplets::modmul::layout::Reduction`). -/
structure Reduction where
  q : Words
  borrow : Words

/-- The committed columns of a table whose calls take a row each
(`hekate_gadgets::chiplets::modmul::layout::SingleCols`). -/
structure SingleCols where
  x : Words
  y : Words
  r : Words
  carry : Words
  reduction : Option Reduction
  emit : Flag

/-- The committed columns of a table whose calls span several rows, x, r and M in registers
that move one limb a row (`hekate_gadgets::chiplets::modmul::layout::SystolicCols`). -/
structure SystolicCols where
  y : Words
  q : Words
  x : Shift
  r : Shift
  m : Shift
  carry : Words
  borrow : Words
  bIn : Flag
  last : Flag
  emit : Flag
  idle : Flag

/-- The committed columns of either shape (`hekate_gadgets::chiplets::modmul::layout::Cols`). -/
inductive Cols where
  | single (c : SingleCols)
  | systolic (c : SystolicCols)

namespace Cols

/-- The selector column of the rows that answer the table's calls
(`hekate_gadgets::chiplets::modmul::layout::Layout::emit`). -/
def emit : Cols → Flag
  | single c => c.emit
  | systolic c => c.emit

/-- The columns a call's key reads, x, y, r and, when calls carry it,
M (`hekate_gadgets::chiplets::modmul::layout::Layout::bus_values`). -/
def busValues : Cols → List ℕ
  | single c => c.x.cols ++ c.y.cols ++ c.r.cols
  | systolic c => c.x.cols ++ c.y.cols ++ c.r.cols ++ c.m.cols

end Cols

namespace Decl

/-- `count` words declared to be read in bits and whole
(`hekate_gadgets::chiplets::modmul::layout::Decl::words`). -/
def words (count : ℕ) (c : Circ) : Words × Circ :=
  let ((phys, bits), c) := c.expandBits count .b32
  let (whole, c) := c.reusePassThrough phys count .b32
  (⟨phys, count, bits, whole⟩, c)

/-- `count` new words that the constraints and the bus read only whole
(`hekate_gadgets::chiplets::modmul::layout::Decl::plain`). -/
def plain (count : ℕ) (c : Circ) : Plain × Circ :=
  let phys := c.physical.length
  let (whole, c) := c.columns count .b32
  (⟨phys, whole, count⟩, c)

/-- A register of `words` words whose first `head` are read in
bits (`hekate_gadgets::chiplets::modmul::layout::Decl::shift`). -/
def shift (words head : ℕ) (c : Circ) : Shift × Circ :=
  let (h, c) := Decl.words head c
  let (t, c) := plain (words - head) c
  (⟨h, t⟩, c)

/-- A `Bit` column declared (`hekate_gadgets::chiplets::modmul::layout::Decl::flag`). -/
def flag (c : Circ) : Flag × Circ :=
  let phys := c.physical.length
  let (col, c) := c.columns 1 .bit
  (⟨col, phys⟩, c)

/-- The committed columns of each shape, declared in the order
of `hekate_gadgets::chiplets::modmul::layout::declare`. -/
def declare (g : Geometry) (c : Circ) : Cols × Circ :=
  match g.shape with
  | .single =>
    let (x, c) := Decl.words g.words c
    let (y, c) := Decl.words g.words c
    let (r, c) := Decl.words g.rWords c
    let (q, c) := if g.reduces then
        let (q, c) := Decl.words g.qWords c
        (some q, c)
      else (none, c)
    let (carry, c) := Decl.words (((g.columns - 1) * g.carryBits + 31) / 32) c
    let (reduction, c) := match q with
      | some q =>
        let (borrow, c) := Decl.words g.words c
        (some ⟨q, borrow⟩, c)
      | none => (none, c)
    let (emit, c) := flag c
    (.single ⟨x, y, r, carry, reduction, emit⟩, c)
  | .systolic =>
    let (y, c) := Decl.words g.words c
    let (q, c) := Decl.words g.qWords c
    let (x, c) := shift g.words g.limbWords c
    let (r, c) := shift g.words g.limbWords c
    let (m, c) := shift g.words g.limbWords c
    let (carry, c) := Decl.words ((2 * g.limbDigits * g.carryBits + 31) / 32) c
    let (borrow, c) := Decl.words g.limbWords c
    let (bIn, c) := flag c
    let (last, c) := flag c
    let (emit, c) := flag c
    let (idle, c) := flag c
    (.systolic ⟨y, q, x, r, m, carry, borrow, bIn, last, emit, idle⟩, c)

end Decl

/-! ## The plan -/

/-- A virtual column read on the current row, or with `next` on
the row after it (`hekate_gadgets::chiplets::modmul::air::Cell`). -/
structure Cell where
  col : ℕ
  next : Bool
deriving DecidableEq

/-- Column `col` on the current row (`hekate_gadgets::chiplets::modmul::air::here`). -/
def here (col : ℕ) : Cell := ⟨col, false⟩

/-- Column `col` on the next row (`hekate_gadgets::chiplets::modmul::air::next`). -/
def next (col : ℕ) : Cell := ⟨col, true⟩

/-- An affine form in the cells, a constant plus cells times constants, each constant
a GF(2¹²⁸) element on its coordinates (`hekate_gadgets::chiplets::modmul::air::Lin`). -/
structure Lin where
  constant : ℕ
  terms : List (Cell × ℕ)

namespace Lin

/-- The zero form (`hekate_gadgets::chiplets::modmul::air::Lin::zero`). -/
def zero : Lin := ⟨0, []⟩

/-- A constant form (`hekate_gadgets::chiplets::modmul::air::Lin::constant`). -/
def const (c : ℕ) : Lin := ⟨c, []⟩

/-- One cell (`hekate_gadgets::chiplets::modmul::air::Lin::cell`). -/
def cell (c : Cell) : Lin := ⟨0, [(c, 1)]⟩

/-- The cells from `start` weighted one to one by `weights`, which reads a carry's coordinate
cells as the element they hold (`hekate_gadgets::chiplets::modmul::air::Lin::coords`). -/
def coords (start : ℕ) (weights : List ℕ) : Lin :=
  ⟨0, weights.zipIdx.map fun (w, i) => (here (start + i), w)⟩

/-- The sum of two forms (`hekate_gadgets::chiplets::modmul::air::Lin::plus`). -/
def plus (a b : Lin) : Lin := ⟨a.constant ^^^ b.constant, a.terms ++ b.terms⟩

/-- A form times a constant (`hekate_gadgets::chiplets::modmul::air::Lin::scaled`). -/
def scaled (a : Lin) (by_ : ℕ) : Lin :=
  ⟨mul128 a.constant by_, a.terms.map fun (c, w) => (c, mul128 w by_)⟩

/-- One for a form that reads a cell and zero for a constant
(`hekate_gadgets::chiplets::modmul::air::Lin::degree`). -/
def degree (a : Lin) : ℕ := if a.terms = [] then 0 else 1

end Lin

/-- The step of a factor, a constant or a cell's value plus
one (`hekate_gadgets::chiplets::modmul::air::Step`). -/
inductive Step where
  | const (v : ℕ)
  | cell (c : Cell)

/-- The factor `1 + bit · step`, which on a bit is the step's base
raised to the bit (`hekate_gadgets::chiplets::modmul::air::Factor`). -/
structure Factor where
  bit : Cell
  step : Step

/-- An entry of a product, an affine form or a factor
(`hekate_gadgets::chiplets::modmul::air::Item`). -/
inductive Item where
  | lin (l : Lin)
  | factor (f : Factor)

/-- The degree an item adds to the product it enters
(`hekate_gadgets::chiplets::modmul::air::Item::degree`). -/
def Item.degree : Item → ℕ
  | .lin l => l.degree
  | .factor ⟨_, .const _⟩ => 1
  | .factor ⟨_, .cell _⟩ => 2

/-- The body a root adds to its out, none, a product of forms and factors, or a choice
between two forms by a gate bit (`hekate_gadgets::chiplets::modmul::air::Form`). -/
inductive Form where
  | linear
  | product (lins : List Lin) (factors : List Factor)
  | select (gate : Cell) (on off : Lin)

/-- A constraint `out + body = 0` on every row (`hekate_gadgets::chiplets::modmul::air::Root`). -/
structure Root where
  out : Lin
  form : Form

/-- What the builder carries, the circuit's columns and the roots
of the plan (`hekate_gadgets::chiplets::modmul::air::Builder`). -/
structure State where
  circ : Circ
  roots : List Root

def State.push (r : Root) (s : State) : State := { s with roots := s.roots ++ [r] }

/-- A new `B128` cell for an intermediate value the roots fix
(`hekate_gadgets::chiplets::modmul::air::Builder::fresh`). -/
def fresh (s : State) : Cell × State :=
  let (col, circ) := s.circ.columns 1 .b128
  (here col, { s with circ := circ })

/-- The root that sets `out` to the product of `lins` and `factors`
(`hekate_gadgets::chiplets::modmul::air::Builder::product`). -/
def product (out : Lin) (lins : List Lin) (factors : List Factor) (s : State) : State :=
  s.push ⟨out, .product lins factors⟩

/-- The root that sets `out` to `on` where `gate` is set and to `off`
elsewhere (`hekate_gadgets::chiplets::modmul::air::Builder::select`). -/
def select (out gate : Cell) (on off : Lin) (s : State) : State :=
  s.push ⟨Lin.cell out, .select gate on off⟩

def place : Item → List Lin → List Factor → List Lin × List Factor
  | .lin l, lins, factors => (lins ++ [l], factors)
  | .factor f, lins, factors => (lins, factors ++ [f])

/-- Loop of `hekate_gadgets::chiplets::modmul::air::Builder::fold`, which moves the running
product into its own cell before each item that would take it past degree `budget`. -/
def foldItems (budget : ℕ) :
    List Item → List Lin → List Factor → ℕ → State → (List Lin × List Factor) × State
  | [], lins, factors, _, s => ((lins, factors), s)
  | item :: items, lins, factors, used, s =>
    if budget < used + item.degree then
      let (cell, s) := fresh s
      let s := product (Lin.cell cell) lins factors s
      let (lins, factors) := place item [Lin.cell cell] []
      foldItems budget items lins factors (1 + item.degree) s
    else
      let (lins, factors) := place item lins factors
      foldItems budget items lins factors (used + item.degree) s

/-- The items of a product split into roots no higher than the table's degree,
the last part left open (`hekate_gadgets::chiplets::modmul::air::Builder::fold`). -/
def fold (g : Geometry) (head : List Lin) (items : List Item) (s : State) :
    (List Lin × List Factor) × State :=
  foldItems g.degree items head [] (head.map Lin.degree).sum s

/-- A fresh cell equal to the product of `head` and `items`
(`hekate_gadgets::chiplets::modmul::air::Builder::chain_cell`). -/
def chainCell (g : Geometry) (head : List Lin) (items : List Item) (s : State) : Cell × State :=
  let ((lins, factors), s) := fold g head items s
  let (cell, s) := fresh s
  (cell, product (Lin.cell cell) lins factors s)

/-- What a chain's product must equal, a carry's coordinate cells
or a form (`hekate_gadgets::chiplets::modmul::air::Out`). -/
inductive Out where
  | coords (start : ℕ)
  | check (l : Lin)

/-- The roots that make the product of `head` and `items` equal
`out` (`hekate_gadgets::chiplets::modmul::air::Builder::chain`). -/
def chain (g : Geometry) (k : Consts) (head : List Lin) (items : List Item) (out : Out)
    (s : State) : State :=
  let ((lins, factors), s) := fold g head items s
  match out with
  | .coords start => product (Lin.coords start k.basis) lins factors s
  | .check l => product l lins factors s

/-- Cells each the square of the one before, the tail of a Frobenius chain. -/
def squares : ℕ → Cell → State → List Cell × State
  | 0, _, s => ([], s)
  | n + 1, prev, s =>
    let (cell, s) := fresh s
    let s := product (Lin.cell cell) [Lin.cell prev, Lin.cell prev] [] s
    let (rest, s) := squares n cell s
    (cell :: rest, s)

/-- Cells z^(2^s) for s below the digit width, z the product that raises each base to its bit
(`hekate_gadgets::chiplets::modmul::air::Builder::frobenius_chain`). -/
def frobeniusChain (g : Geometry) (bits : List Cell) (bases : List ℕ) (s : State) :
    List Cell × State :=
  let items := (bits.zip bases).map fun (bit, base) => Item.factor ⟨bit, .const (base ^^^ 1)⟩
  let (first, s) := chainCell g [] items s
  let (rest, s) := squares (g.digit - 1) first s
  (first :: rest, s)

/-- Coordinate cells of carry G^c, c spelled by `carry_bits` bits of `w` from `offset`, and the
root that sets them (`hekate_gadgets::chiplets::modmul::air::Builder::carry`). -/
def carry (g : Geometry) (k : Consts) (w : Words) (offset : ℕ) (s : State) : ℕ × State :=
  let (start, circ) := s.circ.columns g.coords g.coordType
  let items := (List.range g.carryBits).map fun t =>
    Item.factor ⟨here (w.bit (offset + t)), .const (pow2.getD t 0 ^^^ 1)⟩
  (start, chain g k [] items (.coords start) { s with circ := circ })

/-- Carries read from their coordinate cells, or G^(2^β), the biased zero carry, before the first
column and after the last (`hekate_gadgets::chiplets::modmul::air::Builder::gamma`). -/
def gamma (k : Consts) : Option ℕ → Lin
  | some start => Lin.coords start k.basis
  | none => Lin.const k.gBeta

/-- Carries raised to 2^d, which the weights `frobBasis` read off their coordinate cells
(`hekate_gadgets::chiplets::modmul::air::Builder::frob_gamma`). -/
def frobGamma (k : Consts) : Option ℕ → Lin
  | some start => Lin.coords start k.frobBasis
  | none => Lin.const k.frobGBeta

/-- Roots that clear the bits of `w` from bit `used` on, which leave no cell
past the integer free (`hekate_gadgets::chiplets::modmul::air::Builder::spare`). -/
def spare (w : Words) (used : ℕ) (s : State) : State :=
  (List.range' (used / 32) (w.count - used / 32)).foldl (fun s word =>
    let first := if word = used / 32 then used % 32 else 0
    let terms := (List.range' first (32 - first)).map fun t =>
      (here (w.bit (32 * word + t)), 2 ^ t)
    s.push ⟨⟨0, terms⟩, .linear⟩) s

/-- `l` cut into groups of four, the last one shorter, as `take(4)` cuts it. -/
def quads {α : Type} : List α → List (List α)
  | a :: b :: c :: d :: rest => [a, b, c, d] :: quads rest
  | [] => []
  | short => [short]

/-- Roots that hold `words` at zero where `gate` is one, four words to a root as the coordinates
of one GF(2¹²⁸) element over GF(2³²) (`hekate_gadgets::chiplets::modmul::air::Builder::pin`). -/
def pin (gate : Lin) (words : List Lin) (s : State) : State :=
  (quads words).foldl (fun s quad =>
    let packed := quad.zipIdx.foldl (fun acc (w, i) => acc.plus (w.scaled (2 ^ (32 * i)))) Lin.zero
    product Lin.zero [gate, packed] [] s) s

def mapState {α β : Type} (f : α → State → β × State) : List α → State → List β × State
  | [], s => ([], s)
  | a :: as, s =>
    let (b, s) := f a s
    let (bs, s) := mapState f as s
    (b :: bs, s)

/-- The factors of column `col`, which raise G to its products of x's limbs with y's digits,
less its digit of r and, when the table reduces, its products of M's limbs with q's digits. -/
def singleItems (g : Geometry) (k : Consts) (c : SingleCols) (frob : List (List Cell))
    (col : ℕ) : List Item :=
  let yItems := (frob.zipIdx.takeWhile fun (_, i) => g.limbDigits * i ≤ col).flatMap
    fun (limb, i) =>
      let j := col - g.limbDigits * i
      if j < g.yDigits then
        (List.range (g.yDigitBits j)).map fun s =>
          Item.factor ⟨here (c.y.bit (g.digit * j + s)), .cell (limb.getD s (here 0))⟩
      else []
  let qItems := match c.reduction with
    | some red => (k.fixedSteps.zipIdx.takeWhile fun (_, i) => g.limbDigits * i ≤ col).flatMap
        fun (steps, i) =>
          let j := col - g.limbDigits * i
          if j < g.qDigits ∧ steps ≠ [] then
            (List.range (g.qDigitBits j)).map fun s =>
              Item.factor ⟨here (red.q.bit (g.digit * j + s)), .const (steps.getD s 0)⟩
          else []
    | none => []
  let rItems := if col < g.rDigits then
      (List.range (g.rDigitBits col)).map fun s =>
        Item.factor ⟨here (c.r.bit (g.digit * col + s)), .const (npow2.getD s 0 ^^^ 1)⟩
    else []
  yItems ++ qItems ++ rItems

/-- Bit `t` of the borrow chain that subtracts r from `r_max = M − 1`, whose top bit
borrows nothing, which puts r below M (`hekate_gadgets::chiplets::modmul::air::bound`). -/
def singleBorrow (g : Geometry) (r borrow : Words) (t : ℕ) (s : State) : State :=
  let a := (g.rMax.getD (t / 32) 0).testBit (t % 32)
  let carryIn := if t = 0 then Lin.zero else Lin.cell (here (borrow.bit (t - 1)))
  let carryOut := if t + 1 < g.width then Lin.cell (here (borrow.bit t)) else Lin.zero
  let minuend := (Lin.const (if a then 0 else 1)).plus carryIn
  let subtrahend := (Lin.cell (here (r.bit t))).plus carryIn
  product (carryOut.plus carryIn) [minuend, subtrahend] [] s

/-- Roots of tables whose calls take one row each, which check every column
of x · y = M · q + r, r < M when the table reduces, and x = y = 0 on a row
without a call (`hekate_gadgets::chiplets::modmul::air::single`). -/
def single (g : Geometry) (k : Consts) (c : SingleCols) (s : State) : State :=
  let (frob, s) := mapState (fun i s =>
    frobeniusChain g ((List.range (g.limbBits i)).map fun t => here (c.x.bit (g.limb * i + t)))
      pow2 s) (List.range g.limbs) s
  let (gammas, s) := mapState (fun col s =>
    if col = 0 ∨ col = g.columns then (none, s)
    else
      let (start, s) := carry g k c.carry ((col - 1) * g.carryBits) s
      (some start, s)) (List.range (g.columns + 1)) s
  let s := (List.range g.columns).foldl (fun s col =>
    chain g k [(gamma k (gammas.getD col none)).scaled k.kappa] (singleItems g k c frob col)
      (.check (frobGamma k (gammas.getD (col + 1) none))) s) s
  let s := match c.reduction with
    | some red =>
      let s := (List.range g.width).foldl (fun s t => singleBorrow g c.r red.borrow t s) s
      let s := spare red.q g.qBits s
      let s := spare c.carry ((g.columns - 1) * g.carryBits) s
      spare red.borrow (g.width - 1) s
    | none => spare c.carry ((g.columns - 1) * g.carryBits) s
  pin ((Lin.const 1).plus (Lin.cell (here c.emit.col)))
    ((c.x.cols ++ c.y.cols).map fun col => Lin.cell (here col)) s

/-- Slot `j` of a row under the systolic shape. A low slot closes column `j` of the row's limb
against r's digit and the carries, and a higher one hands its partial product to the next row. -/
def slot (g : Geometry) (k : Consts) (c : SystolicCols) (uIn ownIn : ℕ) (f h : List Cell)
    (own : List ℕ) (j : ℕ) (s : State) : Option Cell × State :=
  let head := if j < g.slots - g.limbDigits then [Lin.cell (here (uIn + j))] else []
  let yItems := if j < g.yDigits then
      (List.range (g.yDigitBits j)).map fun t =>
        Item.factor ⟨here (c.y.bit (g.digit * j + t)), .cell (f.getD t (here 0))⟩
    else []
  let qItems := if j < g.qDigits then
      (List.range (g.qDigitBits j)).map fun t =>
        Item.factor ⟨here (c.q.bit (g.digit * j + t)), .cell (h.getD t (here 0))⟩
    else []
  if j < g.limbDigits then
    let gam := if j = 0 then Lin.cell (here ownIn) else Lin.coords (own.getD (j - 1) 0) k.basis
    let rItems := (List.range g.digit).map fun t =>
      Item.factor ⟨here (c.r.bit (g.digit * j + t)), .const (npow2.getD t 0 ^^^ 1)⟩
    (none, chain g k head (yItems ++ qItems ++ [.lin (gam.scaled k.kappa)] ++ rItems)
      (.check (Lin.coords (own.getD j 0) k.frobBasis)) s)
  else
    let (cell, s) := chainCell g head (yItems ++ qItems) s
    (some cell, s)

/-- Bit `t` of the borrow chain that subtracts the row's limb of M
from its limb of r, the borrow passing from row to row through `b_in`. -/
def systolicBorrow (c : SystolicCols) (t : ℕ) (s : State) : State :=
  let carryIn := if t = 0 then Lin.cell (here c.bIn.col)
    else Lin.cell (here (c.borrow.bit (t - 1)))
  let minuend := ((Lin.const 1).plus (Lin.cell (here (c.r.bit t)))).plus carryIn
  let subtrahend := (Lin.cell (here (c.m.bit t))).plus carryIn
  let out := (Lin.cell (here (c.borrow.bit t))).plus carryIn
  product out [minuend, subtrahend] [] s

/-- Roots that shift the register by `stride` words from row to row off each call's last row and
bring the next limb into its head (`hekate_gadgets::chiplets::modmul::air::shifted`). -/
def shifted (sh : Shift) (stride : ℕ) (hold : Lin) (s : State) : State :=
  sh.cols.zipIdx.foldl (fun s (col, j) =>
    let source := match sh.cols[j + stride]? with
      | some src => Lin.cell (here src)
      | none => Lin.zero
    product Lin.zero [hold, (Lin.cell (next col)).plus source] [] s) s

/-- The words `systolic` holds at zero on the first row of a block
without a call, M's lowest word plus one first, then the rest of M,
x, y, r and q (`hekate_gadgets::chiplets::modmul::air::systolic`). -/
def idleWords (c : SystolicCols) : List Lin :=
  c.m.cols.zipIdx.map (fun (col, i) =>
      if i = 0 then (Lin.cell (here col)).plus (Lin.const 1) else Lin.cell (here col)) ++
    (c.x.cols ++ c.y.cols ++ c.r.cols ++ c.q.cols).map fun col => Lin.cell (here col)

/-- Roots of tables whose calls span several rows, which check x · y = M · q + r one
limb of x and M per row, r < M, and M = 1 with x = y = r = q = 0 on the first row of
a block without a call (`hekate_gadgets::chiplets::modmul::air::systolic`). -/
def systolic (g : Geometry) (k : Consts) (c : SystolicCols) (s : State) : State :=
  let m := g.limbDigits
  let carried := g.slots - m
  let (uIn, circ) := s.circ.columns carried .b128
  let (tIn, circ) := circ.columns carried .b128
  let (ownIn, circ) := circ.columns 1 .b128
  let (tailIn, circ) := circ.columns 1 .b128
  let s := { s with circ := circ }
  let (f, s) := frobeniusChain g ((List.range g.limb).map fun t => here (c.x.bit t)) pow2 s
  let (h, s) := frobeniusChain g ((List.range g.limb).map fun t => here (c.m.bit t)) npow2 s
  let (own, s) := mapState (fun u s => carry g k c.carry (u * g.carryBits) s) (List.range m) s
  let (tail, s) := mapState (fun p s => carry g k c.carry ((m + p) * g.carryBits) s)
    (List.range m) s
  let (uOut, s) := mapState (slot g k c uIn ownIn f h own) (List.range g.slots) s
  let s := (List.range m).foldl (fun s p =>
    let gam := if p = 0 then Lin.cell (here tailIn)
      else Lin.coords (tail.getD (p - 1) 0) k.basis
    chain g k [Lin.cell (here (tIn + p)), gam.scaled k.kappa] []
      (.check (Lin.coords (tail.getD p 0) k.frobBasis)) s) s
  let s := (List.range g.limb).foldl (fun s t => systolicBorrow c t s) s
  let last := Lin.cell (here c.last.col)
  let topBorrow := Lin.cell (here (c.borrow.bit (g.limb - 1)))
  let s := product Lin.zero [last, (Lin.const 1).plus topBorrow] [] s
  let s := product Lin.zero
    [last, (Lin.coords (tail.getD (m - 1) 0) k.basis).plus (Lin.const k.gBeta)] [] s
  let hold := (Lin.const 1).plus last
  let s := (c.y.cols ++ c.q.cols).foldl (fun s col =>
    product Lin.zero [hold, (Lin.cell (next col)).plus (Lin.cell (here col))] [] s) s
  let s := [c.x, c.r, c.m].foldl (fun s sh => shifted sh g.limbWords hold s) s
  let s := spare c.q g.qBits s
  let s := spare c.carry (2 * m * g.carryBits) s
  let s := pin (Lin.cell (here c.idle.col)) (idleWords c) s
  let gate := here c.last.col
  let one := Lin.const 1
  let produced (j : ℕ) : Lin := match uOut.getD (j + m) none with
    | some cell => Lin.cell cell
    | none => Lin.zero
  let s := (List.range carried).foldl (fun s j => select (next (uIn + j)) gate one (produced j) s) s
  let s := (List.range carried).foldl (fun s p =>
    select (next (tIn + p)) gate (produced p)
      (if p + m < carried then Lin.cell (here (tIn + p + m)) else one) s) s
  let ownOut := Lin.coords (own.getD (m - 1) 0) k.basis
  let tailOut := Lin.coords (tail.getD (m - 1) 0) k.basis
  let s := select (next ownIn) gate (Lin.const k.gBeta) ownOut s
  let s := select (next tailIn) gate ownOut tailOut s
  select (next c.bIn.col) gate Lin.zero topBorrow s

/-- The roots of either shape (`hekate_gadgets::chiplets::modmul::air::plan`). -/
def plan (g : Geometry) (k : Consts) : Cols → State → State
  | .single c => single g k c
  | .systolic c => systolic g k c

/-- What `hekate_gadgets::chiplets::modmul::ModmulChiplet::new` declares, its columns, its circuit
and its roots, with the open run closed as `hekate_program::circuit::Circuit::compile` closes it. -/
def build (g : Geometry) (k : Consts) : Cols × Circ × List Root :=
  let (cols, circ) := Decl.declare g ⟨[], 0, none, []⟩
  let s := plan g k cols ⟨circ, []⟩
  (cols, s.circ.flush, s.roots)

/-! ## The arena -/

/-- An arena under construction, every node after its children. -/
abbrev Arena := Array (ConstraintExpr GF256)

def node (e : ConstraintExpr GF256) (a : Arena) : ℕ × Arena := (a.size, a.push e)

def emitCell (c : Cell) : Arena → ℕ × Arena := node (.cell ⟨c.col, c.next⟩)

/-- One node per term, the cell scaled by its weight. -/
def emitTerms : List (Cell × ℕ) → Arena → List ℕ × Arena
  | [], a => ([], a)
  | (c, w) :: ts, a =>
    let (i, a) := emitCell c a
    let (j, a) := node (.scale (ofNat w) i) a
    let (js, a) := emitTerms ts a
    (j :: js, a)

/-- An affine form's node, its terms summed with its constant. -/
def emitLin (l : Lin) (a : Arena) : ℕ × Arena :=
  let (js, a) := emitTerms l.terms a
  let (c, a) := node (.const (ofNat l.constant)) a
  node (.sum (js ++ [c])) a

/-- A factor's node, `1 + bit · step` with a cell's step its value plus one. -/
def emitFactor (f : Factor) (a : Arena) : ℕ × Arena :=
  let (b, a) := emitCell f.bit a
  let (st, a) := match f.step with
    | .const v => node (.const (ofNat v)) a
    | .cell c =>
      let (i, a) := emitCell c a
      let (o, a) := node (.const 1) a
      node (.add i o) a
  let (p, a) := node (.mul b st) a
  let (o, a) := node (.const 1) a
  node (.add o p) a

/-- The affine forms multiplied into the node `acc`. -/
def emitLins : List Lin → ℕ → Arena → ℕ × Arena
  | [], acc, a => (acc, a)
  | l :: ls, acc, a =>
    let (i, a) := emitLin l a
    let (m, a) := node (.mul acc i) a
    emitLins ls m a

/-- The factors multiplied into the node `acc`. -/
def emitFactors : List Factor → ℕ → Arena → ℕ × Arena
  | [], acc, a => (acc, a)
  | f :: fs, acc, a =>
    let (i, a) := emitFactor f a
    let (m, a) := node (.mul acc i) a
    emitFactors fs m a

/-- A product's node, one times its affine forms and its factors. -/
def emitProduct (lins : List Lin) (factors : List Factor) (a : Arena) : ℕ × Arena :=
  let (one, a) := node (.const 1) a
  let (acc, a) := emitLins lins one a
  emitFactors factors acc a

/-- A root's node, its out plus its body, a choice's body being `gate · (on + off) + off`. -/
def emitRoot (r : Root) (a : Arena) : ℕ × Arena :=
  let (o, a) := emitLin r.out a
  match r.form with
  | .linear => (o, a)
  | .product lins factors =>
    let (p, a) := emitProduct lins factors a
    node (.add o p) a
  | .select gate on off =>
    let (g, a) := emitCell gate a
    let (n, a) := emitLin on a
    let (f, a) := emitLin off a
    let (s, a) := node (.add n f) a
    let (m, a) := node (.mul g s) a
    let (t, a) := node (.add o m) a
    node (.add t f) a

def emitRoots : List Root → Arena → List ℕ × Arena
  | [], a => ([], a)
  | r :: rs, a =>
    let (i, a) := emitRoot r a
    let (is, a) := emitRoots rs a
    (i :: is, a)

/-- The arena of the plan's roots, which as polynomials in the cells
are the roots of `hekate_gadgets::chiplets::modmul::air::emit`. -/
def emit (roots : List Root) : ConstraintAst GF256 :=
  let (is, a) := emitRoots roots #[]
  ⟨a, is⟩

/-! ## The table -/

/-- Pinned selectors (`hekate_gadgets::chiplets::modmul::fix_selectors`), emit on
each call's first row and, when calls span several rows, last on every slot's last
row, partial slots too, and idle on the first row of every slot without a call. -/
def fixSelectors (g : Geometry) (cols : Cols) (calls rows : ℕ) : List FixedColumn :=
  match cols with
  | .single c => [⟨c.emit.col, .cadence 1 calls 0 [1]⟩]
  | .systolic c =>
    let per := g.rowsPerCall
    let whole := rows / per
    let rest := rows % per
    let closing (len : ℕ) : List GF256 := List.replicate (len - 1) 0 ++ [1]
    let opening (len : ℕ) : List GF256 := 1 :: List.replicate (len - 1) 0
    let last : FixedShape := if rest = 0 then .cadence per whole 0 (closing per)
      else .segments [⟨per, whole, 0, closing per⟩, ⟨rest, 1, whole * per, closing rest⟩]
    let idle : FixedShape :=
      if rest = 0 then .cadence per (whole - calls) (calls * per) (opening per)
      else .segments [⟨per, whole - calls, calls * per, opening per⟩,
        ⟨rest, 1, whole * per, opening rest⟩]
    [⟨c.last.col, last⟩, ⟨c.emit.col, .cadence per calls 0 (opening per)⟩, ⟨c.idle.col, idle⟩]

/-- Endpoint `hekate_program::permutation::Service::respond` builds on the schema of
`hekate_gadgets::chiplets::modmul::service`, which answers each call on its emit row. -/
def spec (cols : Cols) : BusSpec where
  kind := .permutation
  sources := cols.busValues.map BusSource.column ++ [.emitRank .response]
  selector := some cols.emit.col
  recvSelector := none

/-- The fewest rows, a power of two, that serve `calls` products,
none past 2²⁴ (`hekate_gadgets::chiplets::modmul::table_rows`). -/
def tableRows (g : Geometry) (calls : ℕ) : Option ℕ :=
  if calls = 0 then none else grow 32 (max g.rowsPerCall.nextPowerOfTwo minRows)
where
  grow : ℕ → ℕ → Option ℕ
    | 0, _ => none
    | fuel + 1, rows =>
      if calls ≤ g.usableCalls rows then some rows
      else if maxRows < 2 * rows then none
      else grow fuel (2 * rows)

/-- Table of `calls` products under `p`, as `hekate_program::chiplet::ChipletDef::from_air`
copies it from `hekate_gadgets::chiplets::modmul::ModmulChiplet::new`. -/
def table (p : Params) (calls : ℕ) : Option Table := do
  let g ← Geometry.new p
  let rows ← tableRows g calls
  let (cols, circ, roots) := build g (Consts.new g)
  let entries := Preimage.compile 0 circ.entries
  pure {
    layout := circ.physical
    virtualLayout := entries.flatMap fun e => Preimage.virtualColumns e.kind
    expander := some ⟨entries⟩
    ast := emit roots
    boundaries := []
    fixed := fixSelectors g cols calls rows
    buses := [(p.busId, spec cols)] }

end HekateGadgets.Modmul
