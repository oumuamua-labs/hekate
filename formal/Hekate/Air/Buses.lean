-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Rank
public import Hekate.Air.Shapes
public import Hekate.Tower.Embed

/-!
# Buses

Tables exchange values over buses, and an endpoint of a bus emits, on each row its selector marks,
a key built from its table's cells. hekate checks every bus by logUp: each endpoint adds
s(x) / (γ + Σⱼ βʲ·slotⱼ(x)) to a helper column, and the claimed sums cancel
(`PermutationCheckSpec`, `BusFraction::new` and `key_schedule`). The sum of fractions vanishes for
random γ and β exactly where, for every key, the multiplicities of its occurrences sum to zero, and
the relation states that consequence (`PermutationBalanced`, `LookupBalanced`).

In characteristic two a multiplicity counts modulo two, and an endpoint that emits one key twice
balances with nothing: the spec's own security note says it. Two rows' keys stay apart only by a
row-index or `EmitRank` slot, or by keys the AIR holds unique per row, which a clock waiver cites
(`PermutationCheckSpec::with_clock_waiver`). A paired endpoint's multiplicity is s_send + s_recv,
which vanishes on a row where both selectors are set, and the AIR must hold s_send·s_recv at zero
(`BusFraction::selector_value`). A `Permutation` key closes with the bus's tag, and the verifier
refuses a zero tag and two buses with one tag (`hekate_program::permutation::validate_bus_tags`).
Under that refusal a `Permutation` key is its bus and its slot values, which is how the relation
keys it. All `Permutation` buses cancel in one sum. A `Lookup` bus cancels on its own and by
position: its rows are weighted at a point drawn for the bus, each table's rows sitting at the low
positions of the bus's tallest height (`BusGroup::row_weight`). A `Lookup` key carries no tag
(`key_schedule`), and nothing on the verify path holds a bus's lookup keys to one width: two keys
that differ only by zeros past their last nonzero slot give one sum Σ βʲ·slotⱼ, and the relation
compares lookup keys with those zeros dropped (`Endpoint.lookupKey`). The verifier does not refuse a
bus id whose endpoints mix the two kinds (`validate_bus_set` runs at authoring alone), and such a
bus's `Permutation` endpoints join the one sum while its `Lookup` endpoints cancel apart.

An ordered bus's `EmitRank` slot carries ω^(base + t) on an endpoint's `t`-th emit and zero off its
selector (`RankClock`). The bases run over the endpoints of each side of the bus in table order,
the main table first, which pairs the `t`-th request with the `t`-th response (`rank_clocks`), and
`Hekate.Air.Rank` shows the labels distinct below `OMEGA_ORDER`.
-/

@[expose] public section

namespace Hekate

/-- hekate's `hekate_program::permutation::BusKind`. -/
inductive BusKind where
  | permutation
  | lookup
deriving DecidableEq, Repr

/-- hekate's `hekate_program::permutation::Side` of an ordered bus. -/
inductive Side where
  | request
  | response
deriving DecidableEq, Repr

/-- hekate's `hekate_program::permutation::Source` of a key. -/
inductive BusSource where
  | column (c : ℕ)
  | columns (cs : List ℕ)
  | rowIndexLeBytes (n : ℕ)
  | const (v : ℕ)
  | rowIndexByte (k : ℕ)
  | phaseColumn (c : ℕ)
  | emitRank (side : Side)
deriving DecidableEq, Repr

/-- hekate's `hekate_program::permutation::Slot` of a key: a column, or a value the verifier
computes. -/
inductive Slot where
  | column (c : ℕ)
  | const (v : ℕ)
  | rowIndexLeBytes (n : ℕ)
  | rowIndexByte (k : ℕ)
  | emitRank
deriving DecidableEq, Repr

/-- `PermutationCheckSpec::slots`: the key's slots in `β`-power order, `Columns` flattened. -/
def BusSource.slots : BusSource → List Slot
  | column c | phaseColumn c => [.column c]
  | columns cs => cs.map .column
  | rowIndexLeBytes n => [.rowIndexLeBytes n]
  | const v => [.const v]
  | rowIndexByte k => [.rowIndexByte k]
  | emitRank _ => [.emitRank]

/-- hekate's `hekate_program::permutation::PermutationCheckSpec`, as the relation reads it. -/
structure BusSpec where
  kind : BusKind
  sources : List BusSource
  selector : Option ℕ
  recvSelector : Option ℕ
deriving DecidableEq, Repr

/-- The key's slots in `β`-power order. -/
def BusSpec.slots (s : BusSpec) : List Slot := s.sources.flatMap BusSource.slots

/-- `hekate_program::permutation::eval_row_idx_le_mle` at row `x` of a table of `2 ^ numVars` rows:
the row index's low bits, at most eight bytes and at most the table's variables, as tower
coordinates. -/
def rowIndexLeBytes (n numVars x : ℕ) : GF256 :=
  Coords.ofNat (x % 2 ^ min (min n 8 * 8) numVars)

/-- `hekate_program::permutation::eval_row_idx_byte_mle` at row `x`: byte `k` of the row index, cut
at the table's variables. -/
def rowIndexByte (k numVars x : ℕ) : GF256 :=
  if numVars ≤ 8 * k then 0 else Coords.ofNat (x / 2 ^ (8 * k) % 2 ^ min 8 (numVars - 8 * k))

/-- An endpoint on one table of a proof: its bus, its spec, the table's virtual trace `V col row`
and height `2 ^ numVars`, and its `EmitRank` slot's value on each row. -/
structure Endpoint where
  busId : String
  spec : BusSpec
  V : ℕ → ℕ → GF256
  numVars : ℕ
  clock : ℕ → GF256

namespace Endpoint

/-- A slot's value on row `x`. -/
def slotValue (e : Endpoint) (x : ℕ) : Slot → GF256
  | .column c => e.V c x
  | .const v => Coords.ofNat v
  | .rowIndexLeBytes n => rowIndexLeBytes n e.numVars x
  | .rowIndexByte k => rowIndexByte k e.numVars x
  | .emitRank => e.clock x

/-- The key the endpoint emits on row `x`, as its slots' values. -/
def key (e : Endpoint) (x : ℕ) : List GF256 := e.spec.slots.map (e.slotValue x)

/-- The key a `Lookup` endpoint emits on row `x` as the engine tells keys apart: its slot values
with the zeros past the last nonzero one dropped, which add nothing to Σ βʲ·slotⱼ. -/
def lookupKey (e : Endpoint) (x : ℕ) : List GF256 := ((e.key x).reverse.dropWhile (· == 0)).reverse

/-- `BusFraction::selector_value` on row `x`: the selector's cell, or one without a selector,
plus the receive selector's cell, or zero without one. -/
def mult (e : Endpoint) (x : ℕ) : GF256 :=
  (match e.spec.selector with | some c => e.V c x | none => 1) +
    (match e.spec.recvSelector with | some c => e.V c x | none => 0)

/-- The multiplicity with which the endpoint emits key `k` over its rows. -/
def count (e : Endpoint) (k : List GF256) : GF256 :=
  ((List.range (2 ^ e.numVars)).map fun x => if e.key x = k then e.mult x else 0).sum

end Endpoint

/-- Every key the `Permutation` endpoints of a proof emit has total multiplicity zero on its
bus, the cancellation of the one `Permutation` sum. -/
def PermutationBalanced (es : List Endpoint) : Prop :=
  List.Forall (fun e => e.spec.kind = .permutation →
    ∀ x, x < 2 ^ e.numVars →
      ((es.filter fun e' => e'.busId = e.busId ∧ e'.spec.kind = .permutation).map
        fun e' => e'.count (e.key x)).sum = 0) es

instance (es : List Endpoint) : Decidable (PermutationBalanced es) :=
  inferInstanceAs (Decidable (List.Forall (fun e => e.spec.kind = .permutation →
    ∀ x, x < 2 ^ e.numVars →
      ((es.filter fun e' => e'.busId = e.busId ∧ e'.spec.kind = .permutation).map
        fun e' => e'.count (e.key x)).sum = 0) es))

/-- On every `Lookup` bus, at every position, the keys its endpoints emit there cancel: each
table's row `y` sits at position `y` of the bus's tallest height. -/
def LookupBalanced (es : List Endpoint) : Prop :=
  List.Forall (fun e => e.spec.kind = .lookup →
    ∀ y, y < 2 ^ e.numVars →
      ((es.filter fun e' =>
          e'.busId = e.busId ∧ e'.spec.kind = .lookup ∧ y < 2 ^ e'.numVars).map
        fun e' => if e'.lookupKey y = e.lookupKey y then e'.mult y else 0).sum = 0) es

instance (es : List Endpoint) : Decidable (LookupBalanced es) :=
  inferInstanceAs (Decidable (List.Forall (fun e => e.spec.kind = .lookup →
    ∀ y, y < 2 ^ e.numVars →
      ((es.filter fun e' =>
          e'.busId = e.busId ∧ e'.spec.kind = .lookup ∧ y < 2 ^ e'.numVars).map
        fun e' => if e'.lookupKey y = e.lookupKey y then e'.mult y else 0).sum = 0) es))

/-- `r` inserted into an ascending list of rows. -/
def insertRow (r : ℕ) : List ℕ → List ℕ
  | [] => [r]
  | s :: rest => if r ≤ s then r :: s :: rest else s :: insertRow r rest

/-- Rows in ascending order, `sort_unstable` on rows `validate_shape` keeps distinct. -/
def sortRows : List ℕ → List ℕ
  | [] => []
  | r :: rest => insertRow r (sortRows rest)

/-- `indicator_offsets`: the positions of `values` that hold one. -/
def indicatorOffsets (values : List GF256) : List ℕ :=
  (List.range values.length).filter fun j => values.getD j 0 = 1

/-- The rows an ordered selector marks, in emit order: `Rows` in order, a `Run` by its copies and
offsets, a tiled pattern over the whole height (`Schedule::for_each_row`, `Selector::resolve`). -/
def emitRows (numVars : ℕ) : Option FixedShape → List ℕ
  | none => List.range (2 ^ numVars)
  | some (.sparse entries) => sortRows ((entries.filter fun e => e.2 = 1).map Prod.fst)
  | some (.cadence stride count origin values) =>
    (List.range count).flatMap fun k =>
      (indicatorOffsets values).map fun j => origin + k * stride + j
  | some (.segments segs) =>
    segs.flatMap fun s => (List.range s.count).flatMap fun k =>
      (indicatorOffsets s.values).map fun j => s.origin + k * s.stride + j
  | some (.periodic period values) =>
    (List.range (2 ^ numVars / period)).flatMap fun k =>
      (indicatorOffsets values).map fun j => k * period + j
  | some _ => []

/-- `RankClock` of an endpoint with base `base`: ω^(base + t) on the `t`-th emit row, zero off
the selector. -/
noncomputable def rankClock (base numVars : ℕ) (selector : Option FixedShape) (x : ℕ) :
    GF256 :=
  match (emitRows numVars selector).idxOf? x with
  | some t => (omega ^ (base + t)).toGF256
  | none => 0

end Hekate
