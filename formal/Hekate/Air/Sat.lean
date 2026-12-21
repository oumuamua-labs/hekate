-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Boundaries
public import Hekate.Air.Buses
public import Hekate.Air.Expander
public import Hekate.Air.Heights
public import Hekate.Air.Rows

/-!
# The relation

An accepted proof certifies one statement about a whole program: there are traces for its tables,
at the heights the proof names, that hold every rule at once. Each rule of this directory reads
one table or one bus, and `Sat` gathers them. A table holds the columns, rows, boundary and
fixed-column rules on its own trace (`Table.Holds`). The buses join the tables, every endpoint
reading its table's virtual trace at its table's height and an ordered endpoint carrying the rank
clock its running base gives it (`Program.endpoints`), and the two cancellations hold over all of
them. One witness serves every table, since the commitment binds the tables together.

The verifier also refuses programs and heights before it reads a trace, and the relation
holds only where it does not (`Program.Admits`). It keeps the refusals the rules need,
and one it leaves out, as the degree bound or `check_draws`, only weakens it.
`HekateVerifier::verify` prepares a program in `PreparedProgram::new`, a caller under the
fixed tree prepares it in `PreparedProgram::keyed`, and both run `PreparedProgram::checked`.
A table declares as many virtual columns as its expander makes, and its constraints and bus
endpoints read below that width (`Table.Bounded`). Its arena is ordered, its expander fits
its layout, its fixed columns fit its height, and its bus selectors are columns pinned to
overlay shapes (`hekate_program::permutation::validate_fixed_selectors`). A chiplet's
boundaries are constants, and the ordered buses pass the predicate `rank_clocks` runs
(`hekate_program::permutation::rank`). The refusal of a zero tag or a shared one,
`validate_bus_tags`, enters the soundness statement instead (`TagsSeparate`). Checks that run
when a program is written and not when it is verified, such as `validate_bus_set`, are not part
of the relation.

A program is a main table and its chiplets, each a flat table. A mounted chiplet's columns,
constraints and bus endpoints merge into its host table when the program is built (`Circuit::mount`),
and an inline chiplet's sub-arena already sits in its host's arena: the verifier reads
`Air::inline_chiplets` only into the program's id and the check that the id can write their
cells (`PreparedProgram::checked`). The relation reads the merged tables, and it is
the statement `Hekate.Soundness` derives from an accepted proof.
-/

@[expose] public section

namespace Hekate

/-- `FixedShape::is_overlay`: the shapes that keep the committed column readable. -/
def FixedShape.Overlay : FixedShape → Prop
  | .periodic .. | .sparse .. | .dense .. | .cadence .. | .segments .. => True
  | .lastRow | .firstRow | .custom .. => False

instance instDecidableOverlay : (s : FixedShape) → Decidable s.Overlay
  | .periodic .. | .sparse .. | .dense .. | .cadence .. | .segments .. => isTrue trivial
  | .lastRow | .firstRow | .custom .. => isFalse id

/-- hekate's `indicator`: a value an ordered selector counts with, zero or one. -/
def Indicator (v : GF256) : Prop := v = 0 ∨ v = 1

instance (v : GF256) : Decidable (Indicator v) := inferInstanceAs (Decidable (v = 0 ∨ v = 1))

/-- `Selector::parse` and `Selector::resolve` on a pinned shape at `2 ^ n` rows: a strided,
segmented, periodic or sparse shape of indicator values whose emits fit the height. The shape
check `parse` runs at no height follows from the table's own at its height, every column type
fitting in `B128`. -/
def OrderedShape (n : ℕ) : FixedShape → Prop
  | .cadence stride count origin values =>
    List.Forall Indicator values ∧ origin + stride * count ≤ 2 ^ n
  | .segments segs =>
    List.Forall (fun s => List.Forall Indicator s.values ∧ s.origin + s.stride * s.count ≤ 2 ^ n)
      segs
  | .periodic period values => List.Forall Indicator values ∧ period ≤ 2 ^ n
  | .sparse entries => List.Forall (fun e => Indicator e.2 ∧ (e.2 = 1 → e.1 < 2 ^ n)) entries
  | .lastRow | .firstRow | .custom _ | .dense _ => False

instance instDecidableOrderedShape (n : ℕ) : (s : FixedShape) → Decidable (OrderedShape n s)
  | .cadence stride count origin values =>
    inferInstanceAs (Decidable (List.Forall Indicator values ∧ origin + stride * count ≤ 2 ^ n))
  | .segments segs =>
    inferInstanceAs (Decidable (List.Forall (fun s => List.Forall Indicator s.values ∧
      s.origin + s.stride * s.count ≤ 2 ^ n) segs))
  | .periodic period values =>
    inferInstanceAs (Decidable (List.Forall Indicator values ∧ period ≤ 2 ^ n))
  | .sparse entries =>
    inferInstanceAs (Decidable (List.Forall (fun e => Indicator e.2 ∧ (e.2 = 1 → e.1 < 2 ^ n))
      entries))
  | .lastRow | .firstRow | .custom _ | .dense _ => isFalse id

/-- A tiled selector, `Selector::Tiled`: none, or periodic, its emits growing with the height. -/
def Tiled : Option FixedShape → Bool
  | none => true
  | some (.periodic ..) => true
  | some _ => false

namespace BusSpec

/-- The columns a bus endpoint reads: its slots', then its selectors'. -/
def columns (s : BusSpec) : List ℕ :=
  (s.slots.filterMap fun | .column c => some c | _ => none) ++ s.selector.toList ++
    s.recvSelector.toList

/-- The `EmitRank` sources of the spec, each with its side and its β position. -/
def rankSlots (s : BusSpec) : List (Side × ℕ) :=
  ((s.sources.map fun src => (src, src.slots.length)).foldl
    (fun (acc : List (Side × ℕ) × ℕ) (src, width) =>
      match src with
      | .emitRank side => (acc.1 ++ [(side, acc.2)], acc.2 + width)
      | _ => (acc.1, acc.2 + width)) ([], 0)).1

/-- The side of the spec's one `EmitRank` source, if it has exactly one. -/
def rankSide (s : BusSpec) : Option Side :=
  match s.rankSlots with
  | [(side, _)] => some side
  | _ => none

end BusSpec

/-- One table of a program as the verifier reads it, `hekate_program::chiplet::ChipletDef`: its
physical and virtual layouts, its expander, its constraints, its boundaries, its fixed columns and
its bus endpoints. -/
structure Table where
  layout : List ColumnType
  virtualLayout : List ColumnType
  expander : Option Expander
  ast : ConstraintAst GF256
  boundaries : List BoundaryConstraint
  fixed : List FixedColumn
  buses : List (String × BusSpec)

namespace Table

/-- The virtual trace the constraints read: through the expander, or the committed trace itself. -/
def virtualTrace (t : Table) (P : ℕ → ℕ → GF256) : ℕ → ℕ → GF256 :=
  match t.expander with
  | some x => x.virtualTrace P
  | none => P

/-- The virtual columns the expander makes, or the committed ones without an expander, each one
claim of `RingSwitchPlan::new`. -/
def width (t : Table) : ℕ :=
  match t.expander with
  | some x => x.sources.length
  | none => t.layout.length

/-- The shape the table pins column `c` to, if it pins it. -/
def pin (t : Table) (c : ℕ) : Option FixedShape :=
  (t.fixed.find? fun f => f.col = c).map FixedColumn.shape

/-- The table's rules on its committed trace `P` at `2 ^ n` rows, under the public inputs `pub`:
every cell in its column's field, every root on every row, every boundary and every fixed column. -/
def Holds (t : Table) (P : ℕ → ℕ → GF256) (n : ℕ) (pub : List GF256) : Prop :=
  (∀ c (hc : c < t.layout.length), ∀ r, r < 2 ^ n → (t.layout[c]'hc).Contains (P c r)) ∧
    t.ast.Holds (t.virtualTrace P) (2 ^ n) ∧
    List.Forall (fun b => b.Holds (t.virtualTrace P) t.virtualLayout.length (2 ^ n) pub)
      t.boundaries ∧
    List.Forall (fun f => f.Holds (t.virtualTrace P) n) t.fixed

instance (t : Table) (P : ℕ → ℕ → GF256) (n : ℕ) (pub : List GF256) :
    Decidable (t.Holds P n pub) :=
  inferInstanceAs (Decidable ((∀ c (hc : c < t.layout.length), ∀ r, r < 2 ^ n →
      (t.layout[c]'hc).Contains (P c r)) ∧
    t.ast.Holds (t.virtualTrace P) (2 ^ n) ∧
    List.Forall (fun b => b.Holds (t.virtualTrace P) t.virtualLayout.length (2 ^ n) pub)
      t.boundaries ∧
    List.Forall (fun f => f.Holds (t.virtualTrace P) n) t.fixed))

/-- Tables that share every field but the arena, with roots of equal value. -/
def SameRoots (t u : Table) : Prop :=
  ∃ ast, u = { t with ast } ∧ t.ast.SameRoots ast

/-- Tables with the same roots hold on the same traces. -/
theorem SameRoots.holds_iff {t u : Table} (h : t.SameRoots u) (P : ℕ → ℕ → GF256) (n : ℕ)
    (pub : List GF256) : t.Holds P n pub ↔ u.Holds P n pub := by
  obtain ⟨ast, rfl, hr⟩ := h
  unfold Holds
  exact and_congr_right fun _ => and_congr_left fun _ => hr.holds_iff _ _

/-- The table declares the virtual columns its expander makes and reads below them: `TableShape`
holds `num_columns` to the virtual layout and `RingSwitchPlan::new` its claims to `num_columns`,
`next_row_reads` refuses an arena cell past them, and `BusFraction::new` a bus column. -/
def Bounded (t : Table) : Prop :=
  t.virtualLayout.length = t.width ∧ t.ast.CellsBelow t.virtualLayout.length ∧
    List.Forall (fun (_, s) => List.Forall (· < t.virtualLayout.length) s.columns) t.buses

instance (t : Table) : Decidable t.Bounded :=
  inferInstanceAs (Decidable (t.virtualLayout.length = t.width ∧
    t.ast.CellsBelow t.virtualLayout.length ∧
    List.Forall (fun (_, s) => List.Forall (· < t.virtualLayout.length) s.columns) t.buses))

/-- The table pins column `c` to an overlay shape. -/
def PinnedOverlay (t : Table) (c : ℕ) : Prop :=
  match t.pin c with
  | some shape => shape.Overlay
  | none => False

instance (t : Table) (c : ℕ) : Decidable (t.PinnedOverlay c) :=
  match h : t.pin c with
  | some shape => decidable_of_iff shape.Overlay (by simp [PinnedOverlay, h])
  | none => isFalse (by simp [PinnedOverlay, h])

/-- `validate_fixed_selectors`: a receive selector has a send selector beside it, and every
selector, receive selector and `PhaseColumn` is a column the table pins to an overlay shape. -/
def SelectorsPinned (t : Table) : Prop :=
  List.Forall (fun (_, s) =>
    (s.selector = none → s.recvSelector = none) ∧
      List.Forall t.PinnedOverlay
        (s.selector.toList ++ s.recvSelector.toList ++
          s.sources.filterMap fun | .phaseColumn c => some c | _ => none)) t.buses

instance (t : Table) : Decidable t.SelectorsPinned :=
  inferInstanceAs (Decidable (List.Forall (fun (_, s) =>
    (s.selector = none → s.recvSelector = none) ∧
      List.Forall t.PinnedOverlay
        (s.selector.toList ++ s.recvSelector.toList ++
          s.sources.filterMap fun | .phaseColumn c => some c | _ => none)) t.buses))

/-- The expander, if the table has one, passes the verifier's refusals against the layout. -/
def ExpanderFits (t : Table) : Prop :=
  match t.expander with
  | some x => x.WellFormed t.layout
  | none => True

instance (t : Table) : Decidable t.ExpanderFits :=
  match h : t.expander with
  | some x => decidable_of_iff (x.WellFormed t.layout) (by simp [ExpanderFits, h])
  | none => isTrue (by simp [ExpanderFits, h])

/-- The verifier's refusals on one table at `2 ^ n` rows: its width and reads, the arena's order,
the expander against the layout, every fixed column at the height, and the pinned selectors. -/
def Admits (t : Table) (n : ℕ) : Prop :=
  t.Bounded ∧ t.ast.Ordered ∧ t.ExpanderFits ∧ FixedColumn.ValidAll t.fixed t.virtualLayout n ∧
    t.SelectorsPinned

instance (t : Table) (n : ℕ) : Decidable (t.Admits n) :=
  inferInstanceAs (Decidable (t.Bounded ∧ t.ast.Ordered ∧ t.ExpanderFits ∧
    FixedColumn.ValidAll t.fixed t.virtualLayout n ∧ t.SelectorsPinned))

end Table

/-- A bus endpoint where it stands in a program: its table, the table's index with the main table
at 0, the table's height `2 ^ numVars`, its bus and its spec. -/
structure Placed where
  table : Table
  index : ℕ
  numVars : ℕ
  busId : String
  spec : BusSpec

namespace Placed

/-- The shape the endpoint's selector is pinned to, if it has a pinned selector. -/
def selectorShape (p : Placed) : Option FixedShape := p.spec.selector.bind p.table.pin

/-- How many emits the endpoint's selector schedules at its table's height. -/
def emits (p : Placed) : ℕ := (emitRows p.numVars p.selectorShape).length

/-- `endpoint_selector`: no selector, or a column the table pins to a shape `Selector::parse`
takes and `Selector::resolve` fits to the height. A selector on a witness column is refused: the
verifier counts ranks over the pinned shape. -/
def OrderedSelector (p : Placed) : Prop :=
  match p.spec.selector with
  | none => True
  | some c =>
    match p.table.pin c with
    | some shape => OrderedShape p.numVars shape
    | none => False

instance (p : Placed) : Decidable p.OrderedSelector :=
  match hs : p.spec.selector with
  | none => isTrue (by simp [OrderedSelector, hs])
  | some c =>
    match hp : p.table.pin c with
    | some shape =>
      decidable_of_iff (OrderedShape p.numVars shape) (by simp [OrderedSelector, hs, hp])
    | none => isFalse (by simp [OrderedSelector, hs, hp])

end Placed

/-- The base of the `k`-th endpoint's rank clock: the emits of the endpoints before it on its
bus and side (`rank_clocks`). -/
def rankBase (ps : List Placed) (k : ℕ) (busId : String) (side : Side) : ℕ :=
  ((ps.take k).filter fun p => p.busId = busId ∧ p.spec.rankSide = some side).map Placed.emits
    |>.sum

/-- The conditions on one endpoint of an ordered bus whose one rank slot is `(side, position)`,
at index `k` among the program's endpoints `ps`. -/
def OrderedEndpoint (ps : List Placed) (p : Placed) (k : ℕ) (side : Side) (position : ℕ) :
    Prop :=
  List.Forall (fun q => q.busId = p.busId →
      q.spec.rankSlots.map Prod.snd = [position] ∧ q.spec.slots.length = p.spec.slots.length)
    ps ∧
    p.spec.kind = .permutation ∧ p.spec.recvSelector = none ∧ p.OrderedSelector ∧
    (p.index ≠ 0 ∧ Tiled p.selectorShape →
      List.Forall (fun q => ¬(q.busId = p.busId ∧ q.spec.rankSide = some side))
        (ps.drop (k + 1))) ∧
    rankBase ps (k + 1) p.busId side < omegaOrder

instance (ps : List Placed) (p : Placed) (k : ℕ) (side : Side) (position : ℕ) :
    Decidable (OrderedEndpoint ps p k side position) :=
  inferInstanceAs (Decidable (List.Forall (fun q => q.busId = p.busId →
      q.spec.rankSlots.map Prod.snd = [position] ∧ q.spec.slots.length = p.spec.slots.length)
    ps ∧
    p.spec.kind = .permutation ∧ p.spec.recvSelector = none ∧ p.OrderedSelector ∧
    (p.index ≠ 0 ∧ Tiled p.selectorShape →
      List.Forall (fun q => ¬(q.busId = p.busId ∧ q.spec.rankSide = some side))
        (ps.drop (k + 1))) ∧
    rankBase ps (k + 1) p.busId side < omegaOrder))

/-- An endpoint of an ordered bus carries exactly one rank slot, and meets the conditions of an
ordered endpoint at it. -/
def OrderedAt (ps : List Placed) (p : Placed) (k : ℕ) : Prop :=
  match p.spec.rankSlots with
  | [(side, position)] => OrderedEndpoint ps p k side position
  | _ => False

instance (ps : List Placed) (p : Placed) (k : ℕ) : Decidable (OrderedAt ps p k) :=
  match h : p.spec.rankSlots with
  | [(side, position)] =>
    decidable_of_iff (OrderedEndpoint ps p k side position) (by simp [OrderedAt, h])
  | [] => isFalse (by simp [OrderedAt, h])
  | _ :: _ :: _ => isFalse (by simp [OrderedAt, h])

/-- The predicate `rank_clocks` runs over the ordered buses, those with an `EmitRank` source on
some endpoint. Each endpoint of such a bus carries one rank source, at one β position and key width
across the bus; it is a `Permutation` endpoint with no receive selector and an ordered selector; a
chiplet endpoint with a tiled selector is last on its side; and each side emits fewer than
`OMEGA_ORDER` times. -/
def OrderedBuses (ps : List Placed) : Prop :=
  List.Forall (fun (p, k) =>
    (ps.any fun q => q.busId = p.busId ∧ q.spec.rankSlots ≠ []) → OrderedAt ps p k) ps.zipIdx

instance (ps : List Placed) : Decidable (OrderedBuses ps) :=
  inferInstanceAs (Decidable (List.Forall (fun (p, k) =>
    (ps.any fun q => q.busId = p.busId ∧ q.spec.rankSlots ≠ []) → OrderedAt ps p k) ps.zipIdx))

/-- A program as the verifier reads it: its main table, its chiplets in order, and the number of
public inputs its instance carries. -/
structure Program where
  main : Table
  chiplets : List Table
  numPublicInputs : ℕ

namespace Program

/-- Every bus endpoint of the program in the verifier's order: the main table's, then each
chiplet's, each table's in its spec order. -/
def placed (π : Program) (h : Heights) : List Placed :=
  ((π.main :: π.chiplets).zip (h.main :: h.chiplets)).zipIdx.flatMap fun ((t, n), i) =>
    t.buses.map fun (busId, spec) => ⟨t, i, n, busId, spec⟩

/-- Every bus endpoint of the program on the committed traces `T`, its rank clock in place where
it carries one. -/
noncomputable def endpoints (π : Program) (h : Heights) (T : ℕ → ℕ → ℕ → GF256) :
    List Endpoint :=
  let ps := π.placed h
  ps.zipIdx.map fun (p, k) =>
    ⟨p.busId, p.spec, p.table.virtualTrace (T p.index), p.numVars,
      match p.spec.rankSide with
      | some side => rankClock (rankBase ps k p.busId side) p.numVars p.selectorShape
      | none => fun _ => 0⟩

/-- The verifier's refusals before it reads a trace that the relation keeps:
admitted heights, the instance's public inputs, every table's own refusals at its height,
a chiplet's boundaries to constants, and the predicate on ordered buses. -/
def Admits (π : Program) (h : Heights) (pub : List GF256) : Prop :=
  h.Admitted π.chiplets.length ∧ pub.length = π.numPublicInputs ∧
    π.main.Admits h.main ∧
    (∀ i (hi : i < π.chiplets.length),
      (π.chiplets[i]'hi).Admits (h.chiplets.getD i 0) ∧
        List.Forall BoundaryConstraint.Constant (π.chiplets[i]'hi).boundaries) ∧
    OrderedBuses (π.placed h)

instance (π : Program) (h : Heights) (pub : List GF256) : Decidable (π.Admits h pub) :=
  inferInstanceAs (Decidable (h.Admitted π.chiplets.length ∧ pub.length = π.numPublicInputs ∧
    π.main.Admits h.main ∧
    (∀ i (hi : i < π.chiplets.length),
      (π.chiplets[i]'hi).Admits (h.chiplets.getD i 0) ∧
        List.Forall BoundaryConstraint.Constant (π.chiplets[i]'hi).boundaries) ∧
    OrderedBuses (π.placed h)))

end Program

/-- The relation an accepted proof certifies: a program admitted at the heights `h` under the
public inputs `pub`, and committed traces `T table col row`, the main table at index 0 and chiplet
`i` at index `i + 1`, that hold every table's rules and both cancellations. -/
def Sat (π : Program) (h : Heights) (pub : List GF256) (T : ℕ → ℕ → ℕ → GF256) : Prop :=
  π.Admits h pub ∧
    π.main.Holds (T 0) h.main pub ∧
    (∀ i (hi : i < π.chiplets.length),
      (π.chiplets[i]'hi).Holds (T (i + 1)) (h.chiplets.getD i 0) []) ∧
    PermutationBalanced (π.endpoints h T) ∧ LookupBalanced (π.endpoints h T)

noncomputable instance (π : Program) (h : Heights) (pub : List GF256) (T : ℕ → ℕ → ℕ → GF256) :
    Decidable (Sat π h pub T) :=
  inferInstanceAs (Decidable (π.Admits h pub ∧
    π.main.Holds (T 0) h.main pub ∧
    (∀ i (hi : i < π.chiplets.length),
      (π.chiplets[i]'hi).Holds (T (i + 1)) (h.chiplets.getD i 0) []) ∧
    PermutationBalanced (π.endpoints h T) ∧ LookupBalanced (π.endpoints h T)))

end Hekate
