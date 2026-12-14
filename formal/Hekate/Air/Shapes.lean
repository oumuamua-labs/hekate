-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Columns

/-!
# Fixed columns

Selectors, clocks and lookup tables are columns whose every cell the program fixes, and a prover
that could choose them could switch constraints off. hekate pins each such column to a `FixedShape`,
a function of the row index alone. The verifier checks at the zerocheck's point that the column's
committed value equals its shape's extension there (`ShapeEvaluator::evaluate`) and substitutes
the shape's value into the constraints, in `HekateVerifier::verify_zerocheck` in base mode and in
the rows of the outer statement under zero knowledge (`hekate_program::outer::table_record`).
Under the fixed tree it derives the commitment of every column pinned to an overlay shape
(`FixedShape::is_overlay`) itself, each cell the value `hekate_program::fixed_tree::fill` writes,
and binds the column's claim to that commitment in place of the check. It validates every shape
against the height actually in force, the instance's for the main table and the prover's for
each chiplet (`hekate_program::validate_fixed_columns`, called by the verifier
after it reads the heights), and refuses a proof whose shapes do not fit.

On a validated shape the extension the verifier checks agrees with the shape's value
at each row (`FixedShape::value_at_row`), whose doc states the exception for
unvalidated `Segments`. The relation therefore holds a fixed column to
`FixedShape.valueAtRow` on every row, under `FixedShape.Valid` at the table's height.
`LastRow` is one on every row but the last, as its doc states and its name does not.

A quantifier over a list that holds field elements is `List.Forall`, equivalent to `∀ x ∈ l`
(`List.forall_iff_forall_mem`): the kernel decides it by recursion on the list, where its
decision of `∀ x ∈ l` over elements of GF(2²⁵⁶) exceeds its depth.
-/

@[expose] public section

namespace Hekate

/-- hekate's `hekate_program::CadenceSegment`: `values[(row - origin) % stride]` on rows
`[origin, origin + stride·count)`. -/
structure CadenceSegment where
  stride : ℕ
  count : ℕ
  origin : ℕ
  values : List GF256
deriving DecidableEq

/-- `hekate_program::cadence_value_at`: zero for a malformed cadence and outside its active rows. -/
def cadenceValueAt (row stride count origin : ℕ) (values : List GF256) : GF256 :=
  if stride = 0 ∨ values.length ≠ stride then 0
  else if row < origin ∨ origin + stride * count ≤ row then 0
  else values.getD ((row - origin) % stride) 0

/-- hekate's `hekate_program::FixedShape`. -/
inductive FixedShape where
  | lastRow
  | firstRow
  | custom (bits : List Bool)
  | periodic (period : ℕ) (values : List GF256)
  | sparse (entries : List (ℕ × GF256))
  | dense (values : List GF256)
  | cadence (stride count origin : ℕ) (values : List GF256)
  | segments (segs : List CadenceSegment)
deriving DecidableEq

/-- The row `Custom`'s bits spell, bit 0 lowest. -/
def bitsToNat (bits : List Bool) : ℕ :=
  (bits.zipIdx.map fun (b, k) => if b then 2 ^ k else 0).sum

namespace FixedShape

/-- `FixedShape::value_at_row` at row `row` of a table of `2 ^ numVars` rows. -/
def valueAtRow (row numVars : ℕ) : FixedShape → GF256
  | firstRow => if row = 0 then 1 else 0
  | lastRow => if row = 2 ^ numVars - 1 then 0 else 1
  | custom bits => if row = bitsToNat bits then 1 else 0
  | periodic period values => values.getD (row % period) 0
  | sparse entries => ((entries.filter fun e => e.1 = row).map Prod.snd).sum
  | dense values => values.getD row 0
  | cadence stride count origin values => cadenceValueAt row stride count origin values
  | segments segs =>
    match (segs.takeWhile fun s => s.origin ≤ row).getLast? with
    | some s => cadenceValueAt row s.stride s.count s.origin s.values
    | none => 0

/-- `hekate_program::check_bit_domain`: a fixed `Bit` column holds 0 and 1 alone. -/
def BitDomain (t : ColumnType) (values : List GF256) : Prop :=
  t = .bit → List.Forall (fun v => v = 0 ∨ v = 1) values

instance (t : ColumnType) (values : List GF256) : Decidable (BitDomain t values) :=
  inferInstanceAs (Decidable (t = .bit → List.Forall (fun v => v = 0 ∨ v = 1) values))

/-- `validate_shape`'s order on `Segments`: each starts at or after
the end of the one before, and the last ends within `limit`. -/
def SegmentsFit : List CadenceSegment → ℕ → ℕ → Prop
  | [], prevEnd, limit => prevEnd ≤ limit
  | s :: rest, prevEnd, limit =>
    prevEnd ≤ s.origin ∧ SegmentsFit rest (s.origin + s.stride * s.count) limit

instance decSegmentsFit : (segs : List CadenceSegment) → (prevEnd limit : ℕ) →
    Decidable (SegmentsFit segs prevEnd limit)
  | [], prevEnd, limit => inferInstanceAs (Decidable (prevEnd ≤ limit))
  | s :: rest, prevEnd, limit =>
    have := decSegmentsFit rest (s.origin + s.stride * s.count) limit
    inferInstanceAs (Decidable (prevEnd ≤ s.origin ∧
      SegmentsFit rest (s.origin + s.stride * s.count) limit))

/-- `hekate_program::validate_shape` for a column of type `t` in a table of `2 ^ numVars` rows.
A power of two is `usize::is_power_of_two`, nonzero with no bit in common with its predecessor. -/
def Valid (t : ColumnType) (numVars : ℕ) : FixedShape → Prop
  | lastRow | firstRow => True
  | custom bits => bits.length = numVars
  | periodic period values =>
    period ≠ 0 ∧ period &&& (period - 1) = 0 ∧ values.length = period ∧
      period ≤ 2 ^ numVars ∧ BitDomain t values
  | sparse entries =>
    List.Forall (fun e => e.1 < 2 ^ numVars) entries ∧ (entries.map Prod.fst).Nodup ∧
      BitDomain t (entries.map Prod.snd)
  | dense values => values.length = 2 ^ numVars ∧ BitDomain t values
  | cadence stride count origin values =>
    stride ≠ 0 ∧ values.length = stride ∧ origin + stride * count ≤ 2 ^ numVars ∧
      BitDomain t values
  | segments segs =>
    segs ≠ [] ∧
      List.Forall (fun s => s.stride ≠ 0 ∧ s.count ≠ 0 ∧ s.values.length = s.stride ∧
        BitDomain t s.values) segs ∧
      SegmentsFit segs 0 (2 ^ numVars)

instance instDecidableValid (t : ColumnType) (numVars : ℕ) :
    (s : FixedShape) → Decidable (s.Valid t numVars)
  | lastRow => isTrue trivial
  | firstRow => isTrue trivial
  | custom bits => inferInstanceAs (Decidable (bits.length = numVars))
  | periodic period values => inferInstanceAs (Decidable (period ≠ 0 ∧
      period &&& (period - 1) = 0 ∧ values.length = period ∧ period ≤ 2 ^ numVars ∧
      BitDomain t values))
  | sparse entries => inferInstanceAs (Decidable (List.Forall (fun e => e.1 < 2 ^ numVars) entries ∧
      (entries.map Prod.fst).Nodup ∧ BitDomain t (entries.map Prod.snd)))
  | dense values => inferInstanceAs (Decidable (values.length = 2 ^ numVars ∧ BitDomain t values))
  | cadence stride count origin values => inferInstanceAs (Decidable (stride ≠ 0 ∧
      values.length = stride ∧ origin + stride * count ≤ 2 ^ numVars ∧ BitDomain t values))
  | segments segs => inferInstanceAs (Decidable (segs ≠ [] ∧
      List.Forall (fun s => s.stride ≠ 0 ∧ s.count ≠ 0 ∧ s.values.length = s.stride ∧
        BitDomain t s.values) segs ∧ SegmentsFit segs 0 (2 ^ numVars)))

end FixedShape

/-- hekate's `hekate_program::FixedColumn`: a virtual column and the shape it is pinned to. -/
structure FixedColumn where
  col : ℕ
  shape : FixedShape
deriving DecidableEq

/-- The column holds its shape on every row of a table of `2 ^ numVars` rows. -/
def FixedColumn.Holds (f : FixedColumn) (V : ℕ → ℕ → GF256) (numVars : ℕ) : Prop :=
  ∀ r, r < 2 ^ numVars → V f.col r = f.shape.valueAtRow r numVars

instance instDecidableFixedHolds (f : FixedColumn) (V : ℕ → ℕ → GF256) (numVars : ℕ) :
    Decidable (f.Holds V numVars) :=
  inferInstanceAs (Decidable (∀ r, r < 2 ^ numVars → V f.col r = f.shape.valueAtRow r numVars))

/-- The pin names a column of the virtual `layout`, and its shape fits that column's type at the height. -/
def FixedColumn.Fits (f : FixedColumn) (layout : List ColumnType) (numVars : ℕ) : Prop :=
  match layout[f.col]? with
  | some t => f.shape.Valid t numVars
  | none => False

instance (f : FixedColumn) (layout : List ColumnType) (numVars : ℕ) :
    Decidable (f.Fits layout numVars) :=
  match h : layout[f.col]? with
  | some t => decidable_of_iff (f.shape.Valid t numVars) (by simp [FixedColumn.Fits, h])
  | none => isFalse (by simp [FixedColumn.Fits, h])

/-- `validate_fixed_columns`: every pin fits the layout at the height, and no column is pinned twice. -/
def FixedColumn.ValidAll (fixed : List FixedColumn) (layout : List ColumnType) (numVars : ℕ) :
    Prop :=
  List.Forall (fun f => f.Fits layout numVars) fixed ∧ (fixed.map FixedColumn.col).Nodup

instance (fixed : List FixedColumn) (layout : List ColumnType) (numVars : ℕ) :
    Decidable (FixedColumn.ValidAll fixed layout numVars) :=
  inferInstanceAs (Decidable (List.Forall (fun f => f.Fits layout numVars) fixed ∧
    (fixed.map FixedColumn.col).Nodup))

end Hekate
