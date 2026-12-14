-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only


module

public import Hekate.Air.Boundaries
public import Hekate.Air.Columns
public import Hekate.Air.Expander
public import Hekate.Air.Heights
public import Hekate.Air.Rows
public import Hekate.Air.Shapes

/-!
# The rows, columns, expander, boundary, fixed-column and height rules

A rule can be transcribed too weak, admitting what the verifier refuses, or too strong,
demanding what the verifier never checks, and each rule is checked here against both on
values small enough to compute. The rows rule evaluates an arena in allocation order to
a known answer and refuses a tampered trace, and `validate_order` refuses two arenas.
Its control shows that a root firing on the last row reads row 0. A byte column holds a
byte and refuses a ninth bit, while a cell of a 16-bit column is bound to GF(2¹⁶)
alone, the control that leaves a gf8 kept there to the AIR's own constraints.

The expander reads a byte bit by bit and tiles a layout with a reuse view, the verifier
refuses three expanders, and the control shows that a byte column read as a five-bit word
leaves its top three bits free. A cell pinned to a public input meets its boundary, and
the verifier's three boundary refusals hold. Every fixed shape holds on a four-row table,
`LastRow` one on every row but the last, and `validate_shape` refuses four shapes at that
height. A main table and two chiplets are admitted at their heights, while a chiplet past
`MAX_TABLE_VARS` and a count of chiplet heights the program does not have are refused.
These checks tie each rule to the verifier beyond its pins, on the values they reach.
-/

@[expose] public section

namespace Hekate.Tests

open Coords

/-- (x + 1)·y + z, its nodes in allocation order and the last one the root. -/
def sample : ConstraintAst GF8 :=
  ⟨#[.cell ⟨0, false⟩, .const 1, .add 0 1, .cell ⟨1, false⟩, .mul 2 3, .cell ⟨2, false⟩,
    .add 4 5], [6]⟩

theorem sample_ordered : sample.Ordered := by decide +kernel

/-- ({02} + 1)·{03} = {03}·{03} = {05} in GF(2⁸). -/
theorem sample_holds : sample.Holds (fun c _ => ofNat (#[0x02, 0x03, 0x05][c]?.getD 0)) 1 := by
  decide +kernel

theorem sample_refuses :
    ¬sample.Holds (fun c _ => ofNat (#[0x02, 0x03, 0x04][c]?.getD 0)) 1 := by
  decide +kernel

theorem child_after_node : ¬(⟨#[.add 1 1, .const 0], [0]⟩ : ConstraintAst GF8).Ordered := by
  decide +kernel

theorem root_outside_arena : ¬(⟨#[.const 0], [1]⟩ : ConstraintAst GF8).Ordered := by
  decide +kernel

/-- A root firing on the last row reads row 0: x_next = 0 fails on the last row of a trace whose
row 0 alone is nonzero. -/
theorem last_row_reads_row_zero :
    ¬(⟨#[.cell ⟨0, true⟩], [0]⟩ : ConstraintAst GF8).Holds
      (fun _ r => if r = 0 then 1 else 0) 2 := by
  decide +kernel

theorem b8_contains_byte : ColumnType.b8.Contains (ofNat 0xFF) := by decide +kernel

theorem b8_refuses_ninth_bit : ¬ColumnType.b8.Contains (ofNat 0x100) := by decide +kernel

/-- A cell of a 16-bit column is bound to GF(2¹⁶) alone: {0100} lies in it and outside GF(2⁸). -/
theorem b16_binds_no_byte :
    ColumnType.b16.Contains (ofNat 0x100) ∧ ¬ColumnType.b8.Contains (ofNat 0x100) := by
  decide +kernel

/-- {a5} expands to its tower bits, bit 0 first. -/
theorem expand_byte :
    (List.range 8).map (fun v => (⟨[⟨0, .expandBits 1 .b8, false⟩]⟩ : Expander).virtualTrace
      (fun _ _ => ofNat 0xA5) v 0) = [1, 0, 1, 0, 0, 1, 0, 1] := by
  decide +kernel

/-- A byte expanded and read whole again through a reuse view, beside a control bit. -/
theorem tiles_with_reuse :
    (⟨[⟨0, .expandBits 1 .b8, false⟩, ⟨0, .passThrough 1 .b8, true⟩, ⟨1, .controlBits 1, false⟩]⟩ :
      Expander).WellFormed [.b8, .bit] := by
  decide +kernel

theorem refuses_wide_expansion :
    ¬(⟨[⟨0, .expandBits 1 .b128, false⟩]⟩ : Expander).WellFormed [.b128] := by
  decide +kernel

theorem refuses_gap : ¬(⟨[⟨1, .passThrough 1 .b8, false⟩]⟩ : Expander).WellFormed [.b8, .b8] := by
  decide +kernel

theorem refuses_storage_mismatch :
    ¬(⟨[⟨0, .expandBits 1 .b8, false⟩]⟩ : Expander).WellFormed [.b16] := by
  decide +kernel

/-- A byte column read as a five-bit word leaves its top three bits free: {05} and {85} are both
bytes and agree on bits 0 to 4, and bit 7 tells them apart. -/
theorem byte_leaves_high_bits_free :
    let x : Expander := ⟨[⟨0, .expandBits 1 .b8, false⟩]⟩
    ColumnType.b8.Contains (ofNat 0x05) ∧ ColumnType.b8.Contains (ofNat 0x85) ∧
      (∀ v, v < 5 →
        x.virtualTrace (fun _ _ => ofNat 0x05) v 0 = x.virtualTrace (fun _ _ => ofNat 0x85) v 0) ∧
      x.virtualTrace (fun _ _ => ofNat 0x05) 7 0 ≠ x.virtualTrace (fun _ _ => ofNat 0x85) 7 0 := by
  decide +kernel

/-- Cell (0, 3) of a four-row table is pinned to public input 1, {57}. -/
theorem boundary_holds :
    (⟨0, 3, .publicInput 1⟩ : BoundaryConstraint).Holds
      (fun _ r => if r = 3 then ofNat 0x57 else 0) 1 4 [0, ofNat 0x57] := by
  decide +kernel

theorem boundary_refuses_missing_input :
    ¬(⟨0, 3, .publicInput 2⟩ : BoundaryConstraint).Holds (fun _ _ => 0) 1 4 [0, 0] := by
  decide +kernel

theorem boundary_refuses_row_at_height :
    ¬(⟨0, 4, .constant 0⟩ : BoundaryConstraint).Holds (fun _ _ => 0) 1 4 [] := by
  decide +kernel

theorem chiplet_boundary_pins_constants :
    (⟨0, 0, .constant 1⟩ : BoundaryConstraint).Constant ∧
      ¬(⟨0, 0, .publicInput 0⟩ : BoundaryConstraint).Constant := by
  decide +kernel

/-- Every shape's values on the four rows of a table of `2 ^ 2` rows. -/
theorem shapes_on_four_rows :
    let a : GF256 := ofNat 0x11
    let b : GF256 := ofNat 0x22
    let rows := fun (s : FixedShape) => (List.range 4).map fun r => s.valueAtRow r 2
    rows .firstRow = [1, 0, 0, 0] ∧ rows .lastRow = [1, 1, 1, 0] ∧
      rows (.custom [true, false]) = [0, 1, 0, 0] ∧ rows (.periodic 2 [a, b]) = [a, b, a, b] ∧
      rows (.sparse [(2, a)]) = [0, 0, a, 0] ∧ rows (.dense [a, b, b, a]) = [a, b, b, a] ∧
      rows (.cadence 2 1 1 [a, b]) = [0, a, b, 0] ∧
      rows (.segments [⟨1, 1, 0, [a]⟩, ⟨1, 2, 2, [b]⟩]) = [a, 0, b, b] := by
  decide +kernel

theorem refuses_period_three : ¬(FixedShape.periodic 3 [0, 0, 0]).Valid .b8 2 := by
  decide +kernel

theorem refuses_short_dense : ¬(FixedShape.dense [0, 0, 0]).Valid .b8 2 := by
  decide +kernel

theorem refuses_overlapping_segments :
    ¬(FixedShape.segments [⟨2, 1, 0, [0, 0]⟩, ⟨1, 1, 1, [0]⟩]).Valid .b8 2 := by
  decide +kernel

theorem refuses_bit_value_two : ¬(FixedShape.dense [0, 1, ofNat 2, 0]).Valid .bit 2 := by
  decide +kernel

theorem heights_admitted : (⟨4, [0, 32]⟩ : Heights).Admitted 2 := by decide +kernel

theorem heights_refuse_tall_chiplet : ¬(⟨4, [33]⟩ : Heights).Admitted 1 := by decide +kernel

theorem heights_refuse_count : ¬(⟨4, [4]⟩ : Heights).Admitted 2 := by decide +kernel

end Hekate.Tests
