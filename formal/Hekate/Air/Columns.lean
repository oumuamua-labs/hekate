-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Tower.Embed
public import Hekate.Tower.Levels

/-!
# Columns

A commitment over GF(2¹²⁸) by itself binds a committed cell only to GF(2¹²⁸), while an
AIR may trust a column's type, for instance that a public value copied into a byte column
fits in a byte. hekate closes the gap in the commitment: its batch over each column's
declared field binds every cell to that field, and an AIR needs no constraint to keep a
cell in range (`hekate_core::trace::ColumnType`, and `RingSwitchPlan::new`, which joins a
bit-expanded column's planes to a unit over GF(2) and a column read only whole to a unit
over its own field). The relation therefore holds every cell to its column's field.

The field of a type of width `w` is the span of the first `w` tower coordinates,
the elements whose coordinates stop below bit `w` (`ColumnType.Contains`). A `Bit`
cell is then 0 or 1 (`contains_bit`), and a cell of a column of `m` bits is the
lift of an element of GF(2ᵐ), the tower's own copy of that field (`contains_b8` to
`contains_b128`). Which element a cell holds is still the constraints' business.
-/

@[expose] public section

namespace Hekate

/-- hekate's `ColumnType`: the field a column's cells lie in. -/
inductive ColumnType where
  | bit
  | b8
  | b16
  | b32
  | b64
  | b128
deriving DecidableEq, Repr

namespace ColumnType

/-- The type's width in bits: 1 for `Bit`, `N` for `BN`. -/
def width : ColumnType → ℕ
  | bit => 1
  | b8 => 8
  | b16 => 16
  | b32 => 32
  | b64 => 64
  | b128 => 128

/-- The cell lies in the type's field: its tower coordinates stop below the type's width. -/
def Contains (t : ColumnType) (v : GF256) : Prop := Coords.toNat v < 2 ^ t.width

instance (t : ColumnType) (v : GF256) : Decidable (t.Contains v) :=
  inferInstanceAs (Decidable (Coords.toNat v < 2 ^ t.width))

theorem toNat_one : Coords.toNat (1 : GF256) = 1 := by decide +kernel

theorem contains_bit {v : GF256} : bit.Contains v ↔ v = 0 ∨ v = 1 := by
  have hzero : Coords.toNat (0 : GF256) = 0 := by decide +kernel
  have hinj : ∀ a b : GF256, Coords.toNat a = Coords.toNat b → a = b := fun a b h => by
    rw [← Coords.ofNat_toNat a, ← Coords.ofNat_toNat b, h]
  constructor
  · intro h
    have h2 : Coords.toNat v < 2 := h
    rcases (by omega : Coords.toNat v = 0 ∨ Coords.toNat v = 1) with h0 | h1
    · exact Or.inl (hinj _ _ (h0.trans hzero.symm))
    · exact Or.inr (hinj _ _ (h1.trans toNat_one.symm))
  · rintro (rfl | rfl)
    · show Coords.toNat (0 : GF256) < 2 ^ 1
      rw [hzero]
      norm_num
    · show Coords.toNat (1 : GF256) < 2 ^ 1
      rw [toNat_one]
      norm_num

theorem contains_b128 {v : GF256} : b128.Contains v ↔ ∃ x : GF128, v = x.toGF256 := by
  refine (toNat_lt_two_pow_iff_mk (z := (v : QuadraticAlgebra GF128 τ128 1)) (m := 128)
    (by decide)).trans ?_
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, (Coords.toNat_lt x).trans_eq (by decide), rfl⟩

theorem contains_b64 {v : GF256} : b64.Contains v ↔ ∃ x : GF64, v = x.toGF256 := by
  refine (toNat_lt_two_pow_iff_mk (z := (v : QuadraticAlgebra GF128 τ128 1)) (m := 64)
    (by decide)).trans ?_
  constructor
  · rintro ⟨y₁, h₁, rfl⟩
    obtain ⟨x, -, rfl⟩ :=
      (toNat_lt_two_pow_iff_mk (z := (y₁ : QuadraticAlgebra GF64 τ64 1)) (by decide)).mp h₁
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.toGF128, (toNat_mk_zero (a := τ64) (b := 1) x).trans_lt
      ((Coords.toNat_lt x).trans_eq (by decide)), rfl⟩

theorem contains_b32 {v : GF256} : b32.Contains v ↔ ∃ x : GF32, v = x.toGF256 := by
  refine (toNat_lt_two_pow_iff_mk (z := (v : QuadraticAlgebra GF128 τ128 1)) (m := 32)
    (by decide)).trans ?_
  constructor
  · rintro ⟨y₁, h₁, rfl⟩
    obtain ⟨y₂, h₂, rfl⟩ :=
      (toNat_lt_two_pow_iff_mk (z := (y₁ : QuadraticAlgebra GF64 τ64 1)) (by decide)).mp h₁
    obtain ⟨x, -, rfl⟩ :=
      (toNat_lt_two_pow_iff_mk (z := (y₂ : QuadraticAlgebra GF32 τ32 1)) (by decide)).mp h₂
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.toGF64.toGF128, ((toNat_mk_zero (a := τ64) (b := 1) x.toGF64).trans
      (toNat_mk_zero (a := τ32) (b := 1) x)).trans_lt
        ((Coords.toNat_lt x).trans_eq (by decide)), rfl⟩

theorem contains_b16 {v : GF256} : b16.Contains v ↔ ∃ x : GF16, v = x.toGF256 := by
  refine (toNat_lt_two_pow_iff_mk (z := (v : QuadraticAlgebra GF128 τ128 1)) (m := 16)
    (by decide)).trans ?_
  constructor
  · rintro ⟨y₁, h₁, rfl⟩
    obtain ⟨y₂, h₂, rfl⟩ :=
      (toNat_lt_two_pow_iff_mk (z := (y₁ : QuadraticAlgebra GF64 τ64 1)) (by decide)).mp h₁
    obtain ⟨y₃, h₃, rfl⟩ :=
      (toNat_lt_two_pow_iff_mk (z := (y₂ : QuadraticAlgebra GF32 τ32 1)) (by decide)).mp h₂
    obtain ⟨x, -, rfl⟩ :=
      (toNat_lt_two_pow_iff_mk (z := (y₃ : QuadraticAlgebra GF16 τ16 1)) (by decide)).mp h₃
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.toGF32.toGF64.toGF128, ((toNat_mk_zero (a := τ64) (b := 1) x.toGF32.toGF64).trans
      ((toNat_mk_zero (a := τ32) (b := 1) x.toGF32).trans
        (toNat_mk_zero (a := τ16) (b := 1) x))).trans_lt
          ((Coords.toNat_lt x).trans_eq (by decide)), rfl⟩

theorem contains_b8 {v : GF256} : b8.Contains v ↔ ∃ x : GF8, v = x.toGF256 := by
  refine (toNat_lt_two_pow_iff_mk (z := (v : QuadraticAlgebra GF128 τ128 1)) (m := 8)
    (by decide)).trans ?_
  constructor
  · rintro ⟨y₁, h₁, rfl⟩
    obtain ⟨y₂, h₂, rfl⟩ :=
      (toNat_lt_two_pow_iff_mk (z := (y₁ : QuadraticAlgebra GF64 τ64 1)) (by decide)).mp h₁
    obtain ⟨y₃, h₃, rfl⟩ :=
      (toNat_lt_two_pow_iff_mk (z := (y₂ : QuadraticAlgebra GF32 τ32 1)) (by decide)).mp h₂
    obtain ⟨y₄, h₄, rfl⟩ :=
      (toNat_lt_two_pow_iff_mk (z := (y₃ : QuadraticAlgebra GF16 τ16 1)) (by decide)).mp h₃
    obtain ⟨x, -, rfl⟩ :=
      (toNat_lt_two_pow_iff_mk (z := (y₄ : QuadraticAlgebra GF8 τ8 1)) (by decide)).mp h₄
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.toGF16.toGF32.toGF64.toGF128,
      ((toNat_mk_zero (a := τ64) (b := 1) x.toGF16.toGF32.toGF64).trans
        ((toNat_mk_zero (a := τ32) (b := 1) x.toGF16.toGF32).trans
          ((toNat_mk_zero (a := τ16) (b := 1) x.toGF16).trans
            (toNat_mk_zero (a := τ8) (b := 1) x)))).trans_lt
              ((Coords.toNat_lt x).trans_eq (by decide)), rfl⟩

end ColumnType

end Hekate
