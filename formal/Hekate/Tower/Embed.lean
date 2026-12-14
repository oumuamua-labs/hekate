-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Tower.Compute
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Each level inside the next

A level of the tower sits in the next as the elements whose high half is zero, and hekate
stores a field element of a narrow type as its tower coordinates, the high ones zero. The
coordinates tell the two apart: below `2 ^ m`, for `m` at most the lower level's width, an
element's high half is zero and its low half is below `2 ^ m` (`toNat_lt_two_pow_iff`).
The lifts from each level to the next and to GF(2²⁵⁶) (`GF8.toGF16` to `GF128.toGF256`,
`GF8.toGF256` to `GF64.toGF256`) keep the coordinates (`toNat_mk_zero`).

A pair of halves names one element, lo + ω·hi with ω the generator of the
level over the one below, and no other pair names it (`mk_eq_C_add_omega_mul`,
`mk_inj`): the halves of a value stored in two columns are unique.

Each lift into GF(2²⁵⁶) keeps sums, products and inverses (`GF8.toGF256_add`,
`GF8.toGF256_mul`, `GF8.toGF256_inv` and their like for each level) and tells elements apart
(`GF8.toGF256_injective` and its like), which is what lets a lowering proved over GF(2²⁵⁶)
compute an operation of a narrower field. A lift keeps coordinates, and below a level's
width GF(2²⁵⁶)'s product on coordinates is that level's (`mul256_low`), which gives products
without comparing the levels' field instances, a comparison that costs the kernel seconds.
-/

@[expose] public section

namespace Hekate

open Coords

section Generic

variable {K : Type*} [AddZeroClass K] [Coords K] {a b : K}

theorem toNat_mk_zero (x : K) : toNat (⟨x, 0⟩ : QuadraticAlgebra K a b) = toNat x := by
  rw [toNat_quadratic]
  simp [Coords.toNat_zero]

/-- An element's coordinates are below `2 ^ m`, for `m` at most the lower level's width, exactly
when its high half is zero and its low half's coordinates are below `2 ^ m`. -/
theorem toNat_lt_two_pow_iff {z : QuadraticAlgebra K a b} {m : ℕ} (hm : m ≤ width K) :
    toNat z < 2 ^ m ↔ z.im = 0 ∧ toNat z.re < 2 ^ m := by
  rw [toNat_quadratic]
  constructor
  · intro h
    have him : toNat z.im = 0 := by
      by_contra hne
      have : 2 ^ width K ≤ 2 ^ width K * toNat z.im := Nat.le_mul_of_pos_right _ (by omega)
      have : 2 ^ m ≤ 2 ^ width K := Nat.pow_le_pow_right (by norm_num) hm
      omega
    refine ⟨Coords.toNat_injective (by rw [him, Coords.toNat_zero]), ?_⟩
    rw [him, mul_zero, zero_add] at h
    exact h
  · rintro ⟨him, hre⟩
    rw [him, Coords.toNat_zero, mul_zero, zero_add]
    exact hre

theorem toNat_lt_two_pow_iff_mk {z : QuadraticAlgebra K a b} {m : ℕ} (hm : m ≤ width K) :
    toNat z < 2 ^ m ↔ ∃ x : K, toNat x < 2 ^ m ∧ z = ⟨x, 0⟩ := by
  rw [toNat_lt_two_pow_iff hm]
  constructor
  · rintro ⟨him, hre⟩
    exact ⟨z.re, hre, QuadraticAlgebra.ext rfl him⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩

end Generic

section Halves

variable {K : Type*} [CommRing K] {a b : K}

/-- A pair of halves names lo + ω·hi. -/
theorem mk_eq_C_add_omega_mul (lo hi : K) :
    (⟨lo, hi⟩ : QuadraticAlgebra K a b) =
      QuadraticAlgebra.C lo + QuadraticAlgebra.omega * QuadraticAlgebra.C hi := by
  ext <;> simp

end Halves

/-- Two pairs of halves name one element only when they are one pair. -/
theorem mk_inj {K : Type*} {a b lo hi lo' hi' : K} :
    (⟨lo, hi⟩ : QuadraticAlgebra K a b) = ⟨lo', hi'⟩ ↔ lo = lo' ∧ hi = hi' :=
  QuadraticAlgebra.ext_iff

/-- An element of GF(2⁸) in GF(2¹⁶): the low half, the high half zero. -/
def GF8.toGF16 (x : GF8) : GF16 := (⟨x, 0⟩ : QuadraticAlgebra GF8 τ8 1)

/-- An element of GF(2¹⁶) in GF(2³²). -/
def GF16.toGF32 (x : GF16) : GF32 := (⟨x, 0⟩ : QuadraticAlgebra GF16 τ16 1)

/-- An element of GF(2³²) in GF(2⁶⁴). -/
def GF32.toGF64 (x : GF32) : GF64 := (⟨x, 0⟩ : QuadraticAlgebra GF32 τ32 1)

/-- An element of GF(2⁶⁴) in GF(2¹²⁸). -/
def GF64.toGF128 (x : GF64) : GF128 := (⟨x, 0⟩ : QuadraticAlgebra GF64 τ64 1)

/-- An element of GF(2¹²⁸) in GF(2²⁵⁶). -/
def GF128.toGF256 (x : GF128) : GF256 := (⟨x, 0⟩ : QuadraticAlgebra GF128 τ128 1)

/-- An element of GF(2⁶⁴) in GF(2²⁵⁶). -/
def GF64.toGF256 (x : GF64) : GF256 := x.toGF128.toGF256

/-- An element of GF(2³²) in GF(2²⁵⁶). -/
def GF32.toGF256 (x : GF32) : GF256 := x.toGF64.toGF256

/-- An element of GF(2¹⁶) in GF(2²⁵⁶). -/
def GF16.toGF256 (x : GF16) : GF256 := x.toGF32.toGF256

/-- An element of GF(2⁸) in GF(2²⁵⁶). -/
def GF8.toGF256 (x : GF8) : GF256 := x.toGF16.toGF256

section Lift

variable {K : Type*} [Add K] [Coords K] {f : K → GF256}

/-- A map into GF(2²⁵⁶) that keeps coordinates keeps sums. -/
theorem lift_add (hf : ∀ x, toNat (f x) = toNat x) (x y : K) : f (x + y) = f x + f y := by
  apply toNat_injective
  simp only [toNat_add, hf]

/-- A map into GF(2²⁵⁶) that keeps coordinates keeps products, when GF(2²⁵⁶)'s product on
coordinates is the source's below the source's width. -/
theorem lift_mul [Mul K] {mul : ℕ → ℕ → ℕ} (hf : ∀ x, toNat (f x) = toNat x)
    (hmul : ∀ x y : K, toNat (x * y) = mul (toNat x) (toNat y))
    (hlow : ∀ a b, a < 2 ^ width K → b < 2 ^ width K → mul256 a b = mul a b) (x y : K) :
    f (x * y) = f x * f y := by
  apply toNat_injective
  rw [toNat_mul256, hf, hf, hf, hmul, hlow _ _ (toNat_lt x) (toNat_lt y)]

end Lift

/-- A map between fields that keeps products, 1 and 0 keeps inverses. -/
theorem map_inv_of_mul {F G : Type*} [Field F] [Field G] {g : F → G}
    (hmul : ∀ x y, g (x * y) = g x * g y) (hone : g 1 = 1) (hzero : g 0 = 0) (x : F) :
    g x⁻¹ = (g x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [inv_zero, hzero, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (by rw [← hmul, mul_inv_cancel₀ hx, hone])

theorem GF128.toNat_toGF256 (x : GF128) : toNat x.toGF256 = toNat x := toNat_mk_zero x

theorem GF64.toNat_toGF256 (x : GF64) : toNat x.toGF256 = toNat x :=
  (GF128.toNat_toGF256 x.toGF128).trans (toNat_mk_zero x)

theorem GF32.toNat_toGF256 (x : GF32) : toNat x.toGF256 = toNat x :=
  (GF64.toNat_toGF256 x.toGF64).trans (toNat_mk_zero x)

theorem GF16.toNat_toGF256 (x : GF16) : toNat x.toGF256 = toNat x :=
  (GF32.toNat_toGF256 x.toGF32).trans (toNat_mk_zero x)

theorem GF8.toNat_toGF256 (x : GF8) : toNat x.toGF256 = toNat x :=
  (GF16.toNat_toGF256 x.toGF16).trans (toNat_mk_zero x)

theorem GF128.toGF256_injective : Function.Injective GF128.toGF256 := fun a b h =>
  toNat_injective (by rw [← GF128.toNat_toGF256 a, ← GF128.toNat_toGF256 b, h])

theorem GF64.toGF256_injective : Function.Injective GF64.toGF256 := fun a b h =>
  toNat_injective (by rw [← GF64.toNat_toGF256 a, ← GF64.toNat_toGF256 b, h])

theorem GF32.toGF256_injective : Function.Injective GF32.toGF256 := fun a b h =>
  toNat_injective (by rw [← GF32.toNat_toGF256 a, ← GF32.toNat_toGF256 b, h])

theorem GF16.toGF256_injective : Function.Injective GF16.toGF256 := fun a b h =>
  toNat_injective (by rw [← GF16.toNat_toGF256 a, ← GF16.toNat_toGF256 b, h])

theorem GF8.toGF256_injective : Function.Injective GF8.toGF256 := fun a b h =>
  toNat_injective (by rw [← GF8.toNat_toGF256 a, ← GF8.toNat_toGF256 b, h])

theorem GF128.toGF256_add (x y : GF128) : (x + y).toGF256 = x.toGF256 + y.toGF256 :=
  lift_add GF128.toNat_toGF256 x y

theorem GF64.toGF256_add (x y : GF64) : (x + y).toGF256 = x.toGF256 + y.toGF256 :=
  lift_add GF64.toNat_toGF256 x y

theorem GF32.toGF256_add (x y : GF32) : (x + y).toGF256 = x.toGF256 + y.toGF256 :=
  lift_add GF32.toNat_toGF256 x y

theorem GF16.toGF256_add (x y : GF16) : (x + y).toGF256 = x.toGF256 + y.toGF256 :=
  lift_add GF16.toNat_toGF256 x y

theorem GF8.toGF256_add (x y : GF8) : (x + y).toGF256 = x.toGF256 + y.toGF256 :=
  lift_add GF8.toNat_toGF256 x y

theorem GF128.toGF256_mul (x y : GF128) : (x * y).toGF256 = x.toGF256 * y.toGF256 :=
  lift_mul GF128.toNat_toGF256 toNat_mul128 (fun _ _ ha hb => mul256_low ha hb) x y

theorem GF64.toGF256_mul (x y : GF64) : (x * y).toGF256 = x.toGF256 * y.toGF256 :=
  lift_mul GF64.toNat_toGF256 toNat_mul64 (fun a b ha hb => by
    have ha : a < 2 ^ 64 := ha
    have hb : b < 2 ^ 64 := hb
    rw [mul256_low (ha.trans (by norm_num)) (hb.trans (by norm_num)), mul128_low ha hb]) x y

theorem GF32.toGF256_mul (x y : GF32) : (x * y).toGF256 = x.toGF256 * y.toGF256 :=
  lift_mul GF32.toNat_toGF256 toNat_mul32 (fun a b ha hb => by
    have ha : a < 2 ^ 32 := ha
    have hb : b < 2 ^ 32 := hb
    rw [mul256_low (ha.trans (by norm_num)) (hb.trans (by norm_num)),
      mul128_low (ha.trans (by norm_num)) (hb.trans (by norm_num)), mul64_low ha hb]) x y

theorem GF16.toGF256_mul (x y : GF16) : (x * y).toGF256 = x.toGF256 * y.toGF256 :=
  lift_mul GF16.toNat_toGF256 toNat_mul16 (fun a b ha hb => by
    have ha : a < 2 ^ 16 := ha
    have hb : b < 2 ^ 16 := hb
    rw [mul256_low (ha.trans (by norm_num)) (hb.trans (by norm_num)),
      mul128_low (ha.trans (by norm_num)) (hb.trans (by norm_num)),
      mul64_low (ha.trans (by norm_num)) (hb.trans (by norm_num)), mul32_low ha hb]) x y

theorem GF8.toGF256_mul (x y : GF8) : (x * y).toGF256 = x.toGF256 * y.toGF256 :=
  lift_mul GF8.toNat_toGF256 toNat_mul8 (fun a b ha hb => by
    have ha : a < 2 ^ 8 := ha
    have hb : b < 2 ^ 8 := hb
    rw [mul256_low (ha.trans (by norm_num)) (hb.trans (by norm_num)),
      mul128_low (ha.trans (by norm_num)) (hb.trans (by norm_num)),
      mul64_low (ha.trans (by norm_num)) (hb.trans (by norm_num)),
      mul32_low (ha.trans (by norm_num)) (hb.trans (by norm_num)), mul16_low ha hb]) x y

theorem GF128.toGF256_inv (x : GF128) : x⁻¹.toGF256 = x.toGF256⁻¹ :=
  map_inv_of_mul GF128.toGF256_mul rfl rfl x

theorem GF64.toGF256_inv (x : GF64) : x⁻¹.toGF256 = x.toGF256⁻¹ :=
  map_inv_of_mul GF64.toGF256_mul rfl rfl x

theorem GF32.toGF256_inv (x : GF32) : x⁻¹.toGF256 = x.toGF256⁻¹ :=
  map_inv_of_mul GF32.toGF256_mul rfl rfl x

theorem GF16.toGF256_inv (x : GF16) : x⁻¹.toGF256 = x.toGF256⁻¹ :=
  map_inv_of_mul GF16.toGF256_mul rfl rfl x

theorem GF8.toGF256_inv (x : GF8) : x⁻¹.toGF256 = x.toGF256⁻¹ :=
  map_inv_of_mul GF8.toGF256_mul rfl rfl x

end Hekate
