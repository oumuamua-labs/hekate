-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Tower.GF8
public import Mathlib.Algebra.QuadraticAlgebra.Defs

/-!
# Tower coordinates

hekate-math stores an element of each level as an integer (`BlockN`), and a program id hashes each
constant as the bytes of such an integer. The model therefore needs one reading of an element as a
number, `Coords.toNat`. In GF(2⁸) bit `k` of the number is the coefficient of xᵏ, and a level above
GF(2⁸) holds its low half's coordinates under its high half's: `2^w · hi + lo` for halves of `w` bits,
as `Block16::new`, `Block32::new`, `Block64::new`, `Block128::new` and `Block256::new` lay them out.

With this reading, addition is the exclusive or of coordinates (`toNat_add`), the fact every
packing of bits into a word relies on. `Hekate.Tower.Levels` gives each level its instance, and
the known answers of `HekateTests.Tower` are stated through it.
-/

@[expose] public section

namespace Hekate

/-- The tower coordinates of a field of `2 ^ width` elements, read as a number. -/
class Coords (K : Type*) [Add K] where
  width : ℕ
  toNat : K → ℕ
  ofNat : ℕ → K
  toNat_lt : ∀ x, toNat x < 2 ^ width
  ofNat_toNat : ∀ x, ofNat (toNat x) = x
  toNat_ofNat : ∀ v, v < 2 ^ width → toNat (ofNat v) = v
  toNat_add : ∀ x y, toNat (x + y) = toNat x ^^^ toNat y

namespace Coords

instance : Coords GF8 where
  width := 8
  toNat a := a.val.toNat
  ofNat v := ⟨BitVec.ofNat 8 v⟩
  toNat_lt a := a.val.isLt
  ofNat_toNat a := GF8.ext (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  toNat_ofNat v hv := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  toNat_add a b := BitVec.toNat_xor _ _

theorem toNat_two_pow_mul_add_xor {w hi hi' lo lo' : ℕ} (hlo : lo < 2 ^ w) (hlo' : lo' < 2 ^ w) :
    (2 ^ w * hi + lo) ^^^ (2 ^ w * hi' + lo') = 2 ^ w * (hi ^^^ hi') + (lo ^^^ lo') := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hlo, Nat.testBit_two_pow_mul_add _ hlo',
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hlo hlo')]
  split <;> simp

theorem toNat_zero {K : Type*} [AddZeroClass K] [Coords K] : toNat (0 : K) = 0 := by
  have h := toNat_add (0 : K) 0
  rw [add_zero, Nat.xor_self] at h
  exact h

variable {K : Type*} [Add K] [Coords K] {a b : K}

theorem toNat_injective : Function.Injective (toNat : K → ℕ) := fun x y h => by
  rw [← ofNat_toNat x, ← ofNat_toNat y, h]

instance : Coords (QuadraticAlgebra K a b) where
  width := 2 * width K
  toNat z := 2 ^ width K * toNat z.im + toNat z.re
  ofNat v := ⟨ofNat (v % 2 ^ width K), ofNat (v / 2 ^ width K)⟩
  toNat_lt z := by
    have hre := toNat_lt z.re
    have him := toNat_lt z.im
    rw [two_mul, pow_add]
    nlinarith
  ofNat_toNat z := by
    have hre := toNat_lt z.re
    ext
    · show ofNat ((2 ^ width K * toNat z.im + toNat z.re) % 2 ^ width K) = z.re
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hre, ofNat_toNat]
    · show ofNat ((2 ^ width K * toNat z.im + toNat z.re) / 2 ^ width K) = z.im
      rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hre, add_zero, ofNat_toNat]
  toNat_ofNat v hv := by
    have hlo : v % 2 ^ width K < 2 ^ width K := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hhi : v / 2 ^ width K < 2 ^ width K := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, ← two_mul]
      exact hv
    show 2 ^ width K * toNat (ofNat (v / 2 ^ width K) : K) + toNat (ofNat (v % 2 ^ width K) : K) = v
    rw [toNat_ofNat _ hlo, toNat_ofNat _ hhi, Nat.div_add_mod]
  toNat_add z w := by
    show 2 ^ width K * toNat (z.im + w.im) + toNat (z.re + w.re) =
      (2 ^ width K * toNat z.im + toNat z.re) ^^^ (2 ^ width K * toNat w.im + toNat w.re)
    rw [toNat_two_pow_mul_add_xor (toNat_lt z.re) (toNat_lt w.re), toNat_add, toNat_add]

theorem toNat_quadratic (z : QuadraticAlgebra K a b) :
    toNat z = 2 ^ width K * toNat z.im + toNat z.re := rfl

theorem width_quadratic : width (QuadraticAlgebra K a b) = 2 * width K := rfl

theorem toNat_mod_two_pow (z : QuadraticAlgebra K a b) : toNat z % 2 ^ width K = toNat z.re := by
  rw [toNat_quadratic, Nat.mul_add_mod, Nat.mod_eq_of_lt (toNat_lt z.re)]

theorem toNat_div_two_pow (z : QuadraticAlgebra K a b) : toNat z / 2 ^ width K = toNat z.im := by
  rw [toNat_quadratic, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (toNat_lt z.re),
    add_zero]

end Coords

end Hekate
