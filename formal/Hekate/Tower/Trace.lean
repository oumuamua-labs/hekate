-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The trace, and one level of the tower

Each level of the tower is the quadratic extension `QuadraticAlgebra K τ 1` of the level below,
where ω² = τ + ω, and Mathlib makes it a field once X² = τ + X has no root in `K` (`NoRoot τ`).
The difficulty is to prove that hypothesis at every level without computing in fields of 2¹²⁸
elements. The absolute trace resolves it [LN97, §2.3]. Over a field of 2ⁿ elements,
`trace n y = y + y² + ⋯ + y^(2^(n-1))`, and r² = τ + r has a root only where `trace n τ = 0`,
the direction of the Artin–Schreier criterion the tower needs (`noRoot_of_trace`).

It remains to find, at each level, a τ of nonzero trace. Squaring is additive in characteristic
two, and the Frobenius map y ↦ y^(2ⁿ) fixes `K` and moves ω to the other root of X² = τ + X,
ω^(2ⁿ) = ω + 1 (`omega_pow_card`). Hence the trace of t·ω over the extension is the trace of `t`
over `K` (`trace_mul_omega`), and τ·ω, the next level's τ, keeps the trace 1 of τ.
`Hekate.Tower.Levels` starts this induction at GF(2⁸) and climbs it to GF(2²⁵⁶).

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, second edition, Cambridge University Press, 1997.
-/

@[expose] public section

namespace Hekate

open Finset Polynomial QuadraticAlgebra

section Card

variable {K : Type*}

instance {a b : K} [Fintype K] : Fintype (QuadraticAlgebra K a b) :=
  Fintype.ofEquiv (K × K) (equivProd a b).symm

theorem card_quadratic [Fintype K] (a b : K) :
    Fintype.card (QuadraticAlgebra K a b) = Fintype.card K ^ 2 := by
  rw [Fintype.card_congr (equivProd a b), Fintype.card_prod, sq]

end Card

variable {K : Type*} [Field K]

/-- `y + y² + y⁴ + ⋯ + y^(2^(n-1))`: the absolute trace of a field of `2ⁿ` elements. -/
def trace (n : ℕ) (y : K) : K := ∑ i ∈ range n, y ^ 2 ^ i

/-- No `r` meets r² = τ + r: the hypothesis of Mathlib's `Field (QuadraticAlgebra K τ 1)`, stated
over `Field K` once, which keeps every level's `r ^ 2` on the instance path that `Field` takes. -/
abbrev NoRoot (τ : K) : Prop := ∀ r : K, r ^ 2 ≠ τ + 1 * r

theorem pow_two_pow_card [Fintype K] {n : ℕ} (hcard : Fintype.card K = 2 ^ n) (y : K) :
    y ^ 2 ^ n = y := by
  rw [← hcard]
  exact FiniteField.pow_card y

theorem trace_sq [Fintype K] {n : ℕ} (hcard : Fintype.card K = 2 ^ n) (y : K) :
    trace n (y ^ 2) = trace n y := by
  have hshift : ∀ i, (y ^ 2) ^ 2 ^ i = y ^ 2 ^ (i + 1) := fun i => by
    rw [← pow_mul, pow_succ, mul_comm]
  have h := sum_range_succ' (fun i => y ^ 2 ^ i) n
  rw [sum_range_succ, pow_two_pow_card hcard, pow_zero, pow_one] at h
  simp only [trace, hshift]
  exact (add_right_cancel h).symm

theorem omega_sq {τ : K} : (ω : QuadraticAlgebra K τ 1) ^ 2 = algebraMap K _ τ + ω := by
  rw [omega_pow_two_eq_add, one_smul, Algebra.smul_def, mul_one]

theorem algebraMap_pow_card [Fintype K] {n : ℕ} {τ : K} (hcard : Fintype.card K = 2 ^ n)
    (r : K) :
    algebraMap K (QuadraticAlgebra K τ 1) r ^ 2 ^ n = algebraMap K _ r := by
  rw [← map_pow, pow_two_pow_card hcard]

section CharTwo

variable [CharP K 2]

instance {a b : K} : CharP (QuadraticAlgebra K a b) 2 :=
  charP_of_injective_algebraMap algebraMap_injective 2

theorem trace_add (n : ℕ) (y z : K) : trace n (y + z) = trace n y + trace n z := by
  simp only [trace, ← sum_add_distrib, add_pow_char_pow]

variable [Fintype K] {n : ℕ}

/-- No `r` in `K` meets r² = τ + r when `trace n τ ≠ 0`: the direction of Artin–Schreier the
tower needs. -/
theorem noRoot_of_trace (hcard : Fintype.card K = 2 ^ n) {τ : K} (hτ : trace n τ ≠ 0) :
    NoRoot τ := by
  intro r hr
  apply hτ
  have hτr : τ = r ^ 2 + r := by
    rw [hr, one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hτr, trace_add, trace_sq hcard, CharTwo.add_self_eq_zero]

section Level

variable {τ : K} [Fact (NoRoot τ)]

local notation "L" => QuadraticAlgebra K τ 1

/-- Frobenius of order `2ⁿ` moves ω to the other root of X² = τ + X. -/
theorem omega_pow_card (hcard : Fintype.card K = 2 ^ n) : (ω : L) ^ 2 ^ n = ω + 1 := by
  have hz : ((ω : L) ^ 2 ^ n) ^ 2 = algebraMap K L τ + ω ^ 2 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, omega_sq, add_pow_char_pow, algebraMap_pow_card hcard]
  have hroot : ∀ w : L, w ^ 2 = algebraMap K L τ + w → w = ω ∨ w = ω + 1 := by
    intro w hw
    have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
    have hprod : (w + ω) * (w + ω + 1) = 0 := by
      linear_combination hw + omega_sq (K := K) (τ := τ) +
        (w * ω + w + ω + algebraMap K L τ) * h2
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (CharTwo.add_eq_zero.mp h)
    · rw [add_assoc] at h
      exact Or.inr (CharTwo.add_eq_zero.mp h)
  have hn : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hcard
    exact (Fintype.one_lt_card (α := K)).ne' hcard
  have hmoved : (ω : L) ^ 2 ^ n ≠ ω := by
    intro hfix
    have hall : ∀ y : L, y ^ 2 ^ n = y := by
      intro y
      have hy : y = algebraMap K L y.re + algebraMap K L y.im * ω := by
        ext <;> simp
      rw [hy, add_pow_char_pow, mul_pow, algebraMap_pow_card hcard, algebraMap_pow_card hcard,
        hfix]
    have hp0 : (X ^ 2 ^ n - X : L[X]) ≠ 0 := X_pow_sub_X_ne_zero (Nat.one_lt_two_pow hn)
    have hsub : (univ : Finset L).val ⊆ (X ^ 2 ^ n - X : L[X]).roots := by
      intro y _
      rw [mem_roots hp0]
      simp [hall y]
    have hle := card_le_degree_of_subset_roots hsub
    rw [card_univ, natDegree_X_pow_sub_X (Nat.one_lt_two_pow hn), card_quadratic, hcard,
      ← pow_mul] at hle
    have hlt : 2 ^ n < 2 ^ (n * 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  rcases hroot _ hz with h | h
  · exact absurd h hmoved
  · exact h

/-- The next level's τ, τ·ω, has the trace of τ. -/
theorem trace_mul_omega (hcard : Fintype.card K = 2 ^ n) (t : K) :
    trace (2 * n) (algebraMap K L t * ω) = algebraMap K L (trace n t) := by
  have hshift : ∀ i, (algebraMap K L t * ω) ^ 2 ^ (n + i) =
      (algebraMap K L t * (ω + 1)) ^ 2 ^ i := by
    intro i
    rw [pow_add, pow_mul, mul_pow, algebraMap_pow_card hcard, omega_pow_card hcard]
  have hsum : algebraMap K L t * ω + algebraMap K L t * (ω + 1) = algebraMap K L t := by
    rw [mul_add, mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  simp only [trace, two_mul, sum_range_add, hshift, ← sum_add_distrib, ← add_pow_char_pow, hsum,
    map_sum, map_pow]

end Level

end CharTwo

end Hekate
