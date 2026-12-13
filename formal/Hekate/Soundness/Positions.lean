-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.NNRat
public import Hekate.Soundness.LogUp
public import Mathlib.Data.Fintype.Pi

/-!
# Positions from a weighted sum

A `Lookup` bus cancels position by position, while the verifier checks one sum: each row's
fractions are weighted by eq(r, y) at a point r drawn for the bus (`BusGroup::row_weight`),
the row's position y read lowest bit first, and the claimed sums of the bus cancel. This file
recovers the positions from that sum. As a polynomial in the point, Σ_y eq(r, y)·v(y) is
multilinear, of total degree at most N, and at the Boolean point of a position y₀ it takes the
value v(y₀). When some v(y₀) is nonzero it is a nonzero polynomial, and the Schwartz-Zippel
lemma bounds the points where it vanishes (`card_eq_vanishing_mul_le`). Joined with logUp at
one position, a few challenges (γ, β, r) account for every way the weighted sum can vanish
while that position's keys do not cancel (`card_weighted_vanishing_le`).
-/

@[expose] public section

namespace Hekate

open Finset MvPolynomial

variable {F : Type*} [Field F]

/-- eq(r, y) at position `y` among `2 ^ N`, the bits of `y` read lowest first, the weight of a
row in `permutation::columns::lookup_weight`, whose table sits at its bus's low positions. -/
def eqAt {N : ℕ} (r : Fin N → F) (y : ℕ) : F :=
  ∏ j : Fin N, if y.testBit j then r j else 1 - r j

/-- Σ_y eq(X, y)·v(y) over the positions below `2 ^ N`, a polynomial in the point. -/
noncomputable def eqPoly (N : ℕ) (v : ℕ → F) : MvPolynomial (Fin N) F :=
  ∑ y ∈ range (2 ^ N), C (v y) * ∏ j : Fin N, if y.testBit j then X j else 1 - X j

theorem eval_eqPoly (N : ℕ) (v : ℕ → F) (r : Fin N → F) :
    eval r (eqPoly N v) = ∑ y ∈ range (2 ^ N), eqAt r y * v y := by
  rw [eqPoly, map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_mul, eval_C, map_prod, mul_comm, eqAt]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  split <;> simp

theorem totalDegree_eqPoly_le (N : ℕ) (v : ℕ → F) : (eqPoly N v).totalDegree ≤ N := by
  refine totalDegree_finsetSum_le fun y _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ j : Fin N, (if y.testBit j then (X j : MvPolynomial (Fin N) F) else 1 - X j).totalDegree
      ≤ ∑ _j : Fin N, 1 := sum_le_sum fun j _ => by
        split
        · rw [totalDegree_X]
        · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_one]
            exact Nat.zero_le 1
          · rw [totalDegree_X]
    _ = N := by simp

/-- At the Boolean point of position `y₀`, eq picks out `y₀` among the positions below `2 ^ N`. -/
theorem eqAt_bits {N : ℕ} {y y₀ : ℕ} (hy : y < 2 ^ N) (hy₀ : y₀ < 2 ^ N) :
    eqAt (fun j : Fin N => if y₀.testBit j then (1 : F) else 0) y = if y = y₀ then 1 else 0 := by
  split
  · rename_i h
    subst h
    refine prod_eq_one fun j _ => ?_
    split <;> simp_all
  · rename_i hne
    obtain ⟨j, hj⟩ : ∃ j, y.testBit j ≠ y₀.testBit j := by
      by_contra hall
      push Not at hall
      exact hne (Nat.eq_of_testBit_eq hall)
    have hjN : j < N := by
      by_contra hjN
      have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num)
        (not_lt.mp hjN)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hy₀ (Nat.pow_le_pow_right (by norm_num)
        (not_lt.mp hjN)))
      exact hj (h1.trans h2.symm)
    refine prod_eq_zero (i := ⟨j, hjN⟩) (mem_univ _) ?_
    cases h1 : y.testBit j <;> cases h2 : y₀.testBit j <;> simp_all

theorem eqPoly_ne_zero {N : ℕ} {v : ℕ → F} {y₀ : ℕ} (hy₀ : y₀ < 2 ^ N) (h : v y₀ ≠ 0) :
    eqPoly N v ≠ 0 := by
  intro h0
  have hz := congrArg (eval fun j : Fin N => if y₀.testBit j then (1 : F) else 0) h0
  rw [eval_eqPoly, map_zero, sum_eq_single y₀] at hz
  · rw [eqAt_bits hy₀ hy₀] at hz
    simp only [↓reduceIte, one_mul] at hz
    exact h hz
  · intro y hy hne
    rw [eqAt_bits (mem_range.mp hy) hy₀]
    simp [hne]
  · exact fun hy => absurd (mem_range.mpr hy₀) hy

variable [Fintype F] [DecidableEq F]

/-- When the value at some position below `2 ^ N` is not zero, the eq-weighted sum vanishes at no
more than a fraction N/|F| of the points: counted, `#bad · |F| ≤ N · |F| ^ N`. -/
theorem card_eq_vanishing_mul_le {N : ℕ} {v : ℕ → F} {y₀ : ℕ} (hy₀ : y₀ < 2 ^ N)
    (h : v y₀ ≠ 0) :
    (univ.filter fun r : Fin N → F => ∑ y ∈ range (2 ^ N), eqAt r y * v y = 0).card *
        Fintype.card F ≤ N * Fintype.card F ^ N := by
  have hsz := schwartz_zippel_totalDegree (eqPoly_ne_zero hy₀ h) (univ : Finset F)
  rw [Fintype.piFinset_univ, card_univ] at hsz
  have hset : (univ.filter fun r : Fin N → F => eval r (eqPoly N v) = 0) =
      univ.filter fun r : Fin N → F => ∑ y ∈ range (2 ^ N), eqAt r y * v y = 0 :=
    Finset.ext fun r => by simp only [mem_filter, mem_univ, true_and, eval_eqPoly]
  rw [hset] at hsz
  have hF : (0 : ℚ≥0) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hdeg : ((eqPoly N v).totalDegree : ℚ≥0) ≤ N := Nat.cast_le.mpr (totalDegree_eqPoly_le N v)
  have hq := hsz.trans (div_le_div_of_nonneg_right hdeg hF.le)
  rw [div_le_div_iff₀ (pow_pos hF N) hF] at hq
  exact_mod_cast hq

/-- logUp at one position of an eq-weighted sum: when the keys of the fractions `fr` do not all
cancel and `v γ β y₀` is their sum, the weighted sum of `v` vanishes, with no denominator of `fr`
zero, at few challenges (γ, β, r): either (γ, β) cancels the fractions at `y₀`, or `v` is nonzero
at `y₀` and r is one of the points where its weighted sum vanishes. -/
theorem card_weighted_vanishing_le {N L : ℕ} {fr : List (List F × F)} {v : F → F → ℕ → F}
    {y₀ : ℕ} (hy₀ : y₀ < 2 ^ N) (hK : ∀ p ∈ fr, Trimmed p.1) (hL : ∀ p ∈ fr, p.1.length ≤ L)
    {k₀ : List F} (h : listWeight fr k₀ ≠ 0)
    (hv : ∀ γ β, v γ β y₀ = (fr.map fun p => p.2 / (γ + keyAt β p.1)).sum) :
    (univ.filter fun c : (F × F) × (Fin N → F) =>
        (∀ p ∈ fr, c.1.1 + keyAt c.1.2 p.1 ≠ 0) ∧
        ∑ y ∈ range (2 ^ N), eqAt c.2 y * v c.1.1 c.1.2 y = 0).card ≤
      Fintype.card F ^ (N + 1) * (fr.length * fr.length * L + fr.length + N) := by
  set q := Fintype.card F
  have hq : 0 < q := Fintype.card_pos
  let A := univ.filter fun g : F × F => (∀ p ∈ fr, g.1 + keyAt g.2 p.1 ≠ 0) ∧
    (fr.map fun p => p.2 / (g.1 + keyAt g.2 p.1)).sum = 0
  have hA : A.card ≤ q * (fr.length * fr.length * L + fr.length) :=
    card_vanishing_list_le hK hL h
  let B := univ.filter fun c : (F × F) × (Fin N → F) =>
    (∀ p ∈ fr, c.1.1 + keyAt c.1.2 p.1 ≠ 0) ∧
      ∑ y ∈ range (2 ^ N), eqAt c.2 y * v c.1.1 c.1.2 y = 0
  have hfiber : ∀ g : F × F, (B.filter fun c => c.1 = g).card =
      (univ.filter fun r : Fin N → F => (∀ p ∈ fr, g.1 + keyAt g.2 p.1 ≠ 0) ∧
        ∑ y ∈ range (2 ^ N), eqAt r y * v g.1 g.2 y = 0).card := fun g => by
    refine card_bij (fun c _ => c.2) (fun c hc => ?_) (fun c hc d hd hcd => ?_) (fun r hr => ?_)
    · obtain ⟨hcB, rfl⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcB).2⟩
    · obtain ⟨-, hc1⟩ := mem_filter.mp hc
      obtain ⟨-, hd1⟩ := mem_filter.mp hd
      exact Prod.ext (hc1.trans hd1.symm) hcd
    · exact ⟨(g, r), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩, rfl⟩,
        rfl⟩
  have hgood : ∀ g ∉ A, (B.filter fun c => c.1 = g).card * q ≤ N * q ^ N := fun g hg => by
    rw [hfiber g]
    by_cases hden : ∀ p ∈ fr, g.1 + keyAt g.2 p.1 ≠ 0
    · have hv0 : v g.1 g.2 y₀ ≠ 0 := fun h0 =>
        hg (mem_filter.mpr ⟨mem_univ _, hden, (hv g.1 g.2).symm.trans h0⟩)
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun r hr => ?_))
        (card_eq_vanishing_mul_le hy₀ hv0)
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2.2⟩
    · rw [filter_false_of_mem fun r _ hr => hden hr.1, card_empty, zero_mul]
      exact Nat.zero_le _
  have hbad : ∀ g, (B.filter fun c => c.1 = g).card ≤ q ^ N := fun g => by
    rw [hfiber g]
    exact (card_le_univ _).trans (by rw [Fintype.card_fun, Fintype.card_fin])
  have hsum : B.card * q ≤ (A.card * q ^ N) * q + q * q * (N * q ^ N) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by intro x _; simp), sum_mul,
      ← sum_filter_add_sum_filter_not univ (· ∈ A)]
    refine add_le_add ?_ ?_
    · calc ∑ g ∈ univ.filter (· ∈ A), (B.filter fun c => c.1 = g).card * q
          ≤ ∑ _g ∈ univ.filter (· ∈ A), q ^ N * q :=
            sum_le_sum fun g _ => Nat.mul_le_mul_right _ (hbad g)
        _ = A.card * q ^ N * q := by
            rw [sum_const, smul_eq_mul, filter_mem_eq_inter, univ_inter, mul_assoc]
    · calc ∑ g ∈ univ.filter (· ∉ A), (B.filter fun c => c.1 = g).card * q
          ≤ ∑ _g ∈ univ.filter (· ∉ A), N * q ^ N :=
            sum_le_sum fun g hg => hgood g (mem_filter.mp hg).2
        _ ≤ ∑ _g : F × F, N * q ^ N := sum_le_sum_of_subset (filter_subset _ _)
        _ = q * q * (N * q ^ N) := by
            rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul]
  refine Nat.le_of_mul_le_mul_right ?_ hq
  calc B.card * q ≤ (A.card * q ^ N) * q + q * q * (N * q ^ N) := hsum
    _ ≤ (q * (fr.length * fr.length * L + fr.length) * q ^ N) * q + q * q * (N * q ^ N) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA)) _
    _ = q ^ (N + 1) * (fr.length * fr.length * L + fr.length + N) * q := by ring

end Hekate
