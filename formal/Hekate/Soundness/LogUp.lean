-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Sums of fractions

hekate checks its buses by logUp: every endpoint adds m/(γ + k) for each key k it emits with
multiplicity m, the sums of all tables cancel, and γ and β are drawn after the tables are
committed. What the cancellation certifies is that the multiplicities of every key sum to zero,
except at a few challenges, and this file proves it with the challenges counted.

Haböck's Lemma 4 states that a sum of fractions Σ w(k)/(X + k) over distinct k is the zero
rational function only when every w(k) is zero, over any field (Haböck, "Multivariate
lookups based on logarithmic derivatives", ePrint 2022/1530, revision of March 31, 2023).
His set-inclusion lemma and his lookup argument assume a characteristic above the number of
fractions. In characteristic two a multiplicity is a field element, the count modulo two,
and Lemma 4 is the part that survives. At a drawn γ the sum is a polynomial over the common
denominator (`numerator`), of degree below the number of keys and nonzero when some key's
multiplicity is, and it vanishes at fewer γ than there are keys (`card_vanishing_le`).

A key of several slots enters through β as Σ βʲ·kⱼ (`keyAt`), and two keys
with no zero past their last slot are distinct polynomials in β, which agree
at no more β than their length (`card_collisions_le`). Away from those β the
keys of several slots behave as scalar keys (`card_vanishing_keys_le`).
-/

@[expose] public section

namespace Hekate

open Polynomial Finset

section Scalar

variable {F ι : Type*} [Field F] [DecidableEq F]

/-- The multiplicity of key `k` among the indices `s`: the sum of the multiplicities `m i` of the
indices whose key `a i` it is. -/
def weight (s : Finset ι) (a m : ι → F) (k : F) : F := ∑ i ∈ s with a i = k, m i

/-- The fractions over the common denominator Π (X + k) of the distinct keys:
Σₖ w(k) · Π_{k' ≠ k} (X + k'). -/
noncomputable def numerator (s : Finset ι) (a m : ι → F) : F[X] :=
  ∑ k ∈ s.image a, C (weight s a m k) * ∏ k' ∈ (s.image a).erase k, (X + C k')

theorem sum_div_eq_sum_weight (s : Finset ι) (a m : ι → F) (γ : F) :
    ∑ i ∈ s, m i / (γ + a i) = ∑ k ∈ s.image a, weight s a m k / (γ + k) := by
  rw [← sum_fiberwise_of_maps_to (g := a) (t := s.image a) (fun i hi => mem_image_of_mem a hi)]
  refine sum_congr rfl fun k _ => ?_
  rw [weight, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

/-- When every key's multiplicity is zero, the fractions cancel at every γ. -/
theorem sum_div_eq_zero {s : Finset ι} {a m : ι → F} (h : ∀ k, weight s a m k = 0) (γ : F) :
    ∑ i ∈ s, m i / (γ + a i) = 0 := by
  rw [sum_div_eq_sum_weight]
  exact sum_eq_zero fun k _ => by rw [h k, zero_div]

theorem eval_numerator {s : Finset ι} {a m : ι → F} {γ : F}
    (hγ : ∀ k ∈ s.image a, γ + k ≠ 0) :
    (numerator s a m).eval γ = (∏ k ∈ s.image a, (γ + k)) * ∑ i ∈ s, m i / (γ + a i) := by
  rw [sum_div_eq_sum_weight, mul_sum, numerator, eval_finsetSum]
  refine sum_congr rfl fun k hk => ?_
  rw [eval_mul, eval_C, eval_prod, ← mul_prod_erase _ (fun k' => γ + k') hk]
  simp only [eval_add, eval_X, eval_C]
  field_simp [hγ k hk]

theorem numerator_ne_zero {s : Finset ι} {a m : ι → F} {k₀ : F} (h : weight s a m k₀ ≠ 0) :
    numerator s a m ≠ 0 := by
  have hk₀ : k₀ ∈ s.image a := by
    by_contra hk
    refine h (sum_eq_zero fun i hi => absurd ?_ hk)
    exact mem_image.mpr ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  intro h0
  have hz := congrArg (eval (-k₀)) h0
  rw [eval_zero, numerator, eval_finsetSum, sum_eq_single k₀] at hz
  · rw [eval_mul, eval_C, eval_prod] at hz
    simp only [eval_add, eval_X, eval_C] at hz
    rcases mul_eq_zero.mp hz with hw | hp
    · exact h hw
    · obtain ⟨k', hk', hroot⟩ := prod_eq_zero_iff.mp hp
      exact (mem_erase.mp hk').1 (by linear_combination hroot)
  · intro k _ hne
    rw [eval_mul, eval_C, eval_prod]
    simp only [eval_add, eval_X, eval_C]
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, hk₀⟩) (by ring))
  · exact fun hk => absurd hk₀ hk

theorem natDegree_numerator_le (s : Finset ι) (a m : ι → F) :
    (numerator s a m).natDegree ≤ (s.image a).card - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  rw [sum_congr rfl fun k' _ => natDegree_X_add_C k', sum_const, smul_eq_mul, mul_one,
    card_erase_of_mem hk]

/-- Haböck's Lemma 4 at a drawn γ: when some key's multiplicity is not zero, the fractions cancel,
with no denominator zero, at fewer γ than there are keys. -/
theorem card_vanishing_le [Fintype F] {s : Finset ι} {a m : ι → F} {k₀ : F}
    (h : weight s a m k₀ ≠ 0) :
    (univ.filter fun γ => (∀ i ∈ s, γ + a i ≠ 0) ∧ ∑ i ∈ s, m i / (γ + a i) = 0).card ≤
      (s.image a).card - 1 := by
  have hP := numerator_ne_zero h
  calc (univ.filter fun γ => (∀ i ∈ s, γ + a i ≠ 0) ∧ ∑ i ∈ s, m i / (γ + a i) = 0).card
      ≤ (numerator s a m).roots.toFinset.card := by
        refine card_le_card fun γ hγ => ?_
        obtain ⟨hden, hsum⟩ := (mem_filter.mp hγ).2
        have hden' : ∀ k ∈ s.image a, γ + k ≠ 0 := fun k hk => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
          exact hden i hi
        rw [Multiset.mem_toFinset, mem_roots hP, IsRoot, eval_numerator hden', hsum, mul_zero]
    _ ≤ Multiset.card (numerator s a m).roots := Multiset.toFinset_card_le _
    _ ≤ (numerator s a m).natDegree := card_roots' _
    _ ≤ (s.image a).card - 1 := natDegree_numerator_le s a m

end Scalar

section Keys

variable {F : Type*} [Field F]

/-- A key of several slots at β, Σ βʲ·kⱼ, in Horner's order. -/
def keyAt (β : F) : List F → F
  | [] => 0
  | c :: k => c + β * keyAt β k

/-- The polynomial Σ kⱼ·Xʲ whose value at β is the key's. -/
noncomputable def keyPoly : List F → F[X]
  | [] => 0
  | c :: k => C c + X * keyPoly k

/-- A key with no zero past its last slot: hekate's lookup keys with their trailing zeros
dropped, and its `Permutation` keys, which close on a nonzero tag. -/
def Trimmed (k : List F) : Prop := ∀ h : k ≠ [], k.getLast h ≠ 0

theorem eval_keyPoly (β : F) (k : List F) : (keyPoly k).eval β = keyAt β k := by
  induction k with
  | nil => simp [keyPoly, keyAt]
  | cons c k ih => simp [keyPoly, keyAt, ih]

theorem coeff_keyPoly (k : List F) (j : ℕ) : (keyPoly k).coeff j = k[j]?.getD 0 := by
  induction k generalizing j with
  | nil => simp [keyPoly]
  | cons c k ih =>
    cases j with
    | zero => simp [keyPoly]
    | succ j => simp [keyPoly, coeff_X_mul, ih]

theorem natDegree_keyPoly_le (k : List F) : (keyPoly k).natDegree ≤ k.length := by
  induction k with
  | nil => simp [keyPoly]
  | cons c k ih =>
    rw [keyPoly, List.length_cons]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine natDegree_mul_le.trans ?_
    have hX : (X : F[X]).natDegree ≤ 1 := natDegree_X_le
    omega

/-- A trimmed key is no longer than a key with the same coefficients. -/
theorem length_le_of_coeff_eq {k k' : List F} (hk' : Trimmed k')
    (h : ∀ j : ℕ, k[j]?.getD 0 = k'[j]?.getD 0) : k'.length ≤ k.length := by
  by_contra hl
  have hne : k' ≠ [] := fun h' => by simp [h'] at hl
  have hj := h (k'.length - 1)
  rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem (by omega), Option.getD_none,
    Option.getD_some] at hj
  exact hk' hne (by rw [List.getLast_eq_getElem]; exact hj.symm)

theorem keyPoly_injective {k k' : List F} (hk : Trimmed k) (hk' : Trimmed k')
    (h : keyPoly k = keyPoly k') : k = k' := by
  have hc : ∀ j : ℕ, k[j]?.getD 0 = k'[j]?.getD 0 := fun j => by
    rw [← coeff_keyPoly, ← coeff_keyPoly, h]
  have hlen : k.length = k'.length :=
    le_antisymm (length_le_of_coeff_eq hk fun j => (hc j).symm) (length_le_of_coeff_eq hk' hc)
  refine List.ext_getElem hlen fun j h1 h2 => ?_
  have hj := hc j
  rwa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some,
    Option.getD_some] at hj

variable [DecidableEq F]

/-- Two keys of `K` that take one value at β. -/
def Collide (K : Finset (List F)) (β : F) : Prop :=
  ∃ k ∈ K, ∃ k' ∈ K, k ≠ k' ∧ keyAt β k = keyAt β k'

instance (K : Finset (List F)) (β : F) : Decidable (Collide K β) :=
  inferInstanceAs (Decidable (∃ k ∈ K, ∃ k' ∈ K, k ≠ k' ∧ keyAt β k = keyAt β k'))

/-- Distinct trimmed keys of at most `L` slots take one value at no more than `L` values of β per
pair. -/
theorem card_collisions_le [Fintype F] {K : Finset (List F)} {L : ℕ}
    (hK : ∀ k ∈ K, Trimmed k) (hL : ∀ k ∈ K, k.length ≤ L) :
    (univ.filter fun β => Collide K β).card ≤ K.card * K.card * L := by
  let pairs := (K ×ˢ K).filter fun p => p.1 ≠ p.2
  calc (univ.filter fun β => Collide K β).card
      ≤ (pairs.biUnion fun p => (keyPoly p.1 - keyPoly p.2).roots.toFinset).card := by
        refine card_le_card fun β hβ => ?_
        obtain ⟨k, hk, k', hk', hne, heq⟩ := (mem_filter.mp hβ).2
        have hd : keyPoly k - keyPoly k' ≠ 0 :=
          sub_ne_zero.mpr fun h => hne (keyPoly_injective (hK k hk) (hK k' hk') h)
        refine mem_biUnion.mpr ⟨(k, k'), mem_filter.mpr ⟨mem_product.mpr ⟨hk, hk'⟩, hne⟩, ?_⟩
        rw [Multiset.mem_toFinset, mem_roots hd, IsRoot, eval_sub, eval_keyPoly, eval_keyPoly,
          heq, sub_self]
    _ ≤ ∑ p ∈ pairs, (keyPoly p.1 - keyPoly p.2).roots.toFinset.card := card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, L := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hpK, -⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hpK
        calc (keyPoly p.1 - keyPoly p.2).roots.toFinset.card
            ≤ Multiset.card (keyPoly p.1 - keyPoly p.2).roots := Multiset.toFinset_card_le _
          _ ≤ (keyPoly p.1 - keyPoly p.2).natDegree := card_roots' _
          _ ≤ max (keyPoly p.1).natDegree (keyPoly p.2).natDegree := natDegree_sub_le _ _
          _ ≤ L := max_le ((natDegree_keyPoly_le _).trans (hL _ h1))
                ((natDegree_keyPoly_le _).trans (hL _ h2))
    _ ≤ K.card * K.card * L := by
        rw [sum_const, smul_eq_mul, ← card_product]
        exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))

end Keys

section Count

variable {F ι : Type*} [Field F] [DecidableEq F]

/-- At a β where no two keys of `s` collide, a key's multiplicity is that of its value. -/
theorem weight_keyAt {s : Finset ι} {key : ι → List F} {m : ι → F} {β : F}
    (hβ : ¬Collide (s.image key) β) {k₀ : List F} (hk₀ : k₀ ∈ s.image key) :
    weight s (fun i => keyAt β (key i)) m (keyAt β k₀) = ∑ i ∈ s with key i = k₀, m i := by
  rw [weight]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, and_congr_right_iff]
  intro hi
  constructor
  · intro heq
    by_contra hne
    exact hβ ⟨key i, mem_image_of_mem key hi, k₀, hk₀, hne, heq⟩
  · intro h
    rw [h]

/-- The multiplicity of key `k` among fractions listed as (key, multiplicity) pairs. -/
def listWeight (fr : List (List F × F)) (k : List F) : F :=
  (fr.map fun p => if p.1 = k then p.2 else 0).sum

theorem listWeight_append (fr fr' : List (List F × F)) (k : List F) :
    listWeight (fr ++ fr') k = listWeight fr k + listWeight fr' k := by
  simp [listWeight]

variable [Fintype F]

/-- The fractions of keys of several slots cancel, with no denominator zero, at few challenges
`(γ, β)` when some key's multiplicities do not sum to zero: at every γ for the β where two keys
collide, and at fewer γ than there are keys for every other β. -/
theorem card_vanishing_keys_le {s : Finset ι} {key : ι → List F} {m : ι → F} {L : ℕ}
    (hK : ∀ i ∈ s, Trimmed (key i)) (hL : ∀ i ∈ s, (key i).length ≤ L) {k₀ : List F}
    (h : ∑ i ∈ s with key i = k₀, m i ≠ 0) :
    (univ.filter fun p : F × F => (∀ i ∈ s, p.1 + keyAt p.2 (key i) ≠ 0) ∧
        ∑ i ∈ s, m i / (p.1 + keyAt p.2 (key i)) = 0).card ≤
      Fintype.card F * ((s.image key).card * (s.image key).card * L + (s.image key).card) := by
  set K := s.image key
  have hk₀ : k₀ ∈ K := by
    by_contra hk
    refine h (sum_eq_zero fun i hi => absurd ?_ hk)
    exact mem_image.mpr ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  have hKt : ∀ k ∈ K, Trimmed k := fun k hk => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    exact hK i hi
  have hKl : ∀ k ∈ K, k.length ≤ L := fun k hk => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    exact hL i hi
  let bad := fun β : F => univ.filter fun γ : F => (∀ i ∈ s, γ + keyAt β (key i) ≠ 0) ∧
    ∑ i ∈ s, m i / (γ + keyAt β (key i)) = 0
  have hfiber : ∀ β, ¬Collide K β → (bad β).card ≤ K.card := fun β hβ => by
    have hw := weight_keyAt (m := m) hβ hk₀
    refine (card_vanishing_le (s := s) (a := fun i => keyAt β (key i)) (m := m)
      (k₀ := keyAt β k₀) (by rw [hw]; exact h)).trans ?_
    refine (Nat.sub_le _ _).trans ?_
    have himg : s.image (fun i => keyAt β (key i)) = K.image (keyAt β) := by
      show _ = (s.image key).image (keyAt β)
      rw [image_image]
      rfl
    rw [himg]
    exact card_image_le
  calc (univ.filter fun p : F × F => (∀ i ∈ s, p.1 + keyAt p.2 (key i) ≠ 0) ∧
        ∑ i ∈ s, m i / (p.1 + keyAt p.2 (key i)) = 0).card
      = ∑ β, (bad β).card := by
        rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (by intro x _; simp)]
        refine sum_congr rfl fun β _ => ?_
        refine card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hp1, rfl⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp1).2⟩
        · intro p hp q hq hpq
          obtain ⟨-, hp2⟩ := mem_filter.mp hp
          obtain ⟨-, hq2⟩ := mem_filter.mp hq
          exact Prod.ext hpq (hp2.trans hq2.symm)
        · intro γ hγ
          exact ⟨(γ, β), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hγ).2⟩, rfl⟩,
            rfl⟩
    _ = ∑ β ∈ univ.filter (Collide K), (bad β).card +
          ∑ β ∈ univ.filter (fun β => ¬Collide K β), (bad β).card :=
        (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ ∑ _β ∈ univ.filter (Collide K), Fintype.card F +
          ∑ _β ∈ univ.filter (fun β => ¬Collide K β), K.card := by
        refine add_le_add (sum_le_sum fun β _ => card_le_univ _) (sum_le_sum fun β hβ => ?_)
        exact hfiber β (mem_filter.mp hβ).2
    _ ≤ K.card * K.card * L * Fintype.card F + Fintype.card F * K.card := by
        rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul]
        refine add_le_add (Nat.mul_le_mul_right _ (card_collisions_le hKt hKl)) ?_
        exact Nat.mul_le_mul_right _ (card_le_univ _)
    _ = Fintype.card F * (K.card * K.card * L + K.card) := by ring

/-- `card_vanishing_keys_le` for fractions listed as (key, multiplicity) pairs, the number of keys
bounded by the number of fractions. -/
theorem card_vanishing_list_le {fr : List (List F × F)} {L : ℕ}
    (hK : ∀ p ∈ fr, Trimmed p.1) (hL : ∀ p ∈ fr, p.1.length ≤ L) {k₀ : List F}
    (h : listWeight fr k₀ ≠ 0) :
    (univ.filter fun c : F × F => (∀ p ∈ fr, c.1 + keyAt c.2 p.1 ≠ 0) ∧
        (fr.map fun p => p.2 / (c.1 + keyAt c.2 p.1)).sum = 0).card ≤
      Fintype.card F * (fr.length * fr.length * L + fr.length) := by
  have hw : ∑ i ∈ (univ : Finset (Fin fr.length)) with fr[i.1].1 = k₀, fr[i.1].2 ≠ 0 := by
    rw [sum_filter, Fin.sum_univ_fun_getElem fr fun p => if p.1 = k₀ then p.2 else 0]
    exact h
  have hmain := card_vanishing_keys_le (s := (univ : Finset (Fin fr.length)))
    (key := fun i => fr[i.1].1) (m := fun i => fr[i.1].2) (L := L)
    (fun i _ => hK _ (List.getElem_mem _)) (fun i _ => hL _ (List.getElem_mem _)) hw
  have hall : ∀ c : F × F, (∀ p ∈ fr, c.1 + keyAt c.2 p.1 ≠ 0) ↔
      ∀ i ∈ (univ : Finset (Fin fr.length)), c.1 + keyAt c.2 fr[i.1].1 ≠ 0 := fun c => by
    rw [List.forall_mem_iff_forall_getElem]
    exact ⟨fun h i _ => h i.1 i.2, fun h i hi => h ⟨i, hi⟩ (mem_univ _)⟩
  refine le_trans (le_of_eq ?_) (hmain.trans ?_)
  · refine congrArg Finset.card (Finset.ext fun c => ?_)
    simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    rw [hall c, Fin.sum_univ_fun_getElem fr fun p => p.2 / (c.1 + keyAt c.2 p.1)]
  · have hN : ((univ : Finset (Fin fr.length)).image fun i => fr[i.1].1).card ≤ fr.length :=
      card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    exact Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul hN hN)) hN)

end Count

end Hekate
