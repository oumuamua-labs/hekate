-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Soundness.Buses

/-!
# From bus columns to fractions

An accepted zerocheck leaves every bus column of a table with its consistency identity on every row
and its bus sum, and the verifier checks that the claimed sums of each group cancel
(`check_bus_sum_matching`). A column holds the fraction of one endpoint, or the sum of two
(`hekate_program::permutation::columns::bus_columns`), and where no denominator vanishes its
consistency identity makes its value on a row the sum of its fractions (`Column.value_eq`). Adding
up the columns of a group gives the group's sum of fractions whatever the pairing, provided the
columns hold every endpoint of the group once: a permutation, which covers every pairing
`bus_columns` may choose (`permSum_eq_zero`, `lookupSum_eq_zero`).

The challenges at which a group passes, its fractions cancelling or one of its
denominators vanishing (`CancelAt`, `WeightedCancelAt`), form a set fixed by the committed
tables (`cancelSet`, `weightedCancelSet`). The accepted challenges lie in it, and it is
small unless the group's keys cancel (`card_cancelSet_le`, `card_weightedCancelSet_le`):
one γ per β and fraction for a vanishing denominator, and logUp's count for the rest.
Statements over GF(2²⁵⁶) name the predicate, never membership in the set: checking
membership in a filter of `univ` there makes Lean enumerate the field.
-/

@[expose] public section

namespace Hekate

open Finset

section Sums

variable {M α β : Type*} [AddCommMonoid M]

theorem sum_range_map_sum (l : List α) (n : ℕ) (f : α → ℕ → M) :
    ∑ x ∈ range n, (l.map fun a => f a x).sum = (l.map fun a => ∑ x ∈ range n, f a x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [sum_add_distrib, ih]

theorem sum_flatMap_map (L : List β) (g : β → List α) (f : α → M) :
    ((L.flatMap g).map f).sum = (L.map fun b => ((g b).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [List.flatMap_cons, ih]

theorem sum_map_ite_eq_filter (l : List α) (p : α → Prop) [DecidablePred p] (f : α → M) :
    (l.map fun a => if p a then f a else 0).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem list_sum_range (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ x ∈ range n, f x := by
  rw [Finset.sum, range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

/-- A sum over each element's rows, regrouped by row: every element no taller than `2 ^ N`. -/
theorem sum_by_position (l : List α) (n : α → ℕ) (N : ℕ) (hn : ∀ a ∈ l, n a ≤ N)
    (g : α → ℕ → M) :
    (l.map fun a => ∑ x ∈ range (2 ^ n a), g a x).sum =
      ∑ y ∈ range (2 ^ N), ((l.filter fun a => y < 2 ^ n a).map fun a => g a y).sum := by
  have hstep : ∀ a ∈ l, ∑ x ∈ range (2 ^ n a), g a x =
      ∑ y ∈ range (2 ^ N), if y < 2 ^ n a then g a y else 0 := fun a ha => by
    rw [← sum_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_range]
    exact ⟨fun hy => ⟨lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (hn a ha)), hy⟩,
      fun h => h.2⟩
  rw [List.map_congr_left hstep, ← sum_range_map_sum]
  exact sum_congr rfl fun y _ => sum_map_ite_eq_filter _ _ _

end Sums

section Counts

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

/-- The challenges (γ, β) at which some fraction's denominator vanishes: one γ for each β and
fraction. -/
theorem card_denominator_zero_le (fr : List (List F × F)) :
    (univ.filter fun c : F × F => ∃ p ∈ fr, c.1 + keyAt c.2 p.1 = 0).card ≤
      Fintype.card F * fr.length := by
  induction fr with
  | nil => simp
  | cons p fr ih =>
    have hone : (univ.filter fun c : F × F => c.1 + keyAt c.2 p.1 = 0).card ≤ Fintype.card F := by
      refine (card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_).trans
        (by rw [card_univ])
      intro c hc d hd h2
      have h1 := (mem_filter.mp (mem_coe.mp hc)).2
      have h1' := (mem_filter.mp (mem_coe.mp hd)).2
      rw [h2] at h1
      exact Prod.ext (by linear_combination h1 - h1') h2
    calc (univ.filter fun c : F × F => ∃ q ∈ p :: fr, c.1 + keyAt c.2 q.1 = 0).card
        ≤ ((univ.filter fun c : F × F => c.1 + keyAt c.2 p.1 = 0) ∪
            univ.filter fun c : F × F => ∃ q ∈ fr, c.1 + keyAt c.2 q.1 = 0).card := by
          refine card_le_card fun c hc => ?_
          obtain ⟨-, q, hq, h0⟩ := mem_filter.mp hc
          rcases List.mem_cons.mp hq with rfl | hq
          · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h0⟩))
          · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, q, hq, h0⟩))
      _ ≤ _ := card_union_le _ _
      _ ≤ Fintype.card F + Fintype.card F * fr.length := add_le_add hone ih
      _ = Fintype.card F * (p :: fr).length := by rw [List.length_cons]; ring

/-- The fractions `fr` pass at the challenges `c` = (γ, β): one of their denominators vanishes,
or their sum does. -/
def CancelAt (fr : List (List F × F)) (c : F × F) : Prop :=
  (∃ p ∈ fr, c.1 + keyAt c.2 p.1 = 0) ∨ (fr.map fun p => p.2 / (c.1 + keyAt c.2 p.1)).sum = 0

instance (fr : List (List F × F)) : DecidablePred (CancelAt fr) := fun c =>
  inferInstanceAs (Decidable ((∃ p ∈ fr, c.1 + keyAt c.2 p.1 = 0) ∨
    (fr.map fun p => p.2 / (c.1 + keyAt c.2 p.1)).sum = 0))

/-- The challenges (γ, β) at which the fractions `fr` pass. -/
def cancelSet (fr : List (List F × F)) : Finset (F × F) := univ.filter (CancelAt fr)

theorem card_cancelSet_le {fr : List (List F × F)} {L : ℕ} (hK : ∀ p ∈ fr, Trimmed p.1)
    (hL : ∀ p ∈ fr, p.1.length ≤ L) {k₀ : List F} (h : listWeight fr k₀ ≠ 0) :
    (cancelSet fr).card ≤
      Fintype.card F * fr.length + Fintype.card F * (fr.length * fr.length * L + fr.length) := by
  refine (card_le_card fun c hc => ?_).trans
    ((card_union_le _ _).trans (add_le_add (card_denominator_zero_le fr)
      (card_vanishing_list_le hK hL h)))
  obtain ⟨-, hc⟩ := mem_filter.mp hc
  unfold CancelAt at hc
  by_cases hz : ∃ p ∈ fr, c.1 + keyAt c.2 p.1 = 0
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, hz⟩))
  · push Not at hz
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, hz, hc.resolve_left (by
      push Not
      exact hz)⟩))

/-- The eq-weighted sum of `v` passes at the challenges `c` = ((γ, β), r): a denominator of the
fractions `all` vanishes, or the weighted sum does. -/
def WeightedCancelAt (N : ℕ) (all : List (List F × F)) (v : F → F → ℕ → F)
    (c : (F × F) × (Fin N → F)) : Prop :=
  (∃ p ∈ all, c.1.1 + keyAt c.1.2 p.1 = 0) ∨ ∑ y ∈ range (2 ^ N), eqAt c.2 y * v c.1.1 c.1.2 y = 0

instance (N : ℕ) (all : List (List F × F)) (v : F → F → ℕ → F) :
    DecidablePred (WeightedCancelAt N all v) := fun c =>
  inferInstanceAs (Decidable ((∃ p ∈ all, c.1.1 + keyAt c.1.2 p.1 = 0) ∨
    ∑ y ∈ range (2 ^ N), eqAt c.2 y * v c.1.1 c.1.2 y = 0))

/-- The challenges ((γ, β), r) at which the eq-weighted sum of `v` passes. -/
def weightedCancelSet (N : ℕ) (all : List (List F × F)) (v : F → F → ℕ → F) :
    Finset ((F × F) × (Fin N → F)) :=
  univ.filter (WeightedCancelAt N all v)

theorem card_weightedCancelSet_le {N L : ℕ} {all fr : List (List F × F)} {v : F → F → ℕ → F}
    (hsub : ∀ p ∈ fr, p ∈ all) {y₀ : ℕ} (hy₀ : y₀ < 2 ^ N) (hK : ∀ p ∈ fr, Trimmed p.1)
    (hL : ∀ p ∈ fr, p.1.length ≤ L) {k₀ : List F} (h : listWeight fr k₀ ≠ 0)
    (hv : ∀ γ β, v γ β y₀ = (fr.map fun p => p.2 / (γ + keyAt β p.1)).sum) :
    (weightedCancelSet N all v).card ≤
      Fintype.card F * all.length * Fintype.card F ^ N +
        Fintype.card F ^ (N + 1) * (fr.length * fr.length * L + fr.length + N) := by
  have hzero : (univ.filter fun c : (F × F) × (Fin N → F) =>
      ∃ p ∈ all, c.1.1 + keyAt c.1.2 p.1 = 0).card ≤ Fintype.card F * all.length *
        Fintype.card F ^ N := by
    rw [← univ_product_univ, filter_product_left fun c : F × F => ∃ p ∈ all,
      c.1 + keyAt c.2 p.1 = 0, card_product, card_univ, Fintype.card_fun, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (card_denominator_zero_le all)
  refine (card_le_card fun c hc => ?_).trans
    ((card_union_le _ _).trans (add_le_add hzero
      (card_weighted_vanishing_le hy₀ hK hL h hv)))
  obtain ⟨-, hc⟩ := mem_filter.mp hc
  unfold WeightedCancelAt at hc
  by_cases hz : ∃ p ∈ all, c.1.1 + keyAt c.1.2 p.1 = 0
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, hz⟩))
  · push Not at hz
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, fun p hp => hz p (hsub p hp),
      hc.resolve_left (by
        push Not
        exact hz)⟩))

end Counts

/-- The denominator endpoint `e` gives row `x` at (γ, β): γ plus its key at β, closed by its bus's
tag on a `Permutation` bus (`hekate_program::permutation::columns::key_schedule`,
`BusFraction::new`). -/
noncomputable def Endpoint.denom (tag : String → GF256) (γ β : GF256) (e : Endpoint) (x : ℕ) :
    GF256 :=
  γ + keyAt β (if e.spec.kind = .permutation then e.key x ++ [tag e.busId] else e.key x)

/-- A bus column of a table: the endpoints whose fractions it holds, its table's height
`2 ^ numVars`, its committed values on the rows and its claimed sum. -/
structure Column where
  ends : List Endpoint
  numVars : ℕ
  h : ℕ → GF256
  claimed : GF256

/-- The consistency identity of a column on row `x` (`ColumnTerms::at`), in characteristic two:
h·Q = θ for one fraction, h·Q₁·Q₂ = θ₁·Q₂ + θ₂·Q₁ for two. -/
def Column.Consistent (tag : String → GF256) (γ β : GF256) (c : Column) (x : ℕ) : Prop :=
  match c.ends with
  | [e] => c.h x * e.denom tag γ β x = e.mult x
  | [e₁, e₂] => c.h x * (e₁.denom tag γ β x * e₂.denom tag γ β x) =
      e₁.mult x * e₂.denom tag γ β x + e₂.mult x * e₁.denom tag γ β x
  | _ => False

theorem eq_div_of_mul_eq {F : Type*} [Field F] {h q m : F} (hq : q ≠ 0) (hc : h * q = m) :
    h = m / q := by
  rw [eq_div_iff hq, hc]

theorem eq_add_div_of_mul_eq {F : Type*} [Field F] {h q₁ q₂ m₁ m₂ : F} (hq₁ : q₁ ≠ 0)
    (hq₂ : q₂ ≠ 0) (hc : h * (q₁ * q₂) = m₁ * q₂ + m₂ * q₁) : h = m₁ / q₁ + m₂ / q₂ := by
  field_simp
  linear_combination hc

/-- Where no denominator of a consistent column vanishes, its value is the sum of its fractions. -/
theorem Column.value_eq {tag : String → GF256} {γ β : GF256} {c : Column} {x : ℕ}
    (hc : c.Consistent tag γ β x) (hden : ∀ e ∈ c.ends, e.denom tag γ β x ≠ 0) :
    c.h x = (c.ends.map fun e => e.mult x / e.denom tag γ β x).sum := by
  unfold Column.Consistent at hc
  split at hc
  · rename_i e he
    rw [he]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact eq_div_of_mul_eq (hden e (by simp [he])) hc
  · rename_i e₁ e₂ he
    rw [he]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact eq_add_div_of_mul_eq (hden e₁ (by simp [he])) (hden e₂ (by simp [he])) hc
  · exact hc.elim

/-- The bus identities of the `Permutation` group at (γ, β) (`BusGroup::Permutation`): the columns
hold every `Permutation` endpoint of `es` once, each is consistent on its table's rows, each sums
to its claimed sum, and the claimed sums cancel. -/
structure PermIdentities (tag : String → GF256) (γ β : GF256) (es : List Endpoint)
    (cols : List Column) : Prop where
  perm : (cols.flatMap Column.ends).Perm (es.filter fun e => e.spec.kind = .permutation)
  height : ∀ c ∈ cols, ∀ e ∈ c.ends, e.numVars = c.numVars
  consistent : ∀ c ∈ cols, ∀ x < 2 ^ c.numVars, c.Consistent tag γ β x
  sum : ∀ c ∈ cols, ∑ x ∈ range (2 ^ c.numVars), c.h x = c.claimed
  cancel : (cols.map Column.claimed).sum = 0

theorem mem_permFractions_of {tag : String → GF256} {es : List Endpoint} {e : Endpoint}
    (he : e ∈ es) (hk : e.spec.kind = .permutation) {x : ℕ} (hx : x < 2 ^ e.numVars) :
    (e.key x ++ [tag e.busId], e.mult x) ∈ permFractions tag es := by
  induction es with
  | nil => simp at he
  | cons e' es ih =>
    rw [permFractions, List.mem_append]
    rcases List.mem_cons.mp he with rfl | he
    · refine Or.inl ?_
      simp only [hk, ↓reduceIte]
      exact List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
    · exact Or.inr (ih he)

theorem sum_permBlock (tag : String → GF256) (γ β : GF256) (e : Endpoint)
    (hk : e.spec.kind = .permutation) :
    (((List.range (2 ^ e.numVars)).map fun x => (e.key x ++ [tag e.busId], e.mult x)).map
        fun p => p.2 / (γ + keyAt β p.1)).sum =
      ∑ x ∈ range (2 ^ e.numVars), e.mult x / e.denom tag γ β x := by
  rw [List.map_map, list_sum_range]
  refine sum_congr rfl fun x _ => ?_
  simp [Endpoint.denom, hk]

theorem sum_permFractions (tag : String → GF256) (γ β : GF256) (es : List Endpoint) :
    ((permFractions tag es).map fun p => p.2 / (γ + keyAt β p.1)).sum =
      ((es.filter fun e => e.spec.kind = .permutation).map fun e =>
        ∑ x ∈ range (2 ^ e.numVars), e.mult x / e.denom tag γ β x).sum := by
  induction es with
  | nil => simp [permFractions]
  | cons e es ih =>
    rw [permFractions, List.map_append, List.sum_append, ih, List.filter_cons]
    by_cases hk : e.spec.kind = .permutation
    · simp only [hk, ↓reduceIte, decide_true, List.map_cons, List.sum_cons]
      rw [sum_permBlock tag γ β e hk]
    · simp [hk]

/-- The `Permutation` group's fractions cancel at (γ, β) when its bus identities hold there and no
denominator vanishes. -/
theorem permSum_eq_zero {tag : String → GF256} {γ β : GF256} {es : List Endpoint}
    {cols : List Column} (hid : PermIdentities tag γ β es cols)
    (hden : ∀ p ∈ permFractions tag es, γ + keyAt β p.1 ≠ 0) :
    ((permFractions tag es).map fun p => p.2 / (γ + keyAt β p.1)).sum = 0 := by
  have hends : ∀ c ∈ cols, ∀ e ∈ c.ends, e ∈ es ∧ e.spec.kind = .permutation := fun c hc e he => by
    have hmem : e ∈ cols.flatMap Column.ends := List.mem_flatMap.mpr ⟨c, hc, he⟩
    simpa using hid.perm.subset hmem
  rw [sum_permFractions, ← (hid.perm.map _).sum_eq, sum_flatMap_map, ← hid.cancel]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [← hid.sum c hc]
  have hG : (c.ends.map fun e => ∑ x ∈ range (2 ^ e.numVars), e.mult x / e.denom tag γ β x) =
      c.ends.map fun e => ∑ x ∈ range (2 ^ c.numVars), e.mult x / e.denom tag γ β x :=
    List.map_congr_left fun e he => by rw [hid.height c hc e he]
  rw [hG, ← sum_range_map_sum]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_range.mp hx
  rw [Column.value_eq (hid.consistent c hc x hx') fun e he => ?_]
  · obtain ⟨hes, hk⟩ := hends c hc e he
    have hpair := hden _ (mem_permFractions_of (tag := tag) hes hk
      (x := x) (by rw [hid.height c hc e he]; exact hx'))
    simpa [Endpoint.denom, hk] using hpair

/-- The bus identities of `Lookup` bus `b` at (γ, β, r) (`BusGroup::Lookup`): the columns hold every
`Lookup` endpoint of `b` once, each is consistent on its table's rows, no table is taller than
`2 ^ N`, each column's eq-weighted sum is its claimed sum, and the claimed sums cancel. -/
structure LookupIdentities (tag : String → GF256) (γ β : GF256) (es : List Endpoint) (b : String)
    (N : ℕ) (r : Fin N → GF256) (cols : List Column) : Prop where
  perm : (cols.flatMap Column.ends).Perm
    (es.filter fun e => e.busId = b ∧ e.spec.kind = .lookup)
  height : ∀ c ∈ cols, ∀ e ∈ c.ends, e.numVars = c.numVars
  tall : ∀ c ∈ cols, c.numVars ≤ N
  consistent : ∀ c ∈ cols, ∀ x < 2 ^ c.numVars, c.Consistent tag γ β x
  sum : ∀ c ∈ cols, ∑ x ∈ range (2 ^ c.numVars), eqAt r x * c.h x = c.claimed
  cancel : (cols.map Column.claimed).sum = 0

/-- Every fraction of `Lookup` bus `b` at the positions below `2 ^ N`. -/
def lookupAll (es : List Endpoint) (b : String) (N : ℕ) : List (List GF256 × GF256) :=
  (List.range (2 ^ N)).flatMap (lookupFractions es b)

theorem positionSum_eq (tag : String → GF256) (γ β : GF256) (es : List Endpoint) (b : String)
    (y : ℕ) :
    positionSum es b γ β y =
      (((es.filter fun e => e.busId = b ∧ e.spec.kind = .lookup).filter
        fun e => y < 2 ^ e.numVars).map fun e => e.mult y / e.denom tag γ β y).sum := by
  rw [positionSum, lookupFractions, List.map_map, List.filter_filter]
  refine congrArg List.sum ?_
  have hfilter : (fun e : Endpoint => decide (e.busId = b ∧ e.spec.kind = .lookup ∧
      y < 2 ^ e.numVars)) = fun e => decide (y < 2 ^ e.numVars) &&
        decide (e.busId = b ∧ e.spec.kind = .lookup) := by
    funext e
    by_cases h1 : e.busId = b <;> by_cases h2 : e.spec.kind = .lookup <;>
      by_cases h3 : y < 2 ^ e.numVars <;> simp [h1, h2, h3]
  rw [hfilter]
  refine List.map_congr_left fun e he => ?_
  have hk : e.spec.kind = .lookup := by
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.2.2.2
  have hnp : e.spec.kind ≠ .permutation := by rw [hk]; decide
  simp only [Function.comp_apply, Endpoint.denom, hnp, ↓reduceIte, keyAt_lookupKey]

/-- A `Lookup` bus's eq-weighted fractions cancel at (γ, β, r) when its bus identities hold there
and no denominator vanishes. -/
theorem lookupSum_eq_zero {tag : String → GF256} {γ β : GF256} {es : List Endpoint} {b : String}
    {N : ℕ} {r : Fin N → GF256} {cols : List Column}
    (hid : LookupIdentities tag γ β es b N r cols)
    (hden : ∀ p ∈ lookupAll es b N, γ + keyAt β p.1 ≠ 0) :
    ∑ y ∈ range (2 ^ N), eqAt r y * positionSum es b γ β y = 0 := by
  have hends : ∀ c ∈ cols, ∀ e ∈ c.ends, e ∈ es ∧ e.busId = b ∧ e.spec.kind = .lookup :=
    fun c hc e he => by
      have hmem : e ∈ cols.flatMap Column.ends := List.mem_flatMap.mpr ⟨c, hc, he⟩
      simpa using hid.perm.subset hmem
  have htall : ∀ e ∈ es.filter (fun e => e.busId = b ∧ e.spec.kind = .lookup), e.numVars ≤ N :=
    fun e he => by
      obtain ⟨c, hc, hec⟩ := List.mem_flatMap.mp (hid.perm.symm.subset he)
      rw [hid.height c hc e hec]
      exact hid.tall c hc
  let g : Endpoint → ℕ → GF256 := fun e x => eqAt r x * (e.mult x / e.denom tag γ β x)
  have hpos : ∀ y, eqAt r y * positionSum es b γ β y =
      (((es.filter fun e => e.busId = b ∧ e.spec.kind = .lookup).filter
        fun e => y < 2 ^ e.numVars).map fun e => g e y).sum := fun y => by
    rw [positionSum_eq tag, ← List.sum_map_mul_left]
  rw [sum_congr rfl fun y _ => hpos y, ← sum_by_position _ Endpoint.numVars N htall g,
    ← (hid.perm.map _).sum_eq, sum_flatMap_map, ← hid.cancel]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [← hid.sum c hc]
  have hG : (c.ends.map fun e => ∑ x ∈ range (2 ^ e.numVars), g e x) =
      c.ends.map fun e => ∑ x ∈ range (2 ^ c.numVars), g e x :=
    List.map_congr_left fun e he => by rw [hid.height c hc e he]
  rw [hG, ← sum_range_map_sum]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_range.mp hx
  rw [Column.value_eq (hid.consistent c hc x hx') fun e he => ?_, ← List.sum_map_mul_left]
  · obtain ⟨hes, hb, hk⟩ := hends c hc e he
    have hy : x < 2 ^ e.numVars := by rw [hid.height c hc e he]; exact hx'
    have hfr : (e.lookupKey x, e.mult x) ∈ lookupAll es b N := by
      refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr (lt_of_lt_of_le hx'
        (Nat.pow_le_pow_right (by norm_num) (hid.tall c hc))), ?_⟩
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hes, by simp [hb, hk, hy]⟩, rfl⟩
    have hnp : e.spec.kind ≠ .permutation := by rw [hk]; decide
    simpa [Endpoint.denom, hnp, keyAt_lookupKey] using hden _ hfr

end Hekate
