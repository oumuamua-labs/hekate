-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Buses
public import Hekate.Soundness.LogUp
public import Hekate.Soundness.Positions
public import Hekate.Tower.Levels

/-!
# The bus rule from logUp

An accepted zerocheck leaves each bus column of a table with two identities, its consistency
identity on every row and its bus sum over all rows, and the verifier then checks that the
claimed sums of each group cancel (`hekate_verifier::logup::check_bus_sum_matching`).
Summed, they say that the fractions m/(γ + k) of the endpoints of a group cancel. This file
derives the relation's bus rule from that cancellation, the step of logUp.

All `Permutation` buses share one group (`BusGroup::Permutation`), and a key there closes on its
bus's tag: Σ βʲ·slotⱼ + βʷ·tag for a key of w slots (`key_schedule`). The verifier refuses a zero
tag and two buses with one tag (`validate_bus_tags`), a hash the model does not compute, and the
refusal enters as a hypothesis (`TagsSeparate`). Under it every closed key is trimmed, and the
multiplicity of a closed key is the sum `PermutationBalanced` asks to vanish
(`listWeight_permFractions`). Unless every key cancels, the fractions then cancel, with no
denominator zero, at few challenges (γ, β) (`card_permutation_unbalanced_le`).

A `Lookup` bus is a group of its own, its keys carry no tag, and its rows are weighted by eq(r, y)
at a point r drawn for the bus, each table's row y at position y of the bus's tallest height
(`BusGroup::row_weight`). Its fractions at a position, keys trimmed of the zeros past their last
slot (`lookupFractions`, `keyAt_lookupKey`), have the multiplicities `LookupBalanced` asks to vanish
(`listWeight_lookupFractions`). Unless they do, either the challenges (γ, β) cancel that position's
fractions, which logUp bounds, or the eq-weighted sum vanishes at r though one of its values does
not, which `Hekate.Soundness.Positions` bounds (`card_lookup_unbalanced_le`).
-/

@[expose] public section

namespace Hekate

/-- The fractions the endpoints add to the one `Permutation` sum, as (key, multiplicity) pairs:
for every row of every `Permutation` endpoint, its key closed by its bus's tag. -/
def permFractions (tag : String → GF256) : List Endpoint → List (List GF256 × GF256)
  | [] => []
  | e :: es =>
    (if e.spec.kind = .permutation then
        (List.range (2 ^ e.numVars)).map fun x => (e.key x ++ [tag e.busId], e.mult x)
      else []) ++ permFractions tag es

/-- `validate_bus_tags` on the endpoints `es`: every `Permutation` bus's tag is nonzero, and two
`Permutation` buses have one tag only if they are one bus. -/
def TagsSeparate (tag : String → GF256) (es : List Endpoint) : Prop :=
  (∀ e ∈ es, e.spec.kind = .permutation → tag e.busId ≠ 0) ∧
    ∀ e ∈ es, ∀ e' ∈ es, e.spec.kind = .permutation → e'.spec.kind = .permutation →
      tag e.busId = tag e'.busId → e.busId = e'.busId

theorem mem_permFractions {tag : String → GF256} {es : List Endpoint} {p : List GF256 × GF256}
    (hp : p ∈ permFractions tag es) :
    ∃ e ∈ es, e.spec.kind = .permutation ∧ ∃ x, p = (e.key x ++ [tag e.busId], e.mult x) := by
  induction es with
  | nil => simp [permFractions] at hp
  | cons e es ih =>
    rw [permFractions, List.mem_append] at hp
    rcases hp with hp | hp
    · split at hp
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
        exact ⟨e, by simp, by assumption, x, rfl⟩
      · simp at hp
    · obtain ⟨e', he', hk, x, rfl⟩ := ih hp
      exact ⟨e', by simp [he'], hk, x, rfl⟩

/-- The multiplicity of a closed key among one endpoint's fractions: the endpoint's count of the
key when it sits on the key's bus, and nothing otherwise. -/
theorem listWeight_endpoint {tag : String → GF256} {all : List Endpoint}
    (ht : TagsSeparate tag all) {e e' : Endpoint} (he : e ∈ all) (he' : e' ∈ all)
    (hperm : e.spec.kind = .permutation) (x : ℕ) :
    listWeight (if e'.spec.kind = .permutation then
        (List.range (2 ^ e'.numVars)).map fun y => (e'.key y ++ [tag e'.busId], e'.mult y)
      else []) (e.key x ++ [tag e.busId]) =
      if e'.busId = e.busId ∧ e'.spec.kind = .permutation then e'.count (e.key x) else 0 := by
  by_cases hk : e'.spec.kind = .permutation
  · by_cases hb : e'.busId = e.busId
    · simp only [hk, hb, and_self, ↓reduceIte, listWeight, List.map_map, Endpoint.count]
      congr 1
      refine List.map_congr_left fun y _ => ?_
      simp only [Function.comp_apply, List.append_left_inj]
    · simp only [hk, hb, false_and, ↓reduceIte, listWeight, List.map_map]
      refine List.sum_eq_zero fun v hv => ?_
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hv
      simp only [Function.comp_apply]
      refine ite_eq_right_iff.mpr fun heq => absurd (ht.2 e' he' e he hk hperm ?_) hb
      exact List.singleton_inj.mp (List.append_inj' heq rfl).2
  · simp [hk, listWeight]

/-- The multiplicity of the key `e` emits on row `x`, closed by its bus's tag, among the fractions
of `es`: the sum `PermutationBalanced` asks to vanish. -/
theorem listWeight_permFractions {tag : String → GF256} {all : List Endpoint}
    (ht : TagsSeparate tag all) {e : Endpoint} (he : e ∈ all) (hperm : e.spec.kind = .permutation)
    (x : ℕ) :
    ∀ es : List Endpoint, (∀ e' ∈ es, e' ∈ all) →
      listWeight (permFractions tag es) (e.key x ++ [tag e.busId]) =
        ((es.filter fun e' => e'.busId = e.busId ∧ e'.spec.kind = .permutation).map
          fun e' => e'.count (e.key x)).sum
  | [], _ => by simp [permFractions, listWeight]
  | e' :: es, hsub => by
    have ih := listWeight_permFractions ht he hperm x es fun e'' h => hsub e'' (by simp [h])
    have hblock := listWeight_endpoint ht he (hsub e' (by simp)) hperm x
    rw [permFractions, listWeight_append, hblock, ih, List.filter_cons]
    by_cases hc : e'.busId = e.busId ∧ e'.spec.kind = .permutation
    · simp [hc]
    · simp [hc]

theorem permFractions_trimmed {tag : String → GF256} {es : List Endpoint}
    (ht : TagsSeparate tag es) : ∀ p ∈ permFractions tag es, Trimmed p.1 := fun p hp => by
  obtain ⟨e', he', hk, y, rfl⟩ := mem_permFractions hp
  intro _
  simpa using ht.1 e' he' hk

theorem permFractions_length_le {tag : String → GF256} {es : List Endpoint} {L : ℕ}
    (hL : ∀ e ∈ es, e.spec.slots.length + 1 ≤ L) :
    ∀ p ∈ permFractions tag es, p.1.length ≤ L := fun p hp => by
  obtain ⟨e', he', -, y, rfl⟩ := mem_permFractions hp
  simpa [Endpoint.key] using hL e' he'

/-- A failed `Permutation` rule leaves a closed key whose multiplicities do not sum to zero. -/
theorem exists_listWeight_ne_zero {tag : String → GF256} {es : List Endpoint}
    (ht : TagsSeparate tag es) (h : ¬PermutationBalanced es) :
    ∃ k, listWeight (permFractions tag es) k ≠ 0 := by
  rw [PermutationBalanced, List.forall_iff_forall_mem] at h
  push Not at h
  obtain ⟨e, he, hperm, x, -, hsum⟩ := h
  exact ⟨e.key x ++ [tag e.busId], by
    rw [listWeight_permFractions ht he hperm x es fun _ h => h]
    exact hsum⟩

/-- `Permutation` buses from logUp: when some key's multiplicities do not sum to zero, the
fractions of every `Permutation` endpoint cancel, with no denominator zero, at few challenges
(γ, β). -/
theorem card_permutation_unbalanced_le {tag : String → GF256} {es : List Endpoint} {L : ℕ}
    (ht : TagsSeparate tag es) (hL : ∀ e ∈ es, e.spec.slots.length + 1 ≤ L)
    (h : ¬PermutationBalanced es) :
    (Finset.univ.filter fun c : GF256 × GF256 =>
        (∀ p ∈ permFractions tag es, c.1 + keyAt c.2 p.1 ≠ 0) ∧
        ((permFractions tag es).map fun p => p.2 / (c.1 + keyAt c.2 p.1)).sum = 0).card ≤
      Fintype.card GF256 *
        ((permFractions tag es).length * (permFractions tag es).length * L +
          (permFractions tag es).length) := by
  obtain ⟨k, hk⟩ := exists_listWeight_ne_zero ht h
  exact card_vanishing_list_le (permFractions_trimmed ht) (permFractions_length_le hL) hk

theorem keyAt_append (β : GF256) (l l' : List GF256) :
    keyAt β (l ++ l') = keyAt β l + β ^ l.length * keyAt β l' := by
  induction l with
  | nil => simp [keyAt]
  | cons c l ih =>
    simp only [List.cons_append, keyAt, ih, List.length_cons, pow_succ]
    ring

theorem keyAt_eq_zero (β : GF256) {l : List GF256} (h : ∀ c ∈ l, c = 0) : keyAt β l = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [keyAt, h c (by simp), ih fun c hc => h c (by simp [hc]), mul_zero, add_zero]

/-- A trimmed lookup key takes the value of the key it trims: the zeros past the last slot add
nothing to Σ βʲ·slotⱼ. -/
theorem keyAt_lookupKey (β : GF256) (e : Endpoint) (y : ℕ) :
    keyAt β (e.lookupKey y) = keyAt β (e.key y) := by
  have hkey : e.key y = e.lookupKey y ++ ((e.key y).reverse.takeWhile (· == 0)).reverse := by
    rw [Endpoint.lookupKey, ← List.reverse_append, List.takeWhile_append_dropWhile,
      List.reverse_reverse]
  conv_rhs => rw [hkey]
  rw [keyAt_append, keyAt_eq_zero β (l := ((e.key y).reverse.takeWhile (· == 0)).reverse)
    (fun c hc => ?_), mul_zero, add_zero]
  have := List.all_eq_true.mp (List.all_takeWhile (p := (· == (0 : GF256)))
    (l := (e.key y).reverse)) c (List.mem_reverse.mp hc)
  simpa using this

/-- A list reversed after its leading zeros are dropped ends on a nonzero element. -/
theorem trimmed_reverse_dropWhile (l : List GF256) : Trimmed (l.dropWhile (· == 0)).reverse := by
  intro hne
  rw [List.getLast_reverse]
  have h := List.head_dropWhile_not (l := l) (· == (0 : GF256)) (by simpa using hne)
  simpa using h

theorem trimmed_lookupKey (e : Endpoint) (y : ℕ) : Trimmed (e.lookupKey y) :=
  trimmed_reverse_dropWhile (e.key y).reverse

theorem length_lookupKey_le (e : Endpoint) (y : ℕ) :
    (e.lookupKey y).length ≤ e.spec.slots.length := by
  rw [Endpoint.lookupKey, List.length_reverse]
  refine (List.dropWhile_sublist _).length_le.trans ?_
  simp [Endpoint.key]

/-- The fractions of `Lookup` bus `b` at position `y`, as (key, multiplicity) pairs: every `Lookup`
endpoint of the bus whose table reaches `y`, its trimmed key and its multiplicity there. -/
def lookupFractions (es : List Endpoint) (b : String) (y : ℕ) : List (List GF256 × GF256) :=
  (es.filter fun e => e.busId = b ∧ e.spec.kind = .lookup ∧ y < 2 ^ e.numVars).map
    fun e => (e.lookupKey y, e.mult y)

/-- The fractions of `Lookup` bus `b` at position `y` summed at the challenges (γ, β). -/
noncomputable def positionSum (es : List Endpoint) (b : String) (γ β : GF256) (y : ℕ) : GF256 :=
  ((lookupFractions es b y).map fun p => p.2 / (γ + keyAt β p.1)).sum

/-- The multiplicity of the key `e` emits at position `y` among its bus's fractions there: the sum
`LookupBalanced` asks to vanish. -/
theorem listWeight_lookupFractions (es : List Endpoint) (e : Endpoint) (y : ℕ) :
    listWeight (lookupFractions es e.busId y) (e.lookupKey y) =
      ((es.filter fun e' =>
          e'.busId = e.busId ∧ e'.spec.kind = .lookup ∧ y < 2 ^ e'.numVars).map
        fun e' => if e'.lookupKey y = e.lookupKey y then e'.mult y else 0).sum := by
  simp only [listWeight, lookupFractions, List.map_map]
  rfl

/-- `Lookup` buses from logUp: when the keys at position `y₀` of the bus of `e` do not cancel, the
eq-weighted fractions of the bus cancel, with no denominator zero at `y₀`, at few challenges
(γ, β, r), `r` a point of `N` coordinates for a bus no taller than `2 ^ N`. -/
theorem card_lookup_unbalanced_le {es : List Endpoint} {L N : ℕ}
    (hL : ∀ e ∈ es, e.spec.slots.length ≤ L) {e : Endpoint} (he : e ∈ es)
    (hk : e.spec.kind = .lookup) {y₀ : ℕ} (hy₀ : y₀ < 2 ^ e.numVars)
    (hN : ∀ e' ∈ es, e'.busId = e.busId → e'.spec.kind = .lookup → e'.numVars ≤ N)
    (h : listWeight (lookupFractions es e.busId y₀) (e.lookupKey y₀) ≠ 0) :
    (Finset.univ.filter fun c : (GF256 × GF256) × (Fin N → GF256) =>
        (∀ p ∈ lookupFractions es e.busId y₀, c.1.1 + keyAt c.1.2 p.1 ≠ 0) ∧
        ∑ y ∈ Finset.range (2 ^ N), eqAt c.2 y * positionSum es e.busId c.1.1 c.1.2 y = 0).card ≤
      Fintype.card GF256 ^ (N + 1) *
        ((lookupFractions es e.busId y₀).length * (lookupFractions es e.busId y₀).length * L +
          (lookupFractions es e.busId y₀).length + N) := by
  have hmem : ∀ p ∈ lookupFractions es e.busId y₀, ∃ e' ∈ es, p = (e'.lookupKey y₀, e'.mult y₀) :=
    fun p hp => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hp
      exact ⟨e', (List.mem_filter.mp he').1, rfl⟩
  refine card_weighted_vanishing_le
    (lt_of_lt_of_le hy₀ (Nat.pow_le_pow_right (by norm_num) (hN e he rfl hk)))
    (fun p hp => ?_) (fun p hp => ?_) h fun _ _ => rfl
  · obtain ⟨e', -, rfl⟩ := hmem p hp
    exact trimmed_lookupKey e' y₀
  · obtain ⟨e', he', rfl⟩ := hmem p hp
    exact (length_lookupKey_le e' y₀).trans (hL e' he')

end Hekate
