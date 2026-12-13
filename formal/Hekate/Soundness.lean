-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Sat
public import Hekate.Soundness.Columns

/-!
# What an accepted proof certifies

An accepted proof certifies `Sat`, except when its challenges fall into a set
that the committed tables fix before any challenge is drawn, and that set
holds few challenges. The proof states what acceptance gives, then derives
from it the bus rule, the part of `Sat` acceptance does not give outright.

Acceptance gives three things, gathered in `Accepted`. The verifier's refusals pass, and every
table holds its rules on its committed trace, each cell in its column's field, every root on
every row, every boundary and every fixed column. These are what the zerocheck's soundness and
the binding of its claims certify, and they are `Table.Holds` word for word. Every bus group
holds its identities at the drawn challenges, each column consistent on every row, each bus
sum its claimed sum and the claimed sums of the group cancelling (`PermIdentities`,
`LookupIdentities`), with the tags of the `Permutation` buses apart (`TagsSeparate`).

The bus rule is left to derive. From the bus identities, the logUp step proved in
`Hekate.Soundness` yields the relation's bus rule, or names a failing group and places the
challenges in that group's cancellation set, whose size it bounds (`PermCancel`, `LookupCancel`).
Joined with the table rules, they give `sat_or_cancel`, whose bound becomes a probability once
`Hekate.Join` fixes each set before its challenges.
-/

@[expose] public section

namespace Hekate

/-- The coordinates of `Lookup` bus `b`'s point: the variables of its tallest table. -/
def lookupVars (es : List Endpoint) (b : String) : ℕ :=
  ((es.filter fun e => e.busId = b ∧ e.spec.kind = .lookup).map Endpoint.numVars).foldr max 0

theorem le_foldr_max {l : List ℕ} {n : ℕ} (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons m l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem numVars_le_lookupVars {es : List Endpoint} {e : Endpoint} (he : e ∈ es)
    (hk : e.spec.kind = .lookup) : e.numVars ≤ lookupVars es e.busId :=
  le_foldr_max (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hk]⟩, rfl⟩)

/-- What an accepted proof of program `π` at heights `h` gives, at its drawn challenges (γ, β) and
`Lookup` points `r`: the verifier's refusals passed, every table's rules on its committed trace,
the tags of the `Permutation` buses apart, and every bus group's identities. Base mode checks the
rules and bus columns in `HekateVerifier::verify_zerocheck`, each weighted by its own power of α
(`permutation::AlphaSchedule`, `permutation::bus_alpha_weights`), zero knowledge in the outer
rows `hekate_program::outer::table_record` writes, tested in `ligero::LinearBatch`. -/
structure Accepted (π : Program) (h : Heights) (pub : List GF256) (T : ℕ → ℕ → ℕ → GF256)
    (tag : String → GF256) (γ β : GF256)
    (r : (b : String) → Fin (lookupVars (π.endpoints h T) b) → GF256)
    (permCols : List Column) (lookupCols : String → List Column) : Prop where
  admits : π.Admits h pub
  main : π.main.Holds (T 0) h.main pub
  chiplets : ∀ i (hi : i < π.chiplets.length),
    (π.chiplets[i]'hi).Holds (T (i + 1)) (h.chiplets.getD i 0) []
  tags : TagsSeparate tag (π.endpoints h T)
  perm : PermIdentities tag γ β (π.endpoints h T) permCols
  lookup : ∀ b, LookupIdentities tag γ β (π.endpoints h T) b (lookupVars (π.endpoints h T) b)
    (r b) (lookupCols b)

/-- The `Permutation` group fails, and (γ, β) lies in its cancellation set, which holds at most
`|F|·N + |F|·(N²·L + N)` challenges for its `N` fractions. -/
def PermCancel (tag : String → GF256) (es : List Endpoint) (γ β : GF256) (L : ℕ) : Prop :=
  ¬PermutationBalanced es ∧ CancelAt (permFractions tag es) (γ, β) ∧
    (cancelSet (permFractions tag es)).card ≤
      Fintype.card GF256 * (permFractions tag es).length +
        Fintype.card GF256 * ((permFractions tag es).length *
          (permFractions tag es).length * L + (permFractions tag es).length)

/-- `Lookup` bus `e.busId` fails at position `y₀`, where its fractions leave `e`'s key a nonzero
weight, and (γ, β) with the bus's point lies in that bus's cancellation set, of the size
`card_weightedCancelSet_le` bounds. -/
def LookupCancel (es : List Endpoint) (γ β : GF256)
    (r : (b : String) → Fin (lookupVars es b) → GF256) (L : ℕ) : Prop :=
  ∃ e ∈ es, e.spec.kind = .lookup ∧ ∃ y₀ < 2 ^ e.numVars,
    listWeight (lookupFractions es e.busId y₀) (e.lookupKey y₀) ≠ 0 ∧
    WeightedCancelAt (lookupVars es e.busId) (lookupAll es e.busId (lookupVars es e.busId))
      (positionSum es e.busId) ((γ, β), r e.busId) ∧
    (weightedCancelSet (lookupVars es e.busId)
      (lookupAll es e.busId (lookupVars es e.busId)) (positionSum es e.busId)).card ≤
      Fintype.card GF256 * (lookupAll es e.busId (lookupVars es e.busId)).length *
          Fintype.card GF256 ^ lookupVars es e.busId +
        Fintype.card GF256 ^ (lookupVars es e.busId + 1) *
          ((lookupFractions es e.busId y₀).length * (lookupFractions es e.busId y₀).length *
              L + (lookupFractions es e.busId y₀).length + lookupVars es e.busId)

/-- The `Permutation` group: its rule holds, or it fails and (γ, β) lies in its cancellation set. -/
theorem permutation_or_cancel {tag : String → GF256} {γ β : GF256} {es : List Endpoint}
    {cols : List Column} {L : ℕ} (ht : TagsSeparate tag es) (hid : PermIdentities tag γ β es cols)
    (hL : ∀ e ∈ es, e.spec.slots.length + 1 ≤ L) :
    PermutationBalanced es ∨ PermCancel tag es γ β L := by
  by_cases hb : PermutationBalanced es
  · exact Or.inl hb
  refine Or.inr ⟨hb, ?_, ?_⟩
  · by_cases hz : ∃ p ∈ permFractions tag es, γ + keyAt β p.1 = 0
    · exact Or.inl hz
    · push Not at hz
      exact Or.inr (permSum_eq_zero hid hz)
  · obtain ⟨k, hk⟩ := exists_listWeight_ne_zero ht hb
    exact card_cancelSet_le (permFractions_trimmed ht) (permFractions_length_le hL) hk

/-- The `Lookup` rule holds, or some `Lookup` bus fails and its challenges (γ, β, r) lie in its
cancellation set. -/
theorem lookup_or_cancel {tag : String → GF256} {γ β : GF256} {es : List Endpoint}
    {r : (b : String) → Fin (lookupVars es b) → GF256} {cols : String → List Column} {L : ℕ}
    (hid : ∀ b, LookupIdentities tag γ β es b (lookupVars es b) (r b) (cols b))
    (hL : ∀ e ∈ es, e.spec.slots.length ≤ L) :
    LookupBalanced es ∨ LookupCancel es γ β r L := by
  by_cases hb : LookupBalanced es
  · exact Or.inl hb
  refine Or.inr ?_
  rw [LookupBalanced, List.forall_iff_forall_mem] at hb
  push Not at hb
  obtain ⟨e, he, hk, y₀, hy₀, hsum⟩ := hb
  have hw : listWeight (lookupFractions es e.busId y₀) (e.lookupKey y₀) ≠ 0 := by
    rw [listWeight_lookupFractions]
    exact hsum
  have hy₀N : y₀ < 2 ^ lookupVars es e.busId :=
    lt_of_lt_of_le hy₀ (Nat.pow_le_pow_right (by norm_num) (numVars_le_lookupVars he hk))
  have hmem : ∀ p ∈ lookupFractions es e.busId y₀, ∃ e' ∈ es, p = (e'.lookupKey y₀, e'.mult y₀) :=
    fun p hp => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hp
      exact ⟨e', (List.mem_filter.mp he').1, rfl⟩
  refine ⟨e, he, hk, y₀, hy₀, hw, ?_, ?_⟩
  · by_cases hz : ∃ p ∈ lookupAll es e.busId (lookupVars es e.busId), γ + keyAt β p.1 = 0
    · exact Or.inl hz
    · push Not at hz
      exact Or.inr (lookupSum_eq_zero (hid e.busId) hz)
  · refine card_weightedCancelSet_le (fun p hp => List.mem_flatMap.mpr
      ⟨y₀, List.mem_range.mpr hy₀N, hp⟩) hy₀N (fun p hp => ?_) (fun p hp => ?_) hw
      fun _ _ => rfl
    · obtain ⟨e', -, rfl⟩ := hmem p hp
      exact trimmed_lookupKey e' y₀
    · obtain ⟨e', he', rfl⟩ := hmem p hp
      exact (length_lookupKey_le e' y₀).trans (hL e' he')

/-- An accepted proof certifies `Sat`, unless a bus group fails and its challenges lie in that
group's cancellation set, a set the committed tables fix and whose size the statement bounds. -/
theorem sat_or_cancel {π : Program} {h : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256}
    {tag : String → GF256} {γ β : GF256}
    {r : (b : String) → Fin (lookupVars (π.endpoints h T) b) → GF256} {permCols : List Column}
    {lookupCols : String → List Column} {L : ℕ}
    (hacc : Accepted π h pub T tag γ β r permCols lookupCols)
    (hL : ∀ e ∈ π.endpoints h T, e.spec.slots.length + 1 ≤ L) :
    Sat π h pub T ∨ PermCancel tag (π.endpoints h T) γ β L ∨
      LookupCancel (π.endpoints h T) γ β r L := by
  rcases permutation_or_cancel hacc.tags hacc.perm hL with hp | hp
  · rcases lookup_or_cancel hacc.lookup (fun e he => (Nat.le_succ _).trans (hL e he)) with
      hl | hl
    · exact Or.inl ⟨hacc.admits, hacc.main, hacc.chiplets, hp, hl⟩
    · exact Or.inr (Or.inr hl)
  · exact Or.inr (Or.inl hp)

end Hekate
