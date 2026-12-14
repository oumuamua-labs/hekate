-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Soundness
public import HekateTests.Buses
public import HekateTests.Sat

/-!
# An accepted proof of a two-table program

`sat_or_cancel` takes `Accepted` as its hypothesis, and this file shows its fields hold together.
On `unordered`, a main table and a chiplet joined by one bus, both holding the same two bytes,
every field holds at every (γ, β) where no denominator vanishes. The refusals and both tables'
rules are `Sat`'s own conjuncts. One nonzero tag separates the one bus. Each table's bus column
holds its endpoint's fraction on every row, and the two claimed sums cancel. The `Lookup`
identities hold with no column, the program having no `Lookup` endpoint.

The theorem's `Lookup` branch names the bus that fails. On `twoLookups`, bus "a" balances and bus
"b" does not, and every witness of `LookupCancel` lies on bus "b" whatever the challenges, where a
balanced bus would meet a branch that named any `Lookup` endpoint at every challenge.
-/

@[expose] public section

namespace Hekate.Tests

open Coords Finset

/-- The traces of `unordered` that `Sat` accepts with both tables in one order. -/
abbrev honest : ℕ → ℕ → ℕ → GF256 := traces [ofNat 0x57, ofNat 0x83] [ofNat 0x57, ofNat 0x83]

/-- The endpoint `unordered` places on either of its tables under `honest`. -/
abbrev honestEnd : Endpoint := ⟨"b", token, honest 0, 1, fun _ => 0⟩

/-- A bus column per endpoint, holding the endpoint's fraction on every row of its table. -/
noncomputable def ownColumns (tag : String → GF256) (γ β : GF256) (es : List Endpoint) :
    List Column :=
  es.map fun e =>
    ⟨[e], e.numVars, fun x => e.mult x * (e.denom tag γ β x)⁻¹,
      ∑ x ∈ range (2 ^ e.numVars), e.mult x * (e.denom tag γ β x)⁻¹⟩

theorem unordered_endpoints : unordered.endpoints ⟨1, [1]⟩ honest = [honestEnd, honestEnd] :=
  rfl

theorem flatMap_ownColumns (tag : String → GF256) (γ β : GF256) (es : List Endpoint) :
    (ownColumns tag γ β es).flatMap Column.ends = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa [ownColumns] using ih

theorem ownColumns_height (tag : String → GF256) (γ β : GF256) (es : List Endpoint) :
    ∀ c ∈ ownColumns tag γ β es, ∀ e ∈ c.ends, e.numVars = c.numVars := by
  intro c hc e he
  obtain ⟨e₀, -, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_singleton.mp he]

theorem ownColumns_consistent {tag : String → GF256} {γ β : GF256} {es : List Endpoint}
    (hd : ∀ e ∈ es, ∀ x < 2 ^ e.numVars, e.denom tag γ β x ≠ 0) :
    ∀ c ∈ ownColumns tag γ β es, ∀ x < 2 ^ c.numVars, c.Consistent tag γ β x := by
  intro c hc x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  simp only [Column.Consistent]
  rw [mul_assoc, inv_mul_cancel₀ (hd e he x hx), mul_one]

theorem ownColumns_sum (tag : String → GF256) (γ β : GF256) (es : List Endpoint) :
    ∀ c ∈ ownColumns tag γ β es, ∑ x ∈ range (2 ^ c.numVars), c.h x = c.claimed := by
  intro c hc
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
  rfl

theorem unordered_accepted (γ β : GF256)
    (hd : ∀ x < 2, honestEnd.denom (fun _ => 1) γ β x ≠ 0) :
    Accepted unordered ⟨1, [1]⟩ [] honest (fun _ => 1) γ β (fun _ _ => 0)
      (ownColumns (fun _ => 1) γ β [honestEnd, honestEnd]) fun _ => [] := by
  have hs := unordered_answers_in_any_order.1
  have hd' : ∀ e ∈ [honestEnd, honestEnd], ∀ x < 2 ^ e.numVars,
      e.denom (fun _ => 1) γ β x ≠ 0 := by
    intro e he
    obtain rfl : e = honestEnd := by simpa using he
    exact hd
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_, ?_, fun b => ?_⟩ <;> rw [unordered_endpoints]
  · refine ⟨fun _ _ _ => one_ne_zero, fun e he e' he' _ _ _ => ?_⟩
    obtain rfl : e = honestEnd := by simpa using he
    obtain rfl : e' = honestEnd := by simpa using he'
    rfl
  · refine ⟨?_, ownColumns_height _ _ _ _, ownColumns_consistent hd', ownColumns_sum _ _ _ _, ?_⟩
    · rw [flatMap_ownColumns]
      simp [token]
    · simp only [ownColumns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact CharTwo.add_self_eq_zero _
  · exact ⟨by simp [token], by simp, by simp, by simp, by simp, rfl⟩

/-- An endpoint of `Lookup` bus `b` whose key is its table's one column. -/
def lookupOn (b : String) (V : ℕ → ℕ → GF256) : Endpoint :=
  ⟨b, ⟨.lookup, [.column 0], none, none⟩, V, 1, fun _ => 0⟩

/-- Bus "a" balanced, both endpoints holding 1 then {02}; bus "b" failing, its second endpoint
holding them in the other order. -/
abbrev twoLookups : List Endpoint :=
  [lookupOn "a" (twoRows 1 (ofNat 2)), lookupOn "a" (twoRows 1 (ofNat 2)),
    lookupOn "b" (twoRows 1 (ofNat 2)), lookupOn "b" (twoRows (ofNat 2) 1)]

theorem twoLookups_fail : ¬LookupBalanced twoLookups := by
  decide +kernel

theorem twoLookups_failing_bus :
    ∀ e ∈ twoLookups, e.spec.kind = .lookup → ∀ y₀ < 2 ^ e.numVars,
      listWeight (lookupFractions twoLookups e.busId y₀) (e.lookupKey y₀) ≠ 0 →
        e.busId = "b" := by
  decide +kernel

theorem lookupCancel_on_failing_bus {γ β : GF256}
    {r : (b : String) → Fin (lookupVars twoLookups b) → GF256} {L : ℕ}
    (h : LookupCancel twoLookups γ β r L) : ∃ e ∈ twoLookups, e.busId = "b" := by
  obtain ⟨e, he, hk, y₀, hy₀, hw, -⟩ := h
  exact ⟨e, he, twoLookups_failing_bus e he hk y₀ hy₀ hw⟩

end Hekate.Tests
