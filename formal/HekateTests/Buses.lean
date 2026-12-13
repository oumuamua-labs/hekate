-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only


module

public import Hekate.Air.Buses

/-!
# The bus rule

Known answers for keys, ranks and the two cancellations, and the controls the bus rule owes, each
a property the relation does not give because hekate's engine does not. Two equal tokens cancel
on one bus, and a row-index slot keeps them apart. A rank past `OMEGA_ORDER` aliases. A selector
of unbounded shape answers more emits as the prover raises its chiplet's height. A `Lookup` bus
binds by position, where a `Permutation` bus binds the multiset. A `Lookup` key ends at its last
nonzero slot, where a `Permutation` key's tag fixes its length.
-/

@[expose] public section

namespace Hekate.Tests

open Coords

/-- One column on a two-row table, holding `a` on row 0 and `b` on row 1. -/
def twoRows (a b : GF256) : ℕ → ℕ → GF256 := fun _ r => if r = 0 then a else b

/-- An endpoint of bus "b" of kind `kind` whose key is column 0 and the slots after it. -/
def endpoint (kind : BusKind) (extra : List BusSource) (V : ℕ → ℕ → GF256) : Endpoint :=
  ⟨"b", ⟨kind, .column 0 :: extra, none, none⟩, V, 1, fun _ => 0⟩

/-- The main table sends {57} and {83}, a chiplet receives them in the other order. -/
theorem permutation_balances :
    PermutationBalanced [endpoint .permutation [] (twoRows (ofNat 0x57) (ofNat 0x83)),
      endpoint .permutation [] (twoRows (ofNat 0x83) (ofNat 0x57))] := by
  decide +kernel

theorem permutation_refuses_lost_token :
    ¬PermutationBalanced [endpoint .permutation [] (twoRows (ofNat 0x57) (ofNat 0x83)),
      endpoint .permutation [] (twoRows (ofNat 0x83) (ofNat 0x83))] := by
  decide +kernel

/-- Two equal tokens cancel on one bus: an endpoint emitting {57} on both rows balances alone. -/
theorem equal_tokens_cancel :
    PermutationBalanced [endpoint .permutation [] (twoRows (ofNat 0x57) (ofNat 0x57))] := by
  decide +kernel

/-- A row-index slot keeps the two tokens apart. -/
theorem row_index_separates_tokens :
    ¬PermutationBalanced
      [endpoint .permutation [.rowIndexLeBytes 1] (twoRows (ofNat 0x57) (ofNat 0x57))] := by
  decide +kernel

/-- A `Lookup` bus binds by position: the same two values in the other order do not cancel. -/
theorem lookup_binds_by_position :
    LookupBalanced [endpoint .lookup [] (twoRows 1 (ofNat 2)),
        endpoint .lookup [] (twoRows 1 (ofNat 2))] ∧
      ¬LookupBalanced [endpoint .lookup [] (twoRows 1 (ofNat 2)),
        endpoint .lookup [] (twoRows (ofNat 2) 1)] := by
  decide +kernel

/-- A `Lookup` key carries no tag: {57} and {57, 0} are one key, and they cancel. -/
theorem lookup_drops_trailing_zeros :
    LookupBalanced [endpoint .lookup [] (twoRows (ofNat 0x57) (ofNat 0x83)),
      endpoint .lookup [.const 0] (twoRows (ofNat 0x57) (ofNat 0x83))] := by
  decide +kernel

/-- A `Permutation` key's tag fixes its length: {57} and {57, 0} stay two keys. -/
theorem permutation_keeps_trailing_zeros :
    ¬PermutationBalanced [endpoint .permutation [] (twoRows (ofNat 0x57) (ofNat 0x83)),
      endpoint .permutation [.const 0] (twoRows (ofNat 0x57) (ofNat 0x83))] := by
  decide +kernel

/-- A rank past `OMEGA_ORDER` aliases: the label of exponent p + 1 is that of exponent 1. -/
theorem rank_aliases_past_order : omega ^ (omegaOrder + 1) = omega ^ 1 := by
  rw [pow_add, omega_pow_order, one_mul]

/-- A sparse selector's second emit, on row 3, carries ω¹, and a row off it carries nothing. -/
theorem rank_clock_second_emit :
    rankClock 0 2 (some (.sparse [(1, 1), (3, 1)])) 3 = (omega ^ 1).toGF256 ∧
      rankClock 0 2 (some (.sparse [(1, 1), (3, 1)])) 2 = 0 := by
  decide +kernel

/-- A tiled selector answers more emits as the prover raises its chiplet's height. -/
theorem tiled_selector_grows_with_height :
    (emitRows 1 (some (.periodic 2 [1, 0]))).length = 1 ∧
      (emitRows 3 (some (.periodic 2 [1, 0]))).length = 4 := by
  decide +kernel

end Hekate.Tests
