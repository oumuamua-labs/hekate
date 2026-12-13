-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Soundness.Buses
public import Hekate.Soundness.LogUp
public import Hekate.Tower.Levels
public import Mathlib.Algebra.CharP.Two

/-!
# Sums of fractions

The controls the logUp step owes. Keys must be trimmed: a key and the same key with a zero past its
last slot take one value at every β, the collision a `Lookup` bus's keys of two widths would meet.
Multiplicities count modulo two: two fractions of one key cancel at every γ. Tags must separate the
buses: under one tag, a token on each of two buses leaves no fraction, though neither bus balances.
-/

@[expose] public section

namespace Hekate.Tests

theorem untrimmed_keys_collide (β c : GF256) : keyAt β [c] = keyAt β [c, 0] := by
  simp only [keyAt, mul_zero, add_zero]

theorem two_fractions_of_one_key_cancel {F : Type*} [Field F] [DecidableEq F] [CharP F 2]
    (γ c : F) : ∑ i : Fin 2, (fun _ => (1 : F)) i / (γ + (fun _ => c) i) = 0 := by
  refine sum_div_eq_zero (fun k => ?_) γ
  unfold weight
  by_cases hk : c = k
  · rw [Finset.filter_true_of_mem fun _ _ => hk, Fin.sum_univ_two, CharTwo.add_self_eq_zero]
  · rw [Finset.filter_false_of_mem fun _ _ => hk, Finset.sum_empty]

/-- An endpoint of bus `busId` with one row, emitting {57} from column 0. -/
def oneToken (busId : String) : Endpoint :=
  ⟨busId, ⟨.permutation, [.column 0], none, none⟩, fun _ _ => Coords.ofNat 0x57, 0, fun _ => 0⟩

theorem shared_tag_cancels_across_buses :
    listWeight (permFractions (fun _ => 1) [oneToken "a", oneToken "b"])
        [Coords.ofNat 0x57, 1] = 0 ∧
      ¬PermutationBalanced [oneToken "a", oneToken "b"] := by
  decide +kernel

end Hekate.Tests
