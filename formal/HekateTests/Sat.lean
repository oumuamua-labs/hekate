-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Sat

/-!
# The relation on whole programs

`Sat` is checked here on programs of a main table and its chiplets joined by a bus, two rows each.
An unordered bus binds the multiset of what crosses it: the chiplet may answer in either order,
and a lost token or a cell outside its column's field breaks the relation. An ordered bus binds
the order as well, its `t`-th request to its `t`-th response, which is what the ranks are for.

Every refusal of `Program.Admits` turns away a program the relation otherwise admits,
changed in the one place the refusal reads, and every conjunct has such a test.
-/

@[expose] public section

namespace Hekate.Tests

open Coords

/-- A table of one byte column, no constraint, and one bus endpoint. -/
def busTable (busId : String) (spec : BusSpec) : Table :=
  ⟨[.b8], [.b8], none, ⟨#[], []⟩, [], [], [(busId, spec)]⟩

/-- The traces of a main table and a chiplet, one column each. -/
def traces (main chiplet : List GF256) : ℕ → ℕ → ℕ → GF256 :=
  fun t _ r => (if t = 0 then main else chiplet).getD r 0

/-- An endpoint of an unordered bus on column 0. -/
def token : BusSpec := ⟨.permutation, [.column 0], none, none⟩

/-- The request endpoint of an ordered bus on column 0. -/
def request : BusSpec := ⟨.permutation, [.column 0, .emitRank .request], none, none⟩

/-- The response endpoint of an ordered bus on column 0. -/
def response : BusSpec := ⟨.permutation, [.column 0, .emitRank .response], none, none⟩

/-- An unordered bus "b" from the main table to a chiplet. -/
def unordered : Program := ⟨busTable "b" token, [busTable "b" token], 0⟩

/-- An ordered bus "o": the main table requests, the chiplet responds. -/
def ordered : Program := ⟨busTable "o" request, [busTable "o" response], 0⟩

/-- A chiplet that responds on its row 0 alone: its selector is column 1, pinned to a cadence. -/
def counted : Table :=
  ⟨[.b8, .bit], [.b8, .bit], none, ⟨#[], []⟩, [], [⟨1, .cadence 1 1 0 [1]⟩],
    [("o", { response with selector := some 1 })]⟩

theorem unordered_answers_in_any_order :
    Sat unordered ⟨1, [1]⟩ [] (traces [ofNat 0x57, ofNat 0x83] [ofNat 0x57, ofNat 0x83]) ∧
      Sat unordered ⟨1, [1]⟩ [] (traces [ofNat 0x57, ofNat 0x83] [ofNat 0x83, ofNat 0x57]) := by
  decide +kernel

theorem unordered_refuses_lost_token :
    ¬Sat unordered ⟨1, [1]⟩ [] (traces [ofNat 0x57, ofNat 0x83] [ofNat 0x83, ofNat 0x83]) := by
  decide +kernel

theorem unordered_refuses_cell_outside_field :
    ¬Sat unordered ⟨1, [1]⟩ [] (traces [ofNat 0x157, ofNat 0x83] [ofNat 0x157, ofNat 0x83]) := by
  decide +kernel

theorem ordered_pairs_in_order :
    Sat ordered ⟨1, [1]⟩ [] (traces [ofNat 0x57, ofNat 0x83] [ofNat 0x57, ofNat 0x83]) := by
  decide +kernel

theorem ordered_refuses_swapped_answers :
    ¬Sat ordered ⟨1, [1]⟩ [] (traces [ofNat 0x57, ofNat 0x83] [ofNat 0x83, ofNat 0x57]) := by
  decide +kernel

theorem admits_lone_table : Program.Admits ⟨busTable "b" token, [], 0⟩ ⟨1, []⟩ [] := by
  decide +kernel

theorem refuses_bus_column_outside_table :
    ¬Program.Admits ⟨busTable "b" ⟨.permutation, [.column 1], none, none⟩, [], 0⟩ ⟨1, []⟩ [] := by
  decide +kernel

theorem refuses_cell_outside_virtual_columns :
    ¬Program.Admits ⟨{ busTable "b" token with ast := ⟨#[.cell ⟨1, true⟩], [0]⟩ }, [], 0⟩
      ⟨1, []⟩ [] := by
  decide +kernel

theorem refuses_virtual_column_without_claim :
    ¬Program.Admits ⟨{ busTable "b" token with virtualLayout := [.b8, .b8] }, [], 0⟩
      ⟨1, []⟩ [] := by
  decide +kernel

theorem refuses_chiplet_boundary_on_public_input :
    ¬Program.Admits
      ⟨busTable "b" token, [{ busTable "b" token with boundaries := [⟨0, 0, .publicInput 0⟩] }], 0⟩
      ⟨1, [1]⟩ [] := by
  decide +kernel

theorem refuses_main_past_max_vars :
    Program.Admits ⟨busTable "b" token, [], 0⟩ ⟨maxTableVars, []⟩ [] ∧
      ¬Program.Admits ⟨busTable "b" token, [], 0⟩ ⟨maxTableVars + 1, []⟩ [] := by
  decide +kernel

theorem refuses_undeclared_public_input :
    Program.Admits ⟨busTable "b" token, [], 1⟩ ⟨1, []⟩ [0] ∧
      ¬Program.Admits ⟨busTable "b" token, [], 0⟩ ⟨1, []⟩ [0] := by
  decide +kernel

theorem refuses_child_after_node :
    Program.Admits ⟨{ busTable "b" token with ast := ⟨#[.const 0, .add 0 0], [1]⟩ }, [], 0⟩
        ⟨1, []⟩ [] ∧
      ¬Program.Admits ⟨{ busTable "b" token with ast := ⟨#[.add 1 1, .const 0], [0]⟩ }, [], 0⟩
        ⟨1, []⟩ [] := by
  decide +kernel

theorem refuses_expander_storage_mismatch :
    let expanded (s : ColumnType) : Table :=
      { busTable "b" token with expander := some ⟨[⟨0, .passThrough 1 s, false⟩]⟩ }
    Program.Admits ⟨expanded .b8, [], 0⟩ ⟨1, []⟩ [] ∧
      ¬Program.Admits ⟨expanded .b16, [], 0⟩ ⟨1, []⟩ [] := by
  decide +kernel

theorem refuses_dense_of_wrong_length :
    Program.Admits ⟨{ busTable "b" token with fixed := [⟨0, .dense [0, 0]⟩] }, [], 0⟩ ⟨1, []⟩ [] ∧
      ¬Program.Admits ⟨{ busTable "b" token with fixed := [⟨0, .dense [0, 0, 0]⟩] }, [], 0⟩
        ⟨1, []⟩ [] := by
  decide +kernel

theorem refuses_column_pinned_twice :
    ¬Program.Admits
      ⟨{ busTable "b" token with fixed := [⟨0, .dense [0, 0]⟩, ⟨0, .dense [0, 0]⟩] }, [], 0⟩
      ⟨1, []⟩ [] := by
  decide +kernel

theorem refuses_unpinned_selector :
    let selected : Table := ⟨[.b8, .bit], [.b8, .bit], none, ⟨#[], []⟩, [], [],
      [("b", { token with selector := some 1 })]⟩
    Program.Admits ⟨{ selected with fixed := [⟨1, .cadence 1 1 0 [1]⟩] }, [], 0⟩ ⟨1, []⟩ [] ∧
      ¬Program.Admits ⟨selected, [], 0⟩ ⟨1, []⟩ [] := by
  decide +kernel

theorem ordered_admits_pinned_selector :
    Program.Admits ⟨busTable "o" request, [counted], 0⟩ ⟨1, [1]⟩ [] := by
  decide +kernel

theorem ordered_refuses_witness_selector :
    ¬Program.Admits ⟨busTable "o" request, [{ counted with fixed := [] }], 0⟩ ⟨1, [1]⟩ [] := by
  decide +kernel

theorem ordered_tiled_chiplet_goes_last :
    Program.Admits ⟨busTable "o" request, [counted, busTable "o" response], 0⟩ ⟨1, [1, 1]⟩ [] ∧
      ¬Program.Admits ⟨busTable "o" request, [busTable "o" response, counted], 0⟩
        ⟨1, [1, 1]⟩ [] := by
  decide +kernel

theorem ordered_refuses_lookup_endpoint :
    ¬Program.Admits ⟨busTable "o" request, [busTable "o" { response with kind := .lookup }], 0⟩
      ⟨1, [1]⟩ [] := by
  decide +kernel

theorem ordered_refuses_receive_selector :
    let selected (recv : Option ℕ) : Table := ⟨[.b8, .bit, .bit], [.b8, .bit, .bit], none,
      ⟨#[], []⟩, [], [⟨1, .cadence 1 1 0 [1]⟩, ⟨2, .cadence 1 1 0 [1]⟩],
      [("o", { request with selector := some 1, recvSelector := recv })]⟩
    Program.Admits ⟨selected none, [busTable "o" response], 0⟩ ⟨1, [1]⟩ [] ∧
      ¬Program.Admits ⟨selected (some 2), [busTable "o" response], 0⟩ ⟨1, [1]⟩ [] := by
  decide +kernel

theorem ordered_refuses_second_rank_slot :
    ¬Program.Admits
      ⟨busTable "o" { request with sources := request.sources ++ [.emitRank .request] },
        [busTable "o" response], 0⟩ ⟨1, [1]⟩ [] := by
  decide +kernel

theorem ordered_refuses_misplaced_rank_slot :
    ¬Program.Admits
      ⟨busTable "o" request, [busTable "o" { response with sources := [.emitRank .response,
        .column 0] }], 0⟩ ⟨1, [1]⟩ [] := by
  decide +kernel

theorem ordered_refuses_unequal_key_width :
    ¬Program.Admits
      ⟨busTable "o" request, [busTable "o" { response with sources := response.sources ++
        [.const 0] }], 0⟩ ⟨1, [1]⟩ [] := by
  decide +kernel

theorem rankSlots_request : request.rankSlots = [(.request, 1)] := by decide

theorem refuses_ranks_past_omega_order {n : ℕ} (hn : omegaOrder ≤ (n + 1) * 2 ^ 32) :
    ¬Program.Admits
      ⟨{ busTable "o" request with buses := List.replicate (n + 1) ("o", request) },
        [busTable "o" response], 0⟩ ⟨32, [1]⟩ [] := by
  intro h
  have hob := h.2.2.2.2
  generalize hT : ({ busTable "o" request with buses := List.replicate (n + 1) ("o", request) } :
    Table) = T at hob
  have hT' : T.buses = List.replicate (n + 1) ("o", request) := by rw [← hT]
  generalize hQ : (⟨busTable "o" response, 1, 1, "o", response⟩ : Placed) = Q
  have hplaced : Program.placed ⟨T, [busTable "o" response], 0⟩ ⟨32, [1]⟩ =
      List.replicate (n + 1) (⟨T, 0, 32, "o", request⟩ : Placed) ++ [Q] := by
    rw [← hQ]
    simp [Program.placed, hT', List.map_replicate, busTable]
  rw [hplaced] at hob
  have hmem : ((⟨T, 0, 32, "o", request⟩ : Placed), n) ∈
      (List.replicate (n + 1) (⟨T, 0, 32, "o", request⟩ : Placed) ++ [Q]).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_append_left (by simp)]
    simp
  have hat := (List.forall_iff_forall_mem.mp hob) _ hmem (by simp [rankSlots_request])
  simp only [OrderedAt, rankSlots_request, OrderedEndpoint] at hat
  have hside : request.rankSide = some .request := by simp [BusSpec.rankSide, rankSlots_request]
  have hemits : (⟨T, 0, 32, "o", request⟩ : Placed).emits = 2 ^ 32 := by
    simp [Placed.emits, Placed.selectorShape, emitRows, request]
  have hsum : rankBase (List.replicate (n + 1) (⟨T, 0, 32, "o", request⟩ : Placed) ++ [Q]) (n + 1)
      "o" .request = (n + 1) * 2 ^ 32 := by
    rw [rankBase, List.take_append_of_le_length (by simp), List.take_replicate, min_self,
      List.filter_replicate]
    simp [hside, hemits]
  have hbase := hat.2.2.2.2.2
  rw [hsum] at hbase
  omega

theorem ordered_refuses_rank_past_omega :
    ¬Program.Admits
      ⟨{ busTable "o" request with buses := List.replicate 15665 ("o", request) },
        [busTable "o" response], 0⟩ ⟨32, [1]⟩ [] :=
  refuses_ranks_past_omega_order (n := 15664) (by decide)

end Hekate.Tests
