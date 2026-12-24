-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateGadgets.Modmul.Multiplies
public import Hekate.Pairing

/-!
# Answers to modmul requests

Every result host tables take from the modmul bus must be the product the chiplet computed,
since the host goes on to use it. `table_multiplies` proves the product on every key the
table emits, and under `Sat` the root model's `request_answers` hands it to every request
on the bus as `request_multiplies`, R = X·Y on every request to a table that does not
reduce and R = X·Y mod M on every request to one that does, whose M is nonzero.
-/

@[expose] public section

namespace HekateGadgets.Modmul

open Hekate

/-- Under `Sat`, with only tables sharing the fields and root values of `p`'s tables answering its
bus, each request carries R = X·Y when `p` does not reduce and R = X·Y mod M for nonzero M. -/
theorem request_multiplies {π : Program} {h : Heights} {pub : List GF256}
    {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π h pub T) {p : Params}
    (hπ : ∀ q ∈ π.placed h, q.busId = p.busId → q.spec.rankSide = some .response →
      ∃ calls t, table p calls = some t ∧ t.SameRoots q.table)
    (hws : ∀ ws, p.modulus = .fixed ws → ∀ w ∈ ws, w < 2 ^ 32)
    {k : ℕ} {r : Placed} {e : Endpoint} (hr : (π.placed h)[k]? = some r)
    (he : (π.endpoints h T)[k]? = some e) (hbus : r.busId = p.busId)
    (hside : r.spec.rankSide = some .request) {x : ℕ} (hx : x < 2 ^ r.numVars)
    (hemit : x ∈ emitRows r.numVars r.selectorShape) (hmult : e.mult x = 1)
    (hM : p.modulus = .unreduced ∨ keyModulus p (e.key x) ≠ 0) : Answers p (e.key x) := by
  refine request_answers
    (P := fun key => p.modulus = .unreduced ∨ keyModulus p key ≠ 0 → Answers p key) hsat hr he
    hside (fun j q f hq hf hqb hqs y hy hfm hM => ?_) hx hemit hmult hM
  obtain ⟨calls, t, ht, hsame⟩ := hπ q (List.mem_of_getElem? hq) (hqb.trans hbus) hqs
  obtain ⟨q', hq', hfb, hfs, hfV, -, -⟩ := Program.endpoint_fields hf
  rw [hq] at hq'
  cases hq'
  obtain ⟨hmem, hadm, pub', hholds⟩ := Program.placed_holds hsat (List.mem_of_getElem? hq)
  exact table_multiplies ht hsame hws hadm hholds (e := f) (by rw [hfb, hfs]; exact hmem) hfV
    hy hfm hM

end HekateGadgets.Modmul
