-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Sat

/-!
# Requests on ordered buses

Host tables use values that chiplets compute, such as products modulo large moduli, by emitting
keys that hold the operands and the result. Each chiplet's theorem reaches its host's result only
through some response row that carries the same key. Balance counts keys modulo two and lets two
equal requests cancel. On ordered buses, where each key carries its rank, `response_of_request`
proves that this row exists for every request emitted once, and `request_answers` hands every
request emitted once each property that all response rows of the bus give their keys.
-/

@[expose] public section

namespace Hekate

namespace BusSpec

/-- Each rank slot the fold of `rankSlots` records from any start lies in that start,
or names an `EmitRank` slot at its β position past the start's width. -/
theorem mem_foldl_rankSlots
    {f : List (Side × ℕ) × ℕ → BusSource × ℕ → List (Side × ℕ) × ℕ}
    (hrank : ∀ acc side width, f acc (.emitRank side, width) =
      (acc.1 ++ [(side, acc.2)], acc.2 + width))
    (hother : ∀ acc src width, (∀ side, src ≠ .emitRank side) →
      f acc (src, width) = (acc.1, acc.2 + width)) :
    ∀ (srcs : List BusSource) (l : List (Side × ℕ)) (w : ℕ) {side : Side} {pos : ℕ},
      (side, pos) ∈ ((srcs.map fun src => (src, src.slots.length)).foldl f (l, w)).1 →
        (side, pos) ∈ l ∨
          (w ≤ pos ∧ (srcs.flatMap BusSource.slots)[pos - w]? = some .emitRank)
  | [], _, _, _, _, h => Or.inl h
  | src :: rest, l, w, side, pos, h => by
    simp only [List.map_cons, List.foldl_cons] at h
    have happ : ∀ i, src.slots.length ≤ i →
        ((src :: rest).flatMap BusSource.slots)[i]? =
          (rest.flatMap BusSource.slots)[i - src.slots.length]? := by
      intro i hi
      rw [List.flatMap_cons, List.getElem?_append_right hi]
    by_cases hs : ∃ s, src = .emitRank s
    · obtain ⟨s, rfl⟩ := hs
      rw [hrank] at h
      rcases mem_foldl_rankSlots hrank hother rest _ _ h with h | ⟨hle, hget⟩
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 h)
          exact Or.inr ⟨le_refl _, by simp [BusSource.slots]⟩
      · simp only [BusSource.slots, List.length_singleton] at hle hget happ
        refine Or.inr ⟨by omega, ?_⟩
        rw [happ _ (by omega), Nat.sub_sub]
        exact hget
    · rw [hother _ _ _ (fun s hsrc => hs ⟨s, hsrc⟩)] at h
      rcases mem_foldl_rankSlots hrank hother rest _ _ h with h | ⟨hle, hget⟩
      · exact Or.inl h
      · refine Or.inr ⟨by omega, ?_⟩
        rw [happ _ (by omega), Nat.sub_sub]
        exact hget

/-- A rank slot's β position is the index of an `EmitRank` slot among the key's slots. -/
theorem slots_getElem?_of_mem_rankSlots {s : BusSpec} {side : Side} {pos : ℕ}
    (h : (side, pos) ∈ s.rankSlots) : s.slots[pos]? = some .emitRank := by
  unfold rankSlots at h
  have key := mem_foldl_rankSlots ?hrank ?hother s.sources [] 0 h
  case hrank => intro _ _ _; rfl
  case hother =>
    intro _ src _ hsrc
    cases src <;> first | rfl | exact absurd rfl (hsrc _)
  rcases key with h | ⟨-, h⟩
  · simp at h
  · simpa [BusSpec.slots] using h

theorem rankSlots_of_rankSide {s : BusSpec} {side : Side} (h : s.rankSide = some side) :
    ∃ pos, s.rankSlots = [(side, pos)] := by
  unfold rankSide at h
  split at h
  · rename_i side' pos heq
    exact ⟨pos, by rw [heq, Option.some.inj h]⟩
  · cases h

theorem rankSide_of_rankSlots {s : BusSpec} {side : Side} {pos : ℕ}
    (h : s.rankSlots = [(side, pos)]) : s.rankSide = some side := by
  unfold rankSide
  rw [h]

end BusSpec

/-- An endpoint's key holds its rank clock at the β position of its rank slot. -/
theorem Endpoint.key_getElem?_of_mem_rankSlots {e : Endpoint} {side : Side} {pos : ℕ}
    (h : (side, pos) ∈ e.spec.rankSlots) (x : ℕ) : (e.key x)[pos]? = some (e.clock x) := by
  rw [Endpoint.key, List.getElem?_map, BusSpec.slots_getElem?_of_mem_rankSlots h]
  rfl

theorem rankBase_succ (ps : List Placed) {j : ℕ} (hj : j < ps.length) (busId : String)
    (side : Side) :
    rankBase ps (j + 1) busId side = rankBase ps j busId side +
      if ps[j].busId = busId ∧ ps[j].spec.rankSide = some side then ps[j].emits else 0 := by
  unfold rankBase
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append,
    List.map_append, List.sum_append]
  congr 1
  by_cases hon : ps[j].busId = busId ∧ ps[j].spec.rankSide = some side
  · rw [ite_eq_left hon, List.filter_cons_of_pos (by simpa using hon)]
    simp
  · rw [ite_eq_right hon, List.filter_cons_of_neg (by simpa using hon)]
    simp

theorem rankBase_le_succ (ps : List Placed) (j : ℕ) (busId : String) (side : Side) :
    rankBase ps j busId side ≤ rankBase ps (j + 1) busId side := by
  rcases Nat.lt_or_ge j ps.length with hj | hj
  · rw [rankBase_succ ps hj]
    exact Nat.le_add_right _ _
  · unfold rankBase
    rw [List.take_of_length_le hj, List.take_of_length_le (by omega)]

theorem rankBase_mono (ps : List Placed) {j k : ℕ} (hjk : j ≤ k) (busId : String)
    (side : Side) : rankBase ps j busId side ≤ rankBase ps k busId side := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih => exact ih.trans (rankBase_le_succ ps k busId side)

theorem rankClock_of_mem {base numVars : ℕ} {selector : Option FixedShape} {x : ℕ}
    (hx : x ∈ emitRows numVars selector) :
    ∃ i, i < (emitRows numVars selector).length ∧
      (emitRows numVars selector).idxOf? x = some i ∧
      rankClock base numVars selector x = (omega ^ (base + i)).toGF256 := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 hx)
  obtain ⟨hlt, -, -⟩ := List.idxOf?_eq_some_iff.1 hi
  refine ⟨i, hlt, hi, ?_⟩
  unfold rankClock
  rw [hi]

theorem rankClock_of_not_mem {base numVars : ℕ} {selector : Option FixedShape} {x : ℕ}
    (hx : x ∉ emitRows numVars selector) : rankClock base numVars selector x = 0 := by
  unfold rankClock
  rw [List.idxOf?_eq_none_iff.2 hx]

theorem omega_pow_toGF256_ne_zero (n : ℕ) : (omega ^ n).toGF256 ≠ 0 := by
  have hzero : (0 : GF128).toGF256 = 0 :=
    Coords.toNat_injective (by rw [GF128.toNat_toGF256, Coords.toNat_zero, Coords.toNat_zero])
  have homega : omega ≠ 0 := by
    intro h0
    have := omega_pow_order
    rw [h0, zero_pow (by norm_num [omegaOrder])] at this
    exact zero_ne_one this
  intro h
  exact pow_ne_zero n homega (GF128.toGF256_injective (h.trans hzero.symm))

namespace Program

variable {π : Program} {h : Heights} {T : ℕ → ℕ → ℕ → GF256}

/-- Endpoint `j` takes its bus, spec, trace and height from placed endpoint `j`,
and its rank clock from the emits of the endpoints before it on its bus and side. -/
theorem endpoint_fields {j : ℕ} {e : Endpoint} (he : (π.endpoints h T)[j]? = some e) :
    ∃ p, (π.placed h)[j]? = some p ∧ e.busId = p.busId ∧ e.spec = p.spec ∧
      e.V = p.table.virtualTrace (T p.index) ∧ e.numVars = p.numVars ∧
      ∀ side, p.spec.rankSide = some side →
        e.clock = rankClock (rankBase (π.placed h) j p.busId side) p.numVars p.selectorShape := by
  unfold endpoints at he
  rw [List.getElem?_map, List.getElem?_zipIdx] at he
  cases hp : (π.placed h)[j]? with
  | none => rw [hp] at he; cases he
  | some p =>
    rw [hp] at he
    simp only [Option.map_some, Option.some.injEq, Nat.zero_add] at he
    subst he
    refine ⟨p, rfl, rfl, rfl, rfl, rfl, fun side hside => ?_⟩
    simp only [hside]

/-- Under `Sat`, each placed endpoint's table carries its bus, admits its height and holds there. -/
theorem placed_holds {pub : List GF256} (hsat : Sat π h pub T) {q : Placed}
    (hq : q ∈ π.placed h) :
    (q.busId, q.spec) ∈ q.table.buses ∧ q.table.Admits q.numVars ∧
      ∃ pub', q.table.Holds (T q.index) q.numVars pub' := by
  obtain ⟨⟨hadm, -, hmain, hchip, -⟩, hhmain, hhchip, -, -⟩ := hsat
  unfold placed at hq
  simp only [List.mem_flatMap, List.mem_map] at hq
  obtain ⟨⟨⟨t, n⟩, i⟩, hmem, ⟨busId, spec⟩, hbus, rfl⟩ := hq
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some] at hmem
  obtain ⟨ht, hn⟩ := hmem
  refine ⟨hbus, ?_⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hn
    subst ht hn
    exact ⟨hmain, pub, hhmain⟩
  | succ i =>
    simp only [List.getElem?_cons_succ] at ht hn
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ht
    have hgetD : h.chiplets.getD i 0 = n := by rw [List.getD_eq_getElem?_getD, hn]; rfl
    exact ⟨hgetD ▸ (hchip i hi).1, [], hgetD ▸ hhchip i hi⟩

end Program

section Ordered

variable {π : Program} {h : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256}

/-- When one endpoint of a bus carries a rank slot, `Sat` gives every endpoint
of the bus exactly one and the conditions on it that `rank_clocks` checks. -/
theorem ordered_on_bus (hsat : Sat π h pub T) {k : ℕ} {p : Placed}
    (hp : (π.placed h)[k]? = some p) (hrank : p.spec.rankSlots ≠ []) {j : ℕ} {q : Placed}
    (hq : (π.placed h)[j]? = some q) (hbus : q.busId = p.busId) :
    ∃ side pos, q.spec.rankSlots = [(side, pos)] ∧
      OrderedEndpoint (π.placed h) q j side pos := by
  have hall := List.forall_iff_forall_mem.1 hsat.1.2.2.2.2 (q, j)
    (List.mem_zipIdx_iff_getElem?.2 hq)
  have hat : OrderedAt (π.placed h) q j := hall (List.any_eq_true.2
    ⟨p, List.mem_of_getElem? hp, by simp [hbus, hrank]⟩)
  unfold OrderedAt at hat
  split at hat
  · rename_i side pos hs
    exact ⟨side, pos, hs, hat⟩
  · exact hat.elim

/-- On an ordered bus, the key an endpoint emits on one of its emit
rows is held by no other row of an endpoint on the same side. -/
theorem ordered_key_unique (hsat : Sat π h pub T) {k : ℕ} {p : Placed} {e : Endpoint}
    (hp : (π.placed h)[k]? = some p) (he : (π.endpoints h T)[k]? = some e) {side : Side}
    (hside : p.spec.rankSide = some side) {x : ℕ}
    (hemit : x ∈ emitRows p.numVars p.selectorShape) {j : ℕ} {q : Placed} {f : Endpoint}
    (hq : (π.placed h)[j]? = some q) (hf : (π.endpoints h T)[j]? = some f)
    (hbus : q.busId = p.busId) (hqside : q.spec.rankSide = some side) {y : ℕ}
    (hkey : f.key y = e.key x) : j = k ∧ y = x := by
  obtain ⟨pos, hpos⟩ := BusSpec.rankSlots_of_rankSide hside
  have hrank : p.spec.rankSlots ≠ [] := by simp [hpos]
  obtain ⟨sp, posp, hposp, hord⟩ := ordered_on_bus hsat hp hrank hp rfl
  rw [hpos] at hposp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj hposp).1
  obtain ⟨sq, posq, hposq, hordq⟩ := ordered_on_bus hsat hp hrank hq hbus
  have hsq : sq = side := by
    have := BusSpec.rankSide_of_rankSlots hposq
    rw [hqside] at this
    exact (Option.some.inj this).symm
  subst sq
  have hsame : posq = pos := by
    have := (List.forall_iff_forall_mem.1 hord.1) q (List.mem_of_getElem? hq) hbus
    rw [hposq] at this
    simpa using this.1
  subst hsame
  obtain ⟨p', hp', -, hes, -, hen, hec⟩ := Program.endpoint_fields he
  rw [hp] at hp'
  cases hp'
  obtain ⟨q', hq', -, hfs, -, hfn, hfc⟩ := Program.endpoint_fields hf
  rw [hq] at hq'
  cases hq'
  have hke := Endpoint.key_getElem?_of_mem_rankSlots (e := e) (side := side) (pos := posq)
    (by rw [hes, hpos]; exact List.mem_singleton_self _) x
  have hkf := Endpoint.key_getElem?_of_mem_rankSlots (e := f) (side := side) (pos := posq)
    (by rw [hfs, hposq]; exact List.mem_singleton_self _) y
  rw [hkey, hke] at hkf
  have hclock := Option.some.inj hkf
  rw [hec side hside, hfc side hqside] at hclock
  have hk : k < (π.placed h).length := (List.getElem?_eq_some_iff.1 hp).1
  have hj : j < (π.placed h).length := (List.getElem?_eq_some_iff.1 hq).1
  have hpk : (π.placed h)[k] = p := (List.getElem?_eq_some_iff.1 hp).2
  have hqj : (π.placed h)[j] = q := (List.getElem?_eq_some_iff.1 hq).2
  obtain ⟨i, hi, hix, hex⟩ :=
    rankClock_of_mem (base := rankBase (π.placed h) k p.busId side) hemit
  rw [hex] at hclock
  by_cases hy : y ∈ emitRows q.numVars q.selectorShape
  · obtain ⟨i', hi', hiy, hey⟩ :=
      rankClock_of_mem (base := rankBase (π.placed h) j q.busId side) hy
    rw [hey, hbus] at hclock
    have hsuck := rankBase_succ (π.placed h) hk p.busId side
    rw [ite_eq_left (by rw [hpk]; exact ⟨rfl, hside⟩), hpk] at hsuck
    have hsucj := rankBase_succ (π.placed h) hj p.busId side
    rw [ite_eq_left (by rw [hqj]; exact ⟨hbus, hqside⟩), hqj] at hsucj
    have hbk := hord.2.2.2.2.2
    have hbj := hordq.2.2.2.2.2
    rw [hbus] at hbj
    unfold Placed.emits at hsuck hsucj
    have hexp := omega_pow_injective (by omega) (by omega)
      (GF128.toGF256_injective hclock.symm)
    rcases Nat.lt_trichotomy j k with hjk | rfl | hkj
    · have := rankBase_mono (π.placed h) (show j + 1 ≤ k from hjk) p.busId side
      omega
    · refine ⟨rfl, ?_⟩
      rw [hpk] at hqj
      subst hqj
      have hii : i' = i := by omega
      subst hii
      obtain ⟨_, hgy, _⟩ := List.idxOf?_eq_some_iff.1 hiy
      obtain ⟨_, hgx, _⟩ := List.idxOf?_eq_some_iff.1 hix
      exact hgy.symm.trans hgx
    · have := rankBase_mono (π.placed h) (show k + 1 ≤ j from hkj) p.busId side
      omega
  · rw [rankClock_of_not_mem hy] at hclock
    exact absurd hclock (omega_pow_toGF256_ne_zero _)

theorem sum_map_filter_eq {α M : Type*} [AddCommMonoid M] (l : List α) (P : α → Bool)
    (g : α → M) :
    ((l.filter P).map g).sum = ∑ j ∈ Finset.range l.length,
      (match l[j]? with
        | some a => if P a then g a else 0
        | none => 0) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.filter_append, List.map_append, List.sum_append, ih, List.length_append,
      List.length_singleton, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [List.getElem?_append_left (Finset.mem_range.1 hj)]
    · rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
      cases hP : P a <;> simp [hP]

theorem sum_map_range_eq {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- Under `Sat`, each key that request endpoints of ordered buses emit once on scheduled rows is
also emitted by some response endpoint of the same bus, on some row of nonzero multiplicity. -/
theorem response_of_request (hsat : Sat π h pub T) {k : ℕ} {p : Placed} {e : Endpoint}
    (hp : (π.placed h)[k]? = some p) (he : (π.endpoints h T)[k]? = some e)
    (hside : p.spec.rankSide = some .request) {x : ℕ} (hx : x < 2 ^ p.numVars)
    (hemit : x ∈ emitRows p.numVars p.selectorShape) (hmult : e.mult x = 1) :
    ∃ (j : ℕ) (q : Placed) (f : Endpoint),
      (π.placed h)[j]? = some q ∧ (π.endpoints h T)[j]? = some f ∧
      q.busId = p.busId ∧ q.spec.rankSide = some .response ∧
      ∃ y, y < 2 ^ q.numVars ∧ f.mult y ≠ 0 ∧ f.key y = e.key x := by
  by_contra hno
  obtain ⟨pos, hpos⟩ := BusSpec.rankSlots_of_rankSide hside
  have hrank : p.spec.rankSlots ≠ [] := by simp [hpos]
  obtain ⟨sp, posp, hposp, hord⟩ := ordered_on_bus hsat hp hrank hp rfl
  obtain ⟨p', hp', heb, hes, -, hen, -⟩ := Program.endpoint_fields he
  rw [hp] at hp'
  cases hp'
  have hcount : ∀ {j : ℕ} {f : Endpoint}, (π.endpoints h T)[j]? = some f → j ≠ k →
      f.busId = e.busId → f.count (e.key x) = 0 := by
    intro j f hf hjk hfb
    obtain ⟨q, hq, hqb, -, -, hqn, -⟩ := Program.endpoint_fields hf
    obtain ⟨sq, posq, hposq, -⟩ := ordered_on_bus hsat hp hrank hq (by rw [← hqb, hfb, heb])
    have hqside := BusSpec.rankSide_of_rankSlots hposq
    unfold Endpoint.count
    rw [sum_map_range_eq]
    refine Finset.sum_eq_zero fun y hy => ?_
    split_ifs with hkey
    · cases sq with
      | request =>
        exact absurd (ordered_key_unique hsat hp he hside hemit hq hf
          (by rw [← hqb, hfb, heb]) hqside hkey).1 hjk
      | response =>
        by_contra hm
        exact hno ⟨j, q, f, hq, hf, by rw [← hqb, hfb, heb], hqside, y,
          by rw [← hqn]; exact Finset.mem_range.1 hy, hm, hkey⟩
    · rfl
  have hself : e.count (e.key x) = 1 := by
    unfold Endpoint.count
    rw [sum_map_range_eq, Finset.sum_eq_single x]
    · rw [ite_eq_left rfl, hmult]
    · intro y _ hyx
      refine ite_eq_right fun hkey => ?_
      exact hyx (ordered_key_unique hsat hp he hside hemit hp he rfl hside hkey).2
    · intro hxn
      exact absurd (Finset.mem_range.2 (by rw [hen]; exact hx)) hxn
  have hkind : e.spec.kind = .permutation := by rw [hes]; exact hord.2.1
  have hbal := (List.forall_iff_forall_mem.1 hsat.2.2.2.1) e (List.mem_of_getElem? he) hkind x
    (by rw [hen]; exact hx)
  rw [sum_map_filter_eq, Finset.sum_eq_single k] at hbal
  · rw [he] at hbal
    simp only [heb, hkind, and_self, decide_true, ite_true, hself] at hbal
    exact one_ne_zero hbal
  · intro j _ hjk
    cases hf : (π.endpoints h T)[j]? with
    | none => rfl
    | some f =>
      simp only
      split_ifs with hP
      · exact hcount hf hjk (of_decide_eq_true hP).1
      · rfl
  · intro hkn
    exact absurd (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 he).1) hkn

/-- Under `Sat`, each key that request endpoints of ordered buses emit once on scheduled rows has
every property that each response row of nonzero multiplicity on the same bus gives its key. -/
theorem request_answers (hsat : Sat π h pub T) {P : List GF256 → Prop} {k : ℕ} {p : Placed}
    {e : Endpoint} (hp : (π.placed h)[k]? = some p) (he : (π.endpoints h T)[k]? = some e)
    (hside : p.spec.rankSide = some .request)
    (hresp : ∀ (j : ℕ) (q : Placed) (f : Endpoint), (π.placed h)[j]? = some q →
      (π.endpoints h T)[j]? = some f →
      q.busId = p.busId → q.spec.rankSide = some .response →
      ∀ y, y < 2 ^ q.numVars → f.mult y ≠ 0 → P (f.key y))
    {x : ℕ} (hx : x < 2 ^ p.numVars) (hemit : x ∈ emitRows p.numVars p.selectorShape)
    (hmult : e.mult x = 1) : P (e.key x) := by
  obtain ⟨j, q, f, hq, hf, hqb, hqs, y, hy, hfm, hkey⟩ :=
    response_of_request hsat hp he hside hx hemit hmult
  rw [← hkey]
  exact hresp j q f hq hf hqb hqs y hy hfm

end Ordered

end Hekate
