-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateGadgets.Modmul.Chiplet

/-!
# The layout of the table

The roots name virtual columns, which the table reads through its expander,
and the proofs need the committed cell behind each of them. The lemmas
below follow the circuit's entries through `Preimage.compile` and prove that
every column `Decl.declare` and the plan declare reads the bit, word or flag
its record names, and that the layout gives each committed column its type.
-/

@[expose] public section

namespace HekateGadgets.Modmul

open Hekate

/-! ## Compiled entries -/

/-- The physical columns the fresh entries of `es` take, as `Preimage.compile` places them. -/
def freshCount : List Preimage.Entry → ℕ
  | [] => 0
  | .expandBits c _ :: es => c + freshCount es
  | .passThrough c _ :: es => c + freshCount es
  | .controlBits c :: es => c + freshCount es
  | .reusePassThrough _ _ _ :: es => freshCount es
  | .reuseExpandBits _ _ _ :: es => freshCount es

theorem freshCount_append (es es' : List Preimage.Entry) :
    freshCount (es ++ es') = freshCount es + freshCount es' := by
  induction es with
  | nil => simp [freshCount]
  | cons e es ih => cases e <;> simp [freshCount, ih, Nat.add_assoc]

theorem compile_append (p : ℕ) (es es' : List Preimage.Entry) :
    Preimage.compile p (es ++ es') =
      Preimage.compile p es ++ Preimage.compile (p + freshCount es) es' := by
  induction es generalizing p with
  | nil => simp [freshCount, Preimage.compile]
  | cons e es ih => cases e <;> simp [Preimage.compile, freshCount, ih, Nat.add_assoc]

/-- What column `p` of type `ty` reads when declared whole, its only bit if `ty` is `Bit`. -/
def wholeSource : ColumnType → ℕ → Source
  | .bit, p => .bit p 0
  | _, p => .whole p

theorem sources_run (p : ℕ) (ty : ColumnType) (n : ℕ) :
    (Preimage.compile p (Circ.run (some (ty, n)))).flatMap ExpansionEntry.sources =
      (List.range n).map fun i => wholeSource ty (p + i) := by
  cases ty <;> simp [Circ.run, Preimage.compile, ExpansionEntry.sources, wholeSource]

theorem freshCount_run (ty : ColumnType) (n : ℕ) : freshCount (Circ.run (some (ty, n))) = n := by
  cases ty <;> simp [Circ.run, freshCount]

theorem flatMap_range_getElem? {α : Type*} (f : ℕ → ℕ → α) (w : ℕ) :
    ∀ (n i : ℕ), i < w * n →
      ((List.range n).flatMap fun a => (List.range w).map (f a))[i]? = some (f (i / w) (i % w))
  | 0, i, h => by simp at h
  | n + 1, i, h => by
    have h' : i < w * n + w := by rwa [Nat.mul_succ] at h
    have hlen : ((List.range n).flatMap fun a => (List.range w).map (f a)).length = w * n := by
      simp [List.length_flatMap, List.sum_replicate, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge i (w * n) with hi | hi
    · rw [List.getElem?_append_left (by rw [hlen]; exact hi), flatMap_range_getElem? f w n i hi]
    · have hq : i / w = n := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact hi)
        (by rw [Nat.mul_comm]; exact h)
      have hr : i % w = i - w * n := by rw [Nat.mod_eq_sub_mul_div, hq]
      rw [List.getElem?_append_right (by rw [hlen]; exact hi), hlen, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.getElem?_map, List.getElem?_range (by omega), hq,
        hr]
      rfl

theorem getElem?_of_prefix {α : Type*} {l l' : List α} (h : l <+: l') {i : ℕ} {x : α}
    (hx : l[i]? = some x) : l'[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
  exact hx

/-! ## The circuit's sources -/

namespace Circ

/-- The virtual columns of the circuit's expander, the sources `table` reads its cells from. -/
def sources (c : Circ) : List Source :=
  (Preimage.compile 0 c.flush.entries).flatMap ExpansionEntry.sources

/-- The entries tile the physical columns, and the sources number the virtual ones. -/
def Sound (c : Circ) : Prop :=
  freshCount c.flush.entries = c.physical.length ∧ c.sources.length = c.numVirtual

theorem flush_entries (c : Circ) : c.flush.entries = c.entries ++ run c.pending := rfl

theorem sound_empty : Sound ⟨[], 0, none, []⟩ := by
  simp [Sound, sources, flush, run, freshCount, Preimage.compile]

theorem sources_columns {c : Circ} (hc : c.Sound) (count : ℕ) (ty : ColumnType) :
    (c.columns count ty).2.sources =
      c.sources ++ (List.range count).map fun i => wholeSource ty (c.physical.length + i) := by
  obtain ⟨phys, nv, pending, entries⟩ := c
  obtain ⟨hfresh, -⟩ := hc
  rw [flush_entries] at hfresh
  rcases pending with _ | ⟨t, n⟩
  · rw [show run none = [] from rfl, List.append_nil] at hfresh
    show (Preimage.compile 0 (entries ++ run (some (ty, count)))).flatMap _ =
      (Preimage.compile 0 (entries ++ run none)).flatMap _ ++ _
    rw [show run none = [] from rfl, List.append_nil, compile_append, List.flatMap_append,
      Nat.zero_add, sources_run, hfresh]
  · rw [freshCount_append, freshCount_run] at hfresh
    by_cases ht : t = ty
    · subst ht
      have hnew : (Circ.columns count t ⟨phys, nv, some (t, n), entries⟩).2.flush.entries =
          entries ++ run (some (t, n + count)) := by
        simp [columns, flush_entries]
      rw [sources, hnew, sources, flush_entries, compile_append, compile_append,
        List.flatMap_append, List.flatMap_append, Nat.zero_add, sources_run, sources_run,
        List.append_assoc, List.range_add, List.map_append, List.map_map]
      congr 2
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply] at hfresh ⊢
      congr 1
      omega
    · have hnew : (Circ.columns count ty ⟨phys, nv, some (t, n), entries⟩).2.flush.entries =
          (entries ++ run (some (t, n))) ++ run (some (ty, count)) := by
        simp [columns, flush_entries, ht]
      rw [sources, hnew, sources, flush_entries, compile_append (es := entries ++ _),
        List.flatMap_append, Nat.zero_add, sources_run, freshCount_append, freshCount_run,
        hfresh]

theorem physical_columns (c : Circ) (count : ℕ) (ty : ColumnType) :
    (c.columns count ty).2.physical = c.physical ++ List.replicate count ty := by
  obtain ⟨phys, nv, pending, entries⟩ := c
  rcases pending with _ | ⟨t, n⟩
  · rfl
  · by_cases ht : t = ty <;> simp [columns, ht]

theorem numVirtual_columns (c : Circ) (count : ℕ) (ty : ColumnType) :
    (c.columns count ty).2.numVirtual = c.numVirtual + count := by
  obtain ⟨phys, nv, pending, entries⟩ := c
  rcases pending with _ | ⟨t, n⟩
  · rfl
  · by_cases ht : t = ty <;> simp [columns, ht]

theorem fst_columns (c : Circ) (count : ℕ) (ty : ColumnType) :
    (c.columns count ty).1 = c.numVirtual := rfl

theorem sound_columns {c : Circ} (hc : c.Sound) (count : ℕ) (ty : ColumnType) :
    (c.columns count ty).2.Sound := by
  refine ⟨?_, ?_⟩
  · obtain ⟨phys, nv, pending, entries⟩ := c
    obtain ⟨hfresh, -⟩ := hc
    rw [flush_entries] at hfresh
    rw [physical_columns, List.length_append, List.length_replicate, ← hfresh]
    rcases pending with _ | ⟨t, n⟩
    · simp [columns, flush_entries, freshCount_append, freshCount_run,
        show run none = [] from rfl]
    · by_cases ht : t = ty
      · subst ht
        simp only [columns, flush_entries, ite_true, freshCount_append, freshCount_run]
        omega
      · simp only [columns, flush_entries, ht, ite_false, freshCount_append, freshCount_run]
  · rw [sources_columns hc, List.length_append, List.length_map, List.length_range, hc.2,
      numVirtual_columns]

theorem flush_expandBits (c : Circ) (count : ℕ) (storage : ColumnType) :
    (c.expandBits count storage).2.flush.entries =
      c.flush.entries ++ [.expandBits count storage] := by
  simp only [expandBits, flush, show run none = ([] : List Preimage.Entry) from rfl,
    List.append_nil]

theorem flush_reusePassThrough (c : Circ) (start count : ℕ) (storage : ColumnType) :
    (c.reusePassThrough start count storage).2.flush.entries =
      c.flush.entries ++ [.reusePassThrough start count storage] := by
  simp only [reusePassThrough, flush, show run none = ([] : List Preimage.Entry) from rfl,
    List.append_nil]

theorem sources_expandBits {c : Circ} (hc : c.Sound) (count : ℕ) (storage : ColumnType) :
    (c.expandBits count storage).2.sources = c.sources ++
      (List.range count).flatMap fun i =>
        (List.range storage.width).map fun k => .bit (c.physical.length + i) k := by
  simp only [sources]
  rw [flush_expandBits, compile_append, List.flatMap_append, Nat.zero_add, hc.1]
  simp [Preimage.compile, ExpansionEntry.sources]

theorem physical_expandBits (c : Circ) (count : ℕ) (storage : ColumnType) :
    (c.expandBits count storage).2.physical = c.physical ++ List.replicate count storage := rfl

theorem fst_expandBits (c : Circ) (count : ℕ) (storage : ColumnType) :
    (c.expandBits count storage).1 = (c.physical.length, c.numVirtual) := rfl

theorem sound_expandBits {c : Circ} (hc : c.Sound) (count : ℕ) (storage : ColumnType) :
    (c.expandBits count storage).2.Sound := by
  refine ⟨?_, ?_⟩
  · rw [flush_expandBits, freshCount_append, hc.1, physical_expandBits]
    simp [freshCount]
  · rw [sources_expandBits hc, List.length_append, hc.2, List.length_flatMap]
    simp [List.sum_replicate, expandBits, flush]

theorem sources_reusePassThrough (c : Circ) (start count : ℕ) (storage : ColumnType) :
    (c.reusePassThrough start count storage).2.sources =
      c.sources ++ (List.range count).map fun j => .whole (start + j) := by
  simp only [sources]
  rw [flush_reusePassThrough, compile_append, List.flatMap_append]
  simp [Preimage.compile, ExpansionEntry.sources]

theorem physical_reusePassThrough (c : Circ) (start count : ℕ) (storage : ColumnType) :
    (c.reusePassThrough start count storage).2.physical = c.physical := rfl

theorem fst_reusePassThrough (c : Circ) (start count : ℕ) (storage : ColumnType) :
    (c.reusePassThrough start count storage).1 = c.numVirtual := rfl

theorem sound_reusePassThrough {c : Circ} (hc : c.Sound) (start count : ℕ)
    (storage : ColumnType) : (c.reusePassThrough start count storage).2.Sound := by
  refine ⟨?_, ?_⟩
  · rw [flush_reusePassThrough, freshCount_append, hc.1, physical_reusePassThrough]
    simp [freshCount]
  · rw [sources_reusePassThrough, List.length_append, hc.2, List.length_map,
      List.length_range]
    rfl

/-- `c'` follows from `c` by columns declared after it, the only kind the plan declares. -/
inductive Grows : Circ → Circ → Prop
  | refl (c : Circ) : Grows c c
  | step {c c' : Circ} (count : ℕ) (ty : ColumnType) : Grows c c' →
      Grows c (c'.columns count ty).2

theorem Grows.trans {a b c : Circ} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c := by
  induction h₂ with
  | refl => exact h₁
  | step count ty _ ih => exact .step count ty ih

theorem Grows.columns {c c' : Circ} (h : Grows c c') (count : ℕ) (ty : ColumnType) :
    Grows c (c'.columns count ty).2 :=
  .step count ty h

theorem Grows.sound {c c' : Circ} (h : Grows c c') (hc : c.Sound) :
    c'.Sound ∧ c.sources <+: c'.sources ∧ c.physical <+: c'.physical := by
  induction h with
  | refl => exact ⟨hc, List.prefix_refl _, List.prefix_refl _⟩
  | step count ty _ ih =>
    obtain ⟨hs, hsrc, hphys⟩ := ih
    refine ⟨sound_columns hs count ty, ?_, ?_⟩
    · rw [sources_columns hs]
      exact hsrc.trans (List.prefix_append _ _)
    · rw [physical_columns]
      exact hphys.trans (List.prefix_append _ _)

end Circ

/-! ## Declared columns -/

/-- Each bit of the words reads its bit of the committed word, each word reads
its committed word whole, and the layout gives each committed word the type `B32`. -/
def Words.At (w : Words) (srcs : List Source) (phys : List ColumnType) : Prop :=
  (∀ i, i < 32 * w.count → srcs[w.bit i]? = some (.bit (w.phys + i / 32) (i % 32))) ∧
    ∀ j, j < w.count → srcs[w.whole + j]? = some (.whole (w.phys + j)) ∧
      phys[w.phys + j]? = some .b32

/-- Each word reads its committed word whole, which the layout gives the type `B32`. -/
def Plain.At (p : Plain) (srcs : List Source) (phys : List ColumnType) : Prop :=
  ∀ j, j < p.count → srcs[p.whole + j]? = some (.whole (p.phys + j)) ∧
    phys[p.phys + j]? = some .b32

/-- The register's head and rest read their committed words. -/
def Shift.At (s : Shift) (srcs : List Source) (phys : List ColumnType) : Prop :=
  s.head.At srcs phys ∧ s.tail.At srcs phys

/-- The flag reads the one bit of its committed `Bit` column. -/
def Flag.At (f : Flag) (srcs : List Source) (phys : List ColumnType) : Prop :=
  srcs[f.col]? = some (.bit f.phys 0) ∧ phys[f.phys]? = some .bit

theorem Words.At.mono {w : Words} {srcs srcs' : List Source} {phys phys' : List ColumnType}
    (h : w.At srcs phys) (hs : srcs <+: srcs') (hp : phys <+: phys') : w.At srcs' phys' :=
  ⟨fun i hi => getElem?_of_prefix hs (h.1 i hi), fun j hj =>
    ⟨getElem?_of_prefix hs (h.2 j hj).1, getElem?_of_prefix hp (h.2 j hj).2⟩⟩

theorem Plain.At.mono {p : Plain} {srcs srcs' : List Source} {phys phys' : List ColumnType}
    (h : p.At srcs phys) (hs : srcs <+: srcs') (hp : phys <+: phys') : p.At srcs' phys' :=
  fun j hj => ⟨getElem?_of_prefix hs (h j hj).1, getElem?_of_prefix hp (h j hj).2⟩

theorem Shift.At.mono {s : Shift} {srcs srcs' : List Source} {phys phys' : List ColumnType}
    (h : s.At srcs phys) (hs : srcs <+: srcs') (hp : phys <+: phys') : s.At srcs' phys' :=
  ⟨h.1.mono hs hp, h.2.mono hs hp⟩

theorem Flag.At.mono {f : Flag} {srcs srcs' : List Source} {phys phys' : List ColumnType}
    (h : f.At srcs phys) (hs : srcs <+: srcs') (hp : phys <+: phys') : f.At srcs' phys' :=
  ⟨getElem?_of_prefix hs h.1, getElem?_of_prefix hp h.2⟩

namespace Decl

theorem words_spec {c : Circ} (hc : c.Sound) (count : ℕ) :
    (words count c).2.Sound ∧ (words count c).1.count = count ∧
      c.sources <+: (words count c).2.sources ∧ c.physical <+: (words count c).2.physical ∧
      (words count c).1.At (words count c).2.sources (words count c).2.physical := by
  have he := Circ.sound_expandBits hc count .b32
  have hsrc₁ := Circ.sources_expandBits hc count .b32
  have hsrc₂ := Circ.sources_reusePassThrough (c.expandBits count .b32).2 c.physical.length
    count .b32
  have hlen := hc.2
  simp only [words, Circ.fst_expandBits, Circ.fst_reusePassThrough]
  refine ⟨Circ.sound_reusePassThrough he _ _ _, trivial, ?_, ?_, ?_⟩
  · rw [hsrc₂, hsrc₁, List.append_assoc]
    exact List.prefix_append _ _
  · rw [Circ.physical_reusePassThrough, Circ.physical_expandBits]
    exact List.prefix_append _ _
  · refine ⟨fun i hi => ?_, fun j hj => ⟨?_, ?_⟩⟩ <;> dsimp only at *
    · simp only [Words.bit]
      rw [hsrc₂, hsrc₁, List.append_assoc, List.getElem?_append_right (by omega),
        hlen, Nat.add_sub_cancel_left, List.getElem?_append_left
          (by simp [List.length_flatMap, List.sum_replicate, ColumnType.width]; omega)]
      exact flatMap_range_getElem? (fun a k => Source.bit (c.physical.length + a) k) 32 count i
        (by omega)
    · rw [hsrc₂, List.getElem?_append_right (by rw [he.2]; omega), he.2,
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hj]
      rfl
    · rw [Circ.physical_reusePassThrough, Circ.physical_expandBits,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_replicate_of_lt hj]

theorem plain_spec {c : Circ} (hc : c.Sound) (count : ℕ) :
    (plain count c).2.Sound ∧ (plain count c).1.count = count ∧
      c.sources <+: (plain count c).2.sources ∧ c.physical <+: (plain count c).2.physical ∧
      (plain count c).1.At (plain count c).2.sources (plain count c).2.physical := by
  have hsrc := Circ.sources_columns hc count .b32
  have hlen := hc.2
  simp only [plain, Circ.fst_columns]
  refine ⟨Circ.sound_columns hc count .b32, trivial, ?_, ?_, fun j hj => ⟨?_, ?_⟩⟩
  · rw [hsrc]
    exact List.prefix_append _ _
  · rw [Circ.physical_columns]
    exact List.prefix_append _ _
  · dsimp only at *
    rw [hsrc, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_range hj]
    rfl
  · dsimp only at *
    rw [Circ.physical_columns, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_replicate_of_lt hj]

theorem flag_spec {c : Circ} (hc : c.Sound) :
    (flag c).2.Sound ∧ c.sources <+: (flag c).2.sources ∧ c.physical <+: (flag c).2.physical ∧
      (flag c).1.At (flag c).2.sources (flag c).2.physical := by
  have hsrc := Circ.sources_columns hc 1 .bit
  have hlen := hc.2
  simp only [flag, Circ.fst_columns]
  refine ⟨Circ.sound_columns hc 1 .bit, ?_, ?_, ?_, ?_⟩
  · rw [hsrc]
    exact List.prefix_append _ _
  · rw [Circ.physical_columns]
    exact List.prefix_append _ _
  · dsimp only
    rw [hsrc, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  · dsimp only
    rw [Circ.physical_columns, List.getElem?_append_right (by omega), Nat.sub_self]
    rfl

theorem shift_spec {c : Circ} (hc : c.Sound) (words head : ℕ) :
    (shift words head c).2.Sound ∧ (shift words head c).1.head.count = head ∧
      (shift words head c).1.tail.count = words - head ∧
      c.sources <+: (shift words head c).2.sources ∧
      c.physical <+: (shift words head c).2.physical ∧
      (shift words head c).1.At (shift words head c).2.sources (shift words head c).2.physical := by
  obtain ⟨h₁, hn₁, hs₁, hp₁, ha₁⟩ := words_spec hc head
  obtain ⟨h₂, hn₂, hs₂, hp₂, ha₂⟩ := plain_spec h₁ (words - head)
  exact ⟨h₂, hn₁, hn₂, hs₁.trans hs₂, hp₁.trans hp₂, ha₁.mono hs₂ hp₂, ha₂⟩

end Decl

end HekateGadgets.Modmul
