-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Soundness
public import Hekate.Transcript.Schedule

/-!
# The order of the challenges

`sat_or_cancel` leaves an accepted proof outside `Sat` only when a bus group fails and its
challenges fall in that group's cancellation set. The random-oracle step of `TRUSTED.md` bounds the
chance of that only for a set fixed before the challenges it constrains are drawn, with nothing the
prover chooses absorbed between them. Every such set, the `Permutation` group's and each `Lookup`
bus's, reads the program's endpoints alone: the program, the heights and the committed traces
(`committed_sat_or_cancel`). The program is the verifier's own. The heights and the roots that bind
the traces are absorbed before γ, the first challenge any set constrains
(`take_committed_prefixOps`), and the bytes absorbed there determine them
(`committed_eq_of_encode`). Each set is therefore fixed by the stream before γ
(`committedEndpoints_eq_of_encode`). Between γ and the last `r_bus` draw the verifier absorbs only
the `Lookup` buses' count, ids and heights (`prefixOps_points`), which it derives from the program
and the committed heights (`lookupHeights_eq_of_encode`).

The traces enter through `traces`, a function of the fixed root and the trace root, which is the
binding `TRUSTED.md` takes on paper. At unique decoding the roots fix one trace. At the Johnson
radius, where `Config::prod` runs, they fix at most ν candidates, each a function of the roots.
Whichever the prover picks after the challenges, an accepted proof gives `Sat` on it or puts the
challenges in the union of the failing candidates' sets (`candidates_sat_or_cancel`), at most ν
times one set's bound (`card_permCandidates_le`, `card_lookupCandidates_le`). The heights and the
roots are read back from the committed operations by their labels, and a schedule that absorbed
one of them after γ would make these theorems false.
-/

@[expose] public section

namespace Hekate

open Transcript

/-- The values of the `u64` operations labelled `l`, in order. -/
def Transcript.u64s (l : List (Fin 256)) : List Op → List ℕ :=
  List.filterMap fun
    | .u64 l' v => if l' = l then some v else none
    | _ => none

/-- The payloads of the message operations labelled `l`, in order. -/
def Transcript.messages (l : List (Fin 256)) : List Op → List (List (Fin 256)) :=
  List.filterMap fun
    | .message l' m => if l' = l then some m else none
    | _ => none

/-- The heights the committed part states: each table's variables, the log of its row count,
which `HekateVerifier::verify_prepared` takes as the trailing zeros of a power of two. -/
def Transcript.Committed.heights (c : Committed) : Heights :=
  ⟨Nat.log2 c.statement.numRows, c.chiplets.map fun ch => Nat.log2 ch.numRows⟩

/-- Program `π`'s endpoints at the heights `c` states, on the traces `c`'s roots commit to. -/
noncomputable def committedEndpoints (π : Program)
    (traces : Option (List (Fin 256)) → List (Fin 256) → ℕ → ℕ → ℕ → GF256) (c : Committed) :
    List Endpoint :=
  π.endpoints c.heights (traces c.fixedRoot c.traceRoot)

/-- The variables of `Lookup` bus `b`'s point, read from the program at the
heights `h` as `lookupVars` reads them from the endpoints on any traces. -/
def Program.lookupVars (π : Program) (h : Heights) (b : String) : ℕ :=
  (((π.placed h).filter fun p => p.busId = b ∧ p.spec.kind = .lookup).map Placed.numVars).foldr
    max 0

/-- The bytes of bus id `s`, which `str::as_bytes` gives in UTF-8. -/
def busBytes (s : String) : List (Fin 256) :=
  s.toUTF8.toList.map UInt8.toFin

/-- The `Lookup` buses `HekateVerifier::draw_lookup_bus_points` absorbs,
each once in its id's byte order with the rows of its tallest table
(`hekate_program::permutation::accumulate_lookup_heights`). -/
def Program.lookupBuses (π : Program) (h : Heights) : List (List (Fin 256) × ℕ) :=
  ((((π.placed h).filter fun p => p.spec.kind = .lookup).map Placed.busId).eraseDups.map
    fun b => (busBytes b, 2 ^ π.lookupVars h b)).mergeSort fun x y => decide (x.1 ≤ y.1)

/-- `Lookup` bus `b` fails on `es`, its fractions at some
position leaving some endpoint's key nonzero weight. -/
def LookupFails (es : List Endpoint) (b : String) : Prop :=
  ∃ e ∈ es, e.busId = b ∧ e.spec.kind = .lookup ∧ ∃ y₀ < 2 ^ e.numVars,
    listWeight (lookupFractions es b y₀) (e.lookupKey y₀) ≠ 0

open Classical Finset in
/-- The union of the `Permutation` sets of the candidate traces `cand i`
whose group fails, the traces the roots fix at the Johnson radius. -/
noncomputable def permCandidates {ν : ℕ} (tag : String → GF256) (π : Program)
    (cand : Fin ν → Option (List (Fin 256)) → List (Fin 256) → ℕ → ℕ → ℕ → GF256)
    (c : Committed) : Finset (GF256 × GF256) :=
  (univ.filter fun i => ¬PermutationBalanced (committedEndpoints π (cand i) c)).biUnion fun i =>
    cancelSet (permFractions tag (committedEndpoints π (cand i) c))

open Classical Finset in
/-- The union of `Lookup` bus `b`'s sets over the candidate
traces `cand i` it fails on, each at the dimension the heights fix. -/
noncomputable def lookupCandidates {ν : ℕ} (π : Program)
    (cand : Fin ν → Option (List (Fin 256)) → List (Fin 256) → ℕ → ℕ → ℕ → GF256)
    (c : Committed) (b : String) :
    Finset ((GF256 × GF256) × (Fin (π.lookupVars c.heights b) → GF256)) :=
  (univ.filter fun i => LookupFails (committedEndpoints π (cand i) c) b).biUnion fun i =>
    weightedCancelSet (π.lookupVars c.heights b)
      (lookupAll (committedEndpoints π (cand i) c) b (π.lookupVars c.heights b))
      (positionSum (committedEndpoints π (cand i) c) b)

namespace Transcript

theorem u64s_pins {l : List (Fin 256)} (width : ℕ) (ps : List Pin)
    (h₁ : ascii "chiplet_bnd_col" ≠ l) (h₂ : ascii "chiplet_bnd_row" ≠ l)
    (h₃ : ascii "chiplet_bnd_kind" ≠ l) (h₄ : ascii "chiplet_bnd_pub" ≠ l) :
    u64s l (ps.flatMap (Pin.ops width)) = [] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨col, row, target⟩
    cases target <;> simpa [Pin.ops, u64s, List.filterMap_append, h₁, h₂, h₃, h₄] using ih

theorem messages_pins (l : List (Fin 256)) (width : ℕ) (ps : List Pin) :
    messages l (ps.flatMap (Pin.ops width)) = [] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨col, row, target⟩
    cases target <;> simpa [Pin.ops, messages, List.filterMap_append] using ih

theorem u64s_chiplet_rows (width : ℕ) (cs : List ChipletHeader) :
    u64s (ascii "chiplet_num_rows") (cs.flatMap (ChipletHeader.ops width)) =
      cs.map ChipletHeader.numRows := by
  induction cs with
  | nil => rfl
  | cons ch cs ih =>
    have hp := u64s_pins (l := ascii "chiplet_num_rows") width ch.pins (by decide) (by decide)
      (by decide) (by decide)
    simp only [u64s] at hp ih
    simp [ChipletHeader.ops, u64s, List.filterMap_append, hp, ih,
      show ascii "chiplet_num_cols" ≠ ascii "chiplet_num_rows" by decide,
      show ascii "chiplet_row_bytes" ≠ ascii "chiplet_num_rows" by decide]

theorem u64s_num_rows_chiplets (width : ℕ) (cs : List ChipletHeader) :
    u64s (ascii "num_rows") (cs.flatMap (ChipletHeader.ops width)) = [] := by
  induction cs with
  | nil => rfl
  | cons ch cs ih =>
    have hp := u64s_pins (l := ascii "num_rows") width ch.pins (by decide) (by decide)
      (by decide) (by decide)
    simp only [u64s] at hp ih
    simp [ChipletHeader.ops, u64s, List.filterMap_append, hp, ih,
      show ascii "chiplet_num_rows" ≠ ascii "num_rows" by decide,
      show ascii "chiplet_num_cols" ≠ ascii "num_rows" by decide,
      show ascii "chiplet_row_bytes" ≠ ascii "num_rows" by decide]

theorem messages_chiplets {l : List (Fin 256)} (width : ℕ) (cs : List ChipletHeader)
    (hl : ascii "chiplet_name" ≠ l) :
    messages l (cs.flatMap (ChipletHeader.ops width)) = [] := by
  induction cs with
  | nil => rfl
  | cons ch cs ih =>
    have hp := messages_pins l width ch.pins
    simp only [messages] at hp ih
    simp [ChipletHeader.ops, messages, List.filterMap_append, hp, ih, hl]

/-- The committed part states the main table's rows once, in `bind_statement`. -/
theorem u64s_num_rows (width : ℕ) (c : Committed) :
    u64s (ascii "num_rows") (c.ops width) = [c.statement.numRows] := by
  have hp := u64s_pins (l := ascii "num_rows") width c.statement.pins (by decide) (by decide)
    (by decide) (by decide)
  have hc := u64s_num_rows_chiplets width c.chiplets
  simp only [u64s] at hp hc
  rcases c with ⟨label, st, chiplets, fixedRoot, traceRoot, padRoot⟩
  cases fixedRoot <;> cases padRoot <;>
    simp (config := { decide := true }) [Committed.ops, Statement.ops, u64s,
      List.filterMap_append, hp, hc]

/-- The committed part states every chiplet's rows, in order, in `absorb_chiplet_headers`. -/
theorem u64s_committed_chiplet_rows (width : ℕ) (c : Committed) :
    u64s (ascii "chiplet_num_rows") (c.ops width) = c.chiplets.map ChipletHeader.numRows := by
  have hp := u64s_pins (l := ascii "chiplet_num_rows") width c.statement.pins (by decide)
    (by decide) (by decide) (by decide)
  have hc := u64s_chiplet_rows width c.chiplets
  simp only [u64s] at hp hc
  rcases c with ⟨label, st, chiplets, fixedRoot, traceRoot, padRoot⟩
  cases fixedRoot <;> cases padRoot <;>
    simp (config := { decide := true }) [Committed.ops, Statement.ops, u64s,
      List.filterMap_append, hp, hc]

/-- The committed part carries its fixed root once when it has one, which under the fixed tree is
when some table has a fixed polynomial (`PreparedProgram::fixed_root`), and never otherwise. -/
theorem messages_fixed_root (width : ℕ) (c : Committed) :
    messages (ascii "fixed_root") (c.ops width) = c.fixedRoot.toList := by
  have hp := messages_pins (ascii "fixed_root") width c.statement.pins
  have hc := messages_chiplets (l := ascii "fixed_root") width c.chiplets (by decide)
  simp only [messages] at hp hc
  rcases c with ⟨label, st, chiplets, fixedRoot, traceRoot, padRoot⟩
  cases fixedRoot <;> cases padRoot <;>
    simp (config := { decide := true }) [Committed.ops, Statement.ops, messages,
      List.filterMap_append, hp, hc]

/-- The committed part carries the trace root once. -/
theorem messages_trace_root (width : ℕ) (c : Committed) :
    messages (ascii "trace_root") (c.ops width) = [c.traceRoot] := by
  have hp := messages_pins (ascii "trace_root") width c.statement.pins
  have hc := messages_chiplets (l := ascii "trace_root") width c.chiplets (by decide)
  simp only [messages] at hp hc
  rcases c with ⟨label, st, chiplets, fixedRoot, traceRoot, padRoot⟩
  cases fixedRoot <;> cases padRoot <;>
    simp (config := { decide := true }) [Committed.ops, Statement.ops, messages,
      List.filterMap_append, hp, hc]

theorem Committed.heights_eq_of_ops {width : ℕ} {c c' : Committed}
    (h : c.ops width = c'.ops width) : c.heights = c'.heights := by
  have hm := congrArg (u64s (ascii "num_rows")) h
  have hc := congrArg (u64s (ascii "chiplet_num_rows")) h
  rw [u64s_num_rows, u64s_num_rows, List.cons.injEq] at hm
  rw [u64s_committed_chiplet_rows, u64s_committed_chiplet_rows] at hc
  simp only [Committed.heights, hm.1, Heights.mk.injEq, true_and]
  have := congrArg (List.map Nat.log2) hc
  simpa [List.map_map, Function.comp_def] using this

theorem Committed.fixedRoot_eq_of_ops {width : ℕ} {c c' : Committed}
    (h : c.ops width = c'.ops width) : c.fixedRoot = c'.fixedRoot := by
  have hr := congrArg (messages (ascii "fixed_root")) h
  rw [messages_fixed_root, messages_fixed_root] at hr
  cases hf : c.fixedRoot <;> cases hf' : c'.fixedRoot <;> simp_all

theorem Committed.traceRoot_eq_of_ops {width : ℕ} {c c' : Committed}
    (h : c.ops width = c'.ops width) : c.traceRoot = c'.traceRoot := by
  have hr := congrArg (messages (ascii "trace_root")) h
  rw [messages_trace_root, messages_trace_root, List.cons.injEq] at hr
  exact hr.1

theorem heightsOps_eq_map (bs : List LookupBus) :
    heightsOps bs = (bs.map fun b => (b.id, b.nMax)).flatMap fun p =>
      [Op.message (ascii "lookup_bus_id") p.1, Op.u64 (ascii "lookup_bus_n_max") p.2] := by
  simp [heightsOps, List.flatMap_map]

end Transcript

/-- Two transcripts of program `π` whose streams agree before γ state the same heights and the
same roots, and give the same endpoints. -/
theorem committedEndpoints_eq_of_encode {π : Program}
    {traces : Option (List (Fin 256)) → List (Fin 256) → ℕ → ℕ → ℕ → GF256} {width : ℕ} {c c' : Committed}
    (hs : (c.ops width).map Op.shape = (c'.ops width).map Op.shape)
    (hv : ∀ o ∈ c.ops width, o.Valid) (hv' : ∀ o ∈ c'.ops width, o.Valid)
    (h : encode (c.ops width) = encode (c'.ops width)) :
    committedEndpoints π traces c = committedEndpoints π traces c' := by
  have hc := committed_eq_of_encode hs hv hv' h
  simp only [committedEndpoints, Committed.heights_eq_of_ops hc, Committed.fixedRoot_eq_of_ops hc,
    Committed.traceRoot_eq_of_ops hc]

/-- The `Lookup` buses' count, ids and heights, absorbed between β and
the first `r_bus` draw, are fixed by the stream before γ once the
verifier derives them from the program and the committed heights. -/
theorem lookupHeights_eq_of_encode {π : Program} {width : ℕ} {c c' : Committed}
    {buses buses' : List LookupBus}
    (hb : buses.map (fun b => (b.id, b.nMax)) = π.lookupBuses c.heights)
    (hb' : buses'.map (fun b => (b.id, b.nMax)) = π.lookupBuses c'.heights)
    (hs : (c.ops width).map Op.shape = (c'.ops width).map Op.shape)
    (hv : ∀ o ∈ c.ops width, o.Valid) (hv' : ∀ o ∈ c'.ops width, o.Valid)
    (h : encode (c.ops width) = encode (c'.ops width)) :
    Op.u64 (ascii "lookup_bus_count") buses.length :: heightsOps buses =
      Op.u64 (ascii "lookup_bus_count") buses'.length :: heightsOps buses' := by
  have hm : buses.map (fun b => (b.id, b.nMax)) = buses'.map fun b => (b.id, b.nMax) := by
    rw [hb, hb', Committed.heights_eq_of_ops (committed_eq_of_encode hs hv hv' h)]
  have hl : buses.length = buses'.length := by simpa using congrArg List.length hm
  rw [hl, heightsOps_eq_map, heightsOps_eq_map, hm]

/-- An accepted proof at the heights its committed part states, on the traces its roots commit to,
certifies `Sat`, or a failing group's challenges lie in a cancellation set the committed part alone
fixes (`committedEndpoints`), of the size the group's statement bounds. -/
theorem committed_sat_or_cancel {π : Program}
    {traces : Option (List (Fin 256)) → List (Fin 256) → ℕ → ℕ → ℕ → GF256} {c : Committed}
    {pub : List GF256} {tag : String → GF256} {γ β : GF256}
    {r : (b : String) → Fin (lookupVars (committedEndpoints π traces c) b) → GF256}
    {permCols : List Column} {lookupCols : String → List Column} {L : ℕ}
    (hacc : Accepted π c.heights pub (traces c.fixedRoot c.traceRoot) tag γ β r permCols
      lookupCols)
    (hL : ∀ e ∈ committedEndpoints π traces c, e.spec.slots.length + 1 ≤ L) :
    Sat π c.heights pub (traces c.fixedRoot c.traceRoot) ∨
      PermCancel tag (committedEndpoints π traces c) γ β L ∨
      LookupCancel (committedEndpoints π traces c) γ β r L :=
  sat_or_cancel hacc hL

/-- The `Permutation` group's cancellation set, which (γ, β) must avoid, is fixed by the stream
before γ. -/
theorem permCancelSet_eq_of_encode {π : Program}
    {traces : Option (List (Fin 256)) → List (Fin 256) → ℕ → ℕ → ℕ → GF256} {width : ℕ} {c c' : Committed}
    (tag : String → GF256)
    (hs : (c.ops width).map Op.shape = (c'.ops width).map Op.shape)
    (hv : ∀ o ∈ c.ops width, o.Valid) (hv' : ∀ o ∈ c'.ops width, o.Valid)
    (h : encode (c.ops width) = encode (c'.ops width)) :
    cancelSet (permFractions tag (committedEndpoints π traces c)) =
      cancelSet (permFractions tag (committedEndpoints π traces c')) := by
  rw [committedEndpoints_eq_of_encode hs hv hv' h]

/-- Each `Lookup` bus's cancellation set, which (γ, β) and the bus's point must avoid, is fixed by
the stream before γ, its point's dimension with it. -/
theorem lookupCancelSet_heq_of_encode {π : Program}
    {traces : Option (List (Fin 256)) → List (Fin 256) → ℕ → ℕ → ℕ → GF256} {width : ℕ} {c c' : Committed} (b : String)
    (hs : (c.ops width).map Op.shape = (c'.ops width).map Op.shape)
    (hv : ∀ o ∈ c.ops width, o.Valid) (hv' : ∀ o ∈ c'.ops width, o.Valid)
    (h : encode (c.ops width) = encode (c'.ops width)) :
    HEq (weightedCancelSet (lookupVars (committedEndpoints π traces c) b)
        (lookupAll (committedEndpoints π traces c) b
          (lookupVars (committedEndpoints π traces c) b))
        (positionSum (committedEndpoints π traces c) b))
      (weightedCancelSet (lookupVars (committedEndpoints π traces c') b)
        (lookupAll (committedEndpoints π traces c') b
          (lookupVars (committedEndpoints π traces c') b))
        (positionSum (committedEndpoints π traces c') b)) := by
  rw [committedEndpoints_eq_of_encode hs hv hv' h]

theorem filter_zipIdx {α β : Type*} (l : List α) (k : ℕ) (q : α → Bool) (g : α → β) :
    ((l.zipIdx k).filter fun x => q x.1).map (fun x => g x.1) = (l.filter q).map g := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => by_cases hq : q a <;> simp [List.zipIdx_cons, hq, ih]

theorem lookupVars_endpoints (π : Program) (h : Heights) (T : ℕ → ℕ → ℕ → GF256) (b : String) :
    lookupVars (π.endpoints h T) b = π.lookupVars h b := by
  simp only [lookupVars, Program.lookupVars, Program.endpoints, List.filter_map, List.map_map,
    Function.comp_def]
  rw [filter_zipIdx (π.placed h) 0 (fun p => decide (p.busId = b ∧ p.spec.kind = .lookup))
    Placed.numVars]

theorem endpoints_frame (π : Program) (h : Heights) (T T' : ℕ → ℕ → ℕ → GF256) :
    (π.endpoints h T).map (fun e => (e.busId, e.spec, e.numVars)) =
      (π.endpoints h T').map fun e => (e.busId, e.spec, e.numVars) := by
  simp [Program.endpoints, List.map_map, Function.comp_def]

theorem exists_frame {es es' : List Endpoint}
    (hf : es.map (fun e => (e.busId, e.spec, e.numVars)) =
      es'.map fun e => (e.busId, e.spec, e.numVars))
    {e' : Endpoint} (he' : e' ∈ es') :
    ∃ e ∈ es, e.busId = e'.busId ∧ e.spec = e'.spec ∧ e.numVars = e'.numVars := by
  have hm : (e'.busId, e'.spec, e'.numVars) ∈ es.map fun e => (e.busId, e.spec, e.numVars) :=
    hf ▸ List.mem_map_of_mem he'
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at heq
  exact ⟨e, he, heq.1, heq.2.1, heq.2.2⟩

theorem tagsSeparate_of_frame {tag : String → GF256} {es es' : List Endpoint}
    (hf : es.map (fun e => (e.busId, e.spec, e.numVars)) =
      es'.map fun e => (e.busId, e.spec, e.numVars))
    (ht : TagsSeparate tag es) : TagsSeparate tag es' := by
  refine ⟨fun e' he' hk => ?_, fun e₁ he₁ e₂ he₂ hk₁ hk₂ htag => ?_⟩
  · obtain ⟨e, he, hb, hs, -⟩ := exists_frame hf he'
    rw [← hb]
    exact ht.1 e he (hs ▸ hk)
  · obtain ⟨d₁, hd₁, hb₁, hs₁, -⟩ := exists_frame hf he₁
    obtain ⟨d₂, hd₂, hb₂, hs₂, -⟩ := exists_frame hf he₂
    rw [← hb₁, ← hb₂] at htag ⊢
    exact ht.2 d₁ hd₁ d₂ hd₂ (hs₁ ▸ hk₁) (hs₂ ▸ hk₂) htag

theorem slots_of_frame {es es' : List Endpoint} {L : ℕ}
    (hf : es.map (fun e => (e.busId, e.spec, e.numVars)) =
      es'.map fun e => (e.busId, e.spec, e.numVars))
    (hL : ∀ e ∈ es, e.spec.slots.length + 1 ≤ L) : ∀ e ∈ es', e.spec.slots.length + 1 ≤ L :=
  fun e' he' => by
    obtain ⟨e, he, -, hs, -⟩ := exists_frame hf he'
    exact hs ▸ hL e he

theorem length_permFractions (tag : String → GF256) (es : List Endpoint) :
    (permFractions tag es).length =
      ((es.filter fun e => e.spec.kind = .permutation).map fun e => 2 ^ e.numVars).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => by_cases hk : e.spec.kind = .permutation <;> simp [permFractions, hk, ih]

theorem length_permFractions_endpoints (tag : String → GF256) (π : Program) (h : Heights)
    (T T' : ℕ → ℕ → ℕ → GF256) :
    (permFractions tag (π.endpoints h T)).length =
      (permFractions tag (π.endpoints h T')).length := by
  simp only [length_permFractions, Program.endpoints, List.filter_map, List.map_map,
    Function.comp_def]

theorem weightedCancelAt_cast {n m : ℕ} (hnm : n = m) (A : ℕ → List (List GF256 × GF256))
    (v : GF256 → GF256 → ℕ → GF256) (x : GF256 × GF256) (p : Fin n → GF256)
    (h : WeightedCancelAt n (A n) v (x, p)) :
    WeightedCancelAt m (A m) v (x, fun j => p (Fin.cast hnm.symm j)) := by
  subst hnm
  exact h

open Finset in
/-- An accepted proof on whichever candidate trace `cand i` the prover
picks after the challenges certifies `Sat` on it, or its challenges lie
in the union of the sets of the candidates that fail. -/
theorem candidates_sat_or_cancel {ν : ℕ} {π : Program}
    {cand : Fin ν → Option (List (Fin 256)) → List (Fin 256) → ℕ → ℕ → ℕ → GF256}
    {c : Committed} (i : Fin ν) {pub : List GF256} {tag : String → GF256} {γ β : GF256}
    {r : (b : String) → Fin (lookupVars (committedEndpoints π (cand i) c) b) → GF256}
    {permCols : List Column} {lookupCols : String → List Column} {L : ℕ}
    (hacc : Accepted π c.heights pub (cand i c.fixedRoot c.traceRoot) tag γ β r permCols
      lookupCols)
    (hL : ∀ e ∈ committedEndpoints π (cand i) c, e.spec.slots.length + 1 ≤ L) :
    Sat π c.heights pub (cand i c.fixedRoot c.traceRoot) ∨ (γ, β) ∈ permCandidates tag π cand c ∨
      ∃ b, ((γ, β), fun j => r b (Fin.cast
          (lookupVars_endpoints π c.heights (cand i c.fixedRoot c.traceRoot) b).symm j)) ∈
        lookupCandidates π cand c b := by
  classical
  rcases committed_sat_or_cancel hacc hL with hs | ⟨hb, hc, -⟩ | ⟨e, he, hk, y₀, hy₀, hw, hc, -⟩
  · exact Or.inl hs
  · refine Or.inr (Or.inl ?_)
    simp only [permCandidates, cancelSet, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨i, hb, hc⟩
  · refine Or.inr (Or.inr ⟨e.busId, ?_⟩)
    simp only [lookupCandidates, weightedCancelSet, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨i, ⟨e, he, rfl, hk, y₀, hy₀, hw⟩, weightedCancelAt_cast
      (lookupVars_endpoints π c.heights (cand i c.fixedRoot c.traceRoot) e.busId)
      (lookupAll (committedEndpoints π (cand i) c) e.busId)
      (positionSum (committedEndpoints π (cand i) c) e.busId) (γ, β) (r e.busId) hc⟩

open Finset in
/-- The `Permutation` sets of the candidates that fail hold at most ν
times the bound of one, every candidate sharing candidate `i`'s fractions'
count, tags and key widths. -/
theorem card_permCandidates_le {ν : ℕ} {tag : String → GF256} {π : Program}
    {cand : Fin ν → Option (List (Fin 256)) → List (Fin 256) → ℕ → ℕ → ℕ → GF256}
    {c : Committed} (i : Fin ν) {L : ℕ} (ht : TagsSeparate tag (committedEndpoints π (cand i) c))
    (hL : ∀ e ∈ committedEndpoints π (cand i) c, e.spec.slots.length + 1 ≤ L) :
    (permCandidates tag π cand c).card ≤
      ν * (Fintype.card GF256 * (permFractions tag (committedEndpoints π (cand i) c)).length +
        Fintype.card GF256 * ((permFractions tag (committedEndpoints π (cand i) c)).length *
          (permFractions tag (committedEndpoints π (cand i) c)).length * L +
            (permFractions tag (committedEndpoints π (cand i) c)).length)) := by
  classical
  refine (card_biUnion_le_card_mul _ _ _ fun j hj => ?_).trans
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp)))
  have hf := endpoints_frame π c.heights (cand i c.fixedRoot c.traceRoot)
    (cand j c.fixedRoot c.traceRoot)
  have htj := tagsSeparate_of_frame hf ht
  obtain ⟨k, hk⟩ := exists_listWeight_ne_zero htj (mem_filter.mp hj).2
  have hlen := length_permFractions_endpoints tag π c.heights (cand j c.fixedRoot c.traceRoot)
    (cand i c.fixedRoot c.traceRoot)
  have hc := card_cancelSet_le (permFractions_trimmed htj)
    (permFractions_length_le (slots_of_frame hf hL)) hk
  simp only [committedEndpoints] at hc hlen ⊢
  rw [hlen] at hc
  exact hc

open Finset in
/-- The sets of `Lookup` bus `b` of the candidates that fail hold at
most ν times one bound, the fractions at any position counted by the
bus's endpoints. -/
theorem card_lookupCandidates_le {ν : ℕ} {π : Program}
    {cand : Fin ν → Option (List (Fin 256)) → List (Fin 256) → ℕ → ℕ → ℕ → GF256}
    {c : Committed} (b : String) (i : Fin ν) {L : ℕ}
    (hL : ∀ e ∈ committedEndpoints π (cand i) c, e.spec.slots.length + 1 ≤ L) :
    (lookupCandidates π cand c b).card ≤
      ν * (Fintype.card GF256 *
          (lookupAll (committedEndpoints π (cand i) c) b (π.lookupVars c.heights b)).length *
          Fintype.card GF256 ^ π.lookupVars c.heights b +
        Fintype.card GF256 ^ (π.lookupVars c.heights b + 1) *
          (((committedEndpoints π (cand i) c).filter fun e =>
              e.busId = b ∧ e.spec.kind = .lookup).length *
            ((committedEndpoints π (cand i) c).filter fun e =>
              e.busId = b ∧ e.spec.kind = .lookup).length * L +
            ((committedEndpoints π (cand i) c).filter fun e =>
              e.busId = b ∧ e.spec.kind = .lookup).length + π.lookupVars c.heights b)) := by
  classical
  refine (card_biUnion_le_card_mul _ _ _ fun j hj => ?_).trans
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp)))
  obtain ⟨e, he, rfl, hk, y₀, hy₀, hw⟩ := (mem_filter.mp hj).2
  have hf := endpoints_frame π c.heights (cand i c.fixedRoot c.traceRoot)
    (cand j c.fixedRoot c.traceRoot)
  have hy₀N : y₀ < 2 ^ π.lookupVars c.heights e.busId := by
    have hle := numVars_le_lookupVars he hk
    simp only [committedEndpoints, lookupVars_endpoints] at hle
    exact lt_of_lt_of_le hy₀ (Nat.pow_le_pow_right (by norm_num) hle)
  have hmem : ∀ p ∈ lookupFractions (committedEndpoints π (cand j) c) e.busId y₀,
      ∃ e' ∈ committedEndpoints π (cand j) c, p = (e'.lookupKey y₀, e'.mult y₀) :=
    fun p hp => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hp
      exact ⟨e', (List.mem_filter.mp he').1, rfl⟩
  have hc := card_weightedCancelSet_le (L := L)
    (all := lookupAll (committedEndpoints π (cand j) c) e.busId (π.lookupVars c.heights e.busId))
    (v := positionSum (committedEndpoints π (cand j) c) e.busId) (fun p hp => List.mem_flatMap.mpr
      ⟨y₀, List.mem_range.mpr hy₀N, hp⟩) hy₀N
    (fun p hp => by
      obtain ⟨e', -, rfl⟩ := hmem p hp
      exact trimmed_lookupKey e' y₀)
    (fun p hp => by
      obtain ⟨e', he', rfl⟩ := hmem p hp
      exact (length_lookupKey_le e' y₀).trans
        (Nat.le_of_succ_le (slots_of_frame hf hL e' he')))
    hw fun _ _ => rfl
  have hall : (lookupAll (committedEndpoints π (cand j) c) e.busId
        (π.lookupVars c.heights e.busId)).length =
      (lookupAll (committedEndpoints π (cand i) c) e.busId
        (π.lookupVars c.heights e.busId)).length := by
    simp only [committedEndpoints, lookupAll, lookupFractions, Program.endpoints,
      List.length_flatMap, List.length_map, List.filter_map, Function.comp_def]
  have hcount : ((committedEndpoints π (cand j) c).filter fun e' =>
        e'.busId = e.busId ∧ e'.spec.kind = .lookup).length =
      ((committedEndpoints π (cand i) c).filter fun e' =>
        e'.busId = e.busId ∧ e'.spec.kind = .lookup).length := by
    simp only [committedEndpoints, Program.endpoints, List.filter_map, List.length_map,
      Function.comp_def]
  have hm : (lookupFractions (committedEndpoints π (cand j) c) e.busId y₀).length ≤
      ((committedEndpoints π (cand i) c).filter fun e' =>
        e'.busId = e.busId ∧ e'.spec.kind = .lookup).length := by
    rw [← hcount, lookupFractions, List.length_map]
    exact (List.monotone_filter_right _ fun a ha => by simp_all).length_le
  rw [hall] at hc
  refine hc.trans ?_
  gcongr

end Hekate
