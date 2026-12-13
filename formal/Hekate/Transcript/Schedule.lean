-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Transcript.Encoding

/-!
# The verifier's transcript

The soundness of the bus rule counts the challenges γ, β and each `Lookup` bus's point r
over sets the committed tables fix (`Hekate.Soundness`), and the notes count the
zerocheck's and the fold's challenges the same way. A count is a probability only if each
challenge is drawn after what it tests is absorbed, in a form the stream determines. The
schedule here transcribes the operations `HekateVerifier::verify_prepared` performs on a
transcript its caller opened with `Transcript::new`, from the domain header to its last draw, in
its order. A caller that absorbs anything first lengthens what each challenge binds, a case
these theorems leave out.

The verifier first absorbs the committed part, the domain header, the statement
(`HekateVerifier::bind_statement`), every chiplet's header and boundary pins
(`HekateVerifier::absorb_chiplet_headers`) and the roots, the fixed root under the fixed tree,
the trace root and, under zero knowledge, the pad root. It then draws γ and β, absorbs the
`Lookup` buses' heights and draws their points (`HekateVerifier::draw_lookup_bus_points`), and
absorbs the `h` root. Every table's zerocheck follows (`TableZerocheck.ops`), then the claims
root under zero knowledge, the pool eval with its fold and query draws, and under zero
knowledge the product levels and the outer argument (`Tail.ops`).

Each challenge sits where the definitions place it, and the positions the bus rule and the notes
count are theorems. What precedes `bus_gamma` is exactly the committed part
(`take_committed_prefixOps`), every `r_bus` draw lies in the block of points after γ, β and the
absorbed heights (`r_bus_mem_points`), a table's α follows everything before it, the table's own
claimed sums included (`take_alpha`), η the claims root (`take_eta`) and λ the masters of the
data polynomials and of the masks (`take_lambda`).

The stream determines the transcript, though the number of draws depends on heights the
prover chose. The committed part decodes against its shape (`committed_eq_of_encode`, given
`hs`), each later block of the prefix against values decoded before it
(`prefixOps_eq_of_encode`), and the whole stream against the lengths the verifier fixes from the
prefix (`scheduleOps_eq_of_encode`, given `hf`). Past the committed part, the bytes before any
challenge fix every operation before it, once the verifier has fixed the transcript's shape from
the program, its configuration and the committed part (`scheduleOps_take_eq_of_encode`, given
`hshape`). The three hypotheses state what the verifier fixes before reading a proof, which the
pins and the cross-check's derived counts hold to the code. `Hekate.Join` needs this to make the
bus rule's counts probabilities.
-/

@[expose] public section

namespace Hekate.Transcript

/-- The bytes of an ASCII label, every hekate label being ASCII. -/
def ascii (s : String) : List (Fin 256) :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by norm_num)⟩

/-- A boundary pin's target as `absorb_into` records it. -/
inductive PinTarget where
  | publicInput (idx : ℕ)
  | constant (bytes : List (Fin 256))

/-- A boundary pin: its column, its row and its target. -/
structure Pin where
  col : ℕ
  row : ℕ
  target : PinTarget

/-- `BoundaryConstraint::absorb_into`, a constant serialized in `width` bytes. -/
def Pin.ops (width : ℕ) (p : Pin) : List Op :=
  [.u64 (ascii "chiplet_bnd_col") p.col, .u64 (ascii "chiplet_bnd_row") p.row] ++
    match p.target with
    | .publicInput idx => [.u64 (ascii "chiplet_bnd_kind") 0, .u64 (ascii "chiplet_bnd_pub") idx]
    | .constant v => [.u64 (ascii "chiplet_bnd_kind") 1, .field (ascii "chiplet_bnd_const") width v]

/-- What `bind_statement` absorbs: the program's id, the main table's columns and rows, the
configuration, the main row's bytes, the public inputs and the main table's boundary pins. -/
structure Statement where
  programId : List (Fin 256)
  numColumns : ℕ
  numRows : ℕ
  zeroKnowledge : Bool
  numQueries : ℕ
  logInvRate : ℕ
  foldArityLog : ℕ
  earlyStopVars : ℕ
  merkleArityLog : ℕ
  fixedTree : Bool
  outerQueries : ℕ
  mainRowBytes : ℕ
  publicInputs : List (List (Fin 256))
  pins : List Pin

/-- `bind_statement`, field elements serialized in `width` bytes. -/
def Statement.ops (width : ℕ) (s : Statement) : List Op :=
  [.message (ascii "program_id") s.programId,
    .u64 (ascii "num_columns") s.numColumns,
    .u64 (ascii "num_rows") s.numRows,
    .u64 (ascii "zero_knowledge") (if s.zeroKnowledge then 1 else 0),
    .u64 (ascii "num_queries") s.numQueries,
    .u64 (ascii "log_inv_rate") s.logInvRate,
    .u64 (ascii "fold_arity_log") s.foldArityLog,
    .u64 (ascii "early_stop_vars") s.earlyStopVars,
    .u64 (ascii "merkle_arity_log") s.merkleArityLog,
    .u64 (ascii "fixed_tree") (if s.fixedTree then 1 else 0),
    .u64 (ascii "outer_queries") s.outerQueries,
    .u64 (ascii "main_row_bytes") s.mainRowBytes,
    .fieldList (ascii "public_input") width s.publicInputs] ++
    s.pins.flatMap (Pin.ops width)

/-- A chiplet as `absorb_chiplet_headers` records it: its name, its rows, which the prover picks,
its columns, its row's bytes and its boundary pins. -/
structure ChipletHeader where
  name : List (Fin 256)
  numRows : ℕ
  numCols : ℕ
  rowBytes : ℕ
  pins : List Pin

/-- `hekate_core::protocol::absorb_chiplet_header` and the chiplet's pins. -/
def ChipletHeader.ops (width : ℕ) (c : ChipletHeader) : List Op :=
  [.message (ascii "chiplet_name") c.name,
    .u64 (ascii "chiplet_num_rows") c.numRows,
    .u64 (ascii "chiplet_num_cols") c.numCols,
    .u64 (ascii "chiplet_row_bytes") c.rowBytes] ++
    c.pins.flatMap (Pin.ops width)

/-- What the verifier absorbs before its first challenge. -/
structure Committed where
  label : List (Fin 256)
  statement : Statement
  chiplets : List ChipletHeader
  fixedRoot : Option (List (Fin 256))
  traceRoot : List (Fin 256)
  padRoot : Option (List (Fin 256))

/-- `Transcript::new` and every absorb before `bus_gamma`: the domain header frames the label as a
message of its own. -/
def Committed.ops (width : ℕ) (c : Committed) : List Op :=
  [.message (ascii "hekate-transcript-v2") c.label] ++ c.statement.ops width ++
    c.chiplets.flatMap (ChipletHeader.ops width) ++
    (c.fixedRoot.map fun r => [.message (ascii "fixed_root") r]).getD [] ++
    [.message (ascii "trace_root") c.traceRoot] ++
    (c.padRoot.map fun r => [.message (ascii "pad_root") r]).getD []

/-- A `Lookup` bus as `draw_lookup_bus_points` records it: its id, its height `n_max`, and the
digests of its point's log₂ n_max draws. -/
structure LookupBus where
  id : List (Fin 256)
  nMax : ℕ
  point : List (List (Fin 256))

/-- The verifier draws log₂ n_max coordinates for a bus of height `n_max`, and refuses a height
that is not a power of two (`draw_lookup_bus_points`). -/
def LookupBus.WellFormed (b : LookupBus) : Prop := b.point.length = Nat.log2 b.nMax

/-- `hekate_core::protocol::absorb_lookup_bus_heights`, after the count: every bus's id and
height. -/
def heightsOps (buses : List LookupBus) : List Op :=
  buses.flatMap fun b =>
    [.message (ascii "lookup_bus_id") b.id, .u64 (ascii "lookup_bus_n_max") b.nMax]

/-- `hekate_core::protocol::challenge_r_bus` for every bus: its id, then its point's draws, `dw`
bytes wide. -/
def pointsOps (dw : ℕ) (buses : List LookupBus) : List Op :=
  buses.flatMap fun b =>
    .message (ascii "lookup_bus_id") b.id :: b.point.map (.challenge (ascii "r_bus") dw)

/-- `hekate_core::protocol::draw_lookup_bus_points`: the count, every bus's id and height, then
every bus's point. -/
def lookupOps (dw : ℕ) (buses : List LookupBus) : List Op :=
  [.u64 (ascii "lookup_bus_count") buses.length] ++ heightsOps buses ++ pointsOps dw buses

/-- The verifier's transcript from `Transcript::new` to the `h` root. -/
def prefixOps (width dw : ℕ) (c : Committed) (γ β : List (Fin 256)) (buses : List LookupBus)
    (hRoot : Option (List (Fin 256))) : List Op :=
  c.ops width ++ [.challenge (ascii "bus_gamma") dw γ, .challenge (ascii "bus_beta") dw β] ++
    lookupOps dw buses ++ (hRoot.map fun r => [.message (ascii "logup_h_root") r]).getD []

/-- What precedes `bus_gamma` is the committed part, and `bus_gamma` follows it. -/
theorem take_committed_prefixOps (width dw : ℕ) (c : Committed) (γ β : List (Fin 256))
    (buses : List LookupBus) (hRoot : Option (List (Fin 256))) :
    (prefixOps width dw c γ β buses hRoot).take (c.ops width).length = c.ops width ∧
      (prefixOps width dw c γ β buses hRoot)[(c.ops width).length]? =
        some (.challenge (ascii "bus_gamma") dw γ) := by
  constructor
  · simp [prefixOps]
  · simp [prefixOps]

theorem Pin.no_challenge (width : ℕ) (p : Pin) {l : List (Fin 256)} {w : ℕ}
    {d : List (Fin 256)} : Op.challenge l w d ∉ p.ops width := by
  rcases p with ⟨col, row, target⟩
  cases target <;> simp [Pin.ops]

theorem Committed.no_challenge (width : ℕ) (c : Committed) {l : List (Fin 256)} {w : ℕ}
    {d : List (Fin 256)} : Op.challenge l w d ∉ c.ops width := by
  rcases c with ⟨label, st, chiplets, fixedRoot, traceRoot, padRoot⟩
  have hpins : ∀ ps : List Pin, Op.challenge l w d ∉ ps.flatMap (Pin.ops width) := fun ps h => by
    obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp h
    exact Pin.no_challenge width p hp
  have hst : Op.challenge l w d ∉ st.ops width := fun h => by
    simp only [Statement.ops, List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil,
      or_false, false_or] at h
    exact hpins _ h
  have hch : Op.challenge l w d ∉ chiplets.flatMap (ChipletHeader.ops width) := fun h => by
    obtain ⟨ch, -, hc⟩ := List.mem_flatMap.mp h
    simp only [ChipletHeader.ops, List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil,
      or_false, false_or] at hc
    exact hpins _ hc
  cases fixedRoot <;> cases padRoot <;> simp [Committed.ops, hst, hch]

/-- Every `r_bus` draw lies in the block of points, which follows the committed part, γ and β,
and the buses' heights (`prefixOps`). -/
theorem r_bus_mem_points {width dw : ℕ} {c : Committed} {γ β : List (Fin 256)}
    {buses : List LookupBus} {hRoot : Option (List (Fin 256))} {d : List (Fin 256)}
    (h : Op.challenge (ascii "r_bus") dw d ∈ prefixOps width dw c γ β buses hRoot) :
    Op.challenge (ascii "r_bus") dw d ∈ pointsOps dw buses := by
  have hγ : ascii "r_bus" ≠ ascii "bus_gamma" := by decide
  have hβ : ascii "r_bus" ≠ ascii "bus_beta" := by decide
  simp only [prefixOps, lookupOps, List.mem_append] at h
  rcases h with ((hA | hB) | ((hC | hD) | hE)) | hG
  · exact absurd hA (Committed.no_challenge width c)
  · simp [hγ, hβ] at hB
  · simp at hC
  · simp [heightsOps] at hD
  · exact hE
  · cases hRoot <;> simp at hG

/-- Between `bus_beta` and the block of points the prefix absorbs only the buses' count, ids and
heights, which `draw_lookup_bus_points` derives from the program and the committed heights. -/
theorem prefixOps_points (width dw : ℕ) (c : Committed) (γ β : List (Fin 256))
    (buses : List LookupBus) (hRoot : Option (List (Fin 256))) :
    prefixOps width dw c γ β buses hRoot =
      c.ops width ++ [.challenge (ascii "bus_gamma") dw γ, .challenge (ascii "bus_beta") dw β,
        .u64 (ascii "lookup_bus_count") buses.length] ++ heightsOps buses ++ pointsOps dw buses ++
        (hRoot.map fun r => [Op.message (ascii "logup_h_root") r]).getD [] := by
  simp [prefixOps, lookupOps, List.append_assoc]

/-- Two transcripts whose committed parts have one shape, as one program and configuration give
them whatever the prover's values (`hs`), and whose streams agree before `bus_gamma`, committed
the same values. -/
theorem committed_eq_of_encode {width : ℕ} {c c' : Committed}
    (hs : (c.ops width).map Op.shape = (c'.ops width).map Op.shape)
    (hv : ∀ o ∈ c.ops width, o.Valid) (hv' : ∀ o ∈ c'.ops width, o.Valid)
    (h : encode (c.ops width) = encode (c'.ops width)) : c.ops width = c'.ops width :=
  (encode_append_inj (s := []) (s' := []) hs hv hv' (by simpa using h)).1

theorem encode_append (a b : List Op) : encode (a ++ b) = encode a ++ encode b := by
  simp [encode]

theorem shape_heightsOps (buses : List LookupBus) :
    (heightsOps buses).map Op.shape =
      (List.replicate buses.length
        [Shape.message (ascii "lookup_bus_id"), Shape.u64 (ascii "lookup_bus_n_max")]).flatten := by
  induction buses with
  | nil => rfl
  | cons b bs ih => simp [heightsOps, Op.shape, List.replicate_succ] at ih ⊢; exact ih

theorem shape_pointsOps (dw : ℕ) (buses : List LookupBus) :
    (pointsOps dw buses).map Op.shape = buses.flatMap fun b =>
      Shape.message (ascii "lookup_bus_id") ::
        List.replicate b.point.length (Shape.challenge (ascii "r_bus") dw) := by
  induction buses with
  | nil => rfl
  | cons b bs ih =>
    simp only [pointsOps, List.flatMap_cons, List.map_append, List.map_cons, List.map_map] at ih ⊢
    rw [ih]
    congr 2
    induction b.point with
    | nil => rfl
    | cons d ds ihd => simp [Op.shape, List.replicate_succ, ihd]

/-- The shape of the points block depends only on how many draws each bus has. -/
theorem shape_pointsOps_eq {dw : ℕ} {bs bs' : List LookupBus}
    (h : bs.map (fun b => b.point.length) = bs'.map fun b => b.point.length) :
    (pointsOps dw bs).map Op.shape = (pointsOps dw bs').map Op.shape := by
  have key : ∀ l : List LookupBus, (l.flatMap fun b => Shape.message (ascii "lookup_bus_id") ::
      List.replicate b.point.length (Shape.challenge (ascii "r_bus") dw)) =
      (l.map fun b => b.point.length).flatMap fun n => Shape.message (ascii "lookup_bus_id") ::
        List.replicate n (Shape.challenge (ascii "r_bus") dw) := fun l => by
    induction l with
    | nil => rfl
    | cons b l ih => simp [ih]
  rw [shape_pointsOps, shape_pointsOps, key, key, h]

/-- The heights block determines every bus's id and height. -/
theorem heightsOps_inj :
    ∀ {bs bs' : List LookupBus}, heightsOps bs = heightsOps bs' →
      bs.map (fun b => (b.id, b.nMax)) = bs'.map fun b => (b.id, b.nMax)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [heightsOps] at h
  | _ :: _, [], h => by simp [heightsOps] at h
  | b :: bs, b' :: bs', h => by
    simp only [heightsOps, List.flatMap_cons, List.cons_append, List.nil_append,
      List.cons.injEq, Op.message.injEq, Op.u64.injEq, true_and] at h
    obtain ⟨hid, hn, hrest⟩ := h
    simp only [List.map_cons, hid, hn, List.cons.injEq, true_and]
    exact heightsOps_inj hrest

/-- With every bus's id and height known, the points block determines every bus. -/
theorem pointsOps_inj {dw : ℕ} :
    ∀ {bs bs' : List LookupBus},
      bs.map (fun b => (b.id, b.nMax)) = bs'.map (fun b => (b.id, b.nMax)) →
      (∀ b ∈ bs, b.WellFormed) → (∀ b ∈ bs', b.WellFormed) →
      pointsOps dw bs = pointsOps dw bs' → bs = bs'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | b :: bs, b' :: bs', hidn, hw, hw', h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hidn
    obtain ⟨⟨hid, hn⟩, hrest⟩ := hidn
    have hlen : b.point.length = b'.point.length := by
      rw [hw b (by simp), hw' b' (by simp), hn]
    simp only [pointsOps, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨-, h⟩ := h
    obtain ⟨hp, htail⟩ := List.append_inj h (by simp [hlen])
    have hpt : b.point = b'.point :=
      List.map_injective_iff.mpr (fun x y hxy => by cases hxy; rfl) hp
    rcases b with ⟨id, n, pt⟩
    rcases b' with ⟨id', n', pt'⟩
    simp only at hid hn hpt
    subst hid hn hpt
    rw [pointsOps_inj hrest (fun x hx => hw x (by simp [hx])) (fun x hx => hw' x (by simp [hx]))
      htail]

/-- The verifier's transcript up to the `h` root decodes in front of any continuation, though the
number of draws depends on heights the prover chose: the committed part decodes against the
program's shape, and each later block against values decoded before it, the bus count fixing the
heights block and each bus's height its point. -/
theorem prefixOps_append_inj {width dw : ℕ} {c c' : Committed} {γ β γ' β' : List (Fin 256)}
    {buses buses' : List LookupBus} {hRoot hRoot' : Option (List (Fin 256))}
    {s s' : List (Fin 256)}
    (hs : (c.ops width).map Op.shape = (c'.ops width).map Op.shape)
    (hh : hRoot.isSome = hRoot'.isSome)
    (hw : ∀ b ∈ buses, b.WellFormed) (hw' : ∀ b ∈ buses', b.WellFormed)
    (hv : ∀ o ∈ prefixOps width dw c γ β buses hRoot, o.Valid)
    (hv' : ∀ o ∈ prefixOps width dw c' γ' β' buses' hRoot', o.Valid)
    (h : encode (prefixOps width dw c γ β buses hRoot) ++ s =
      encode (prefixOps width dw c' γ' β' buses' hRoot') ++ s') :
    prefixOps width dw c γ β buses hRoot = prefixOps width dw c' γ' β' buses' hRoot' ∧ s = s' := by
  simp only [prefixOps, lookupOps, List.append_assoc, encode_append] at h
  obtain ⟨hc, h2⟩ := encode_append_inj hs (fun o ho => hv o (by simp [prefixOps, ho]))
    (fun o ho => hv' o (by simp [prefixOps, ho])) h
  have hγβ : [Op.challenge (ascii "bus_gamma") dw γ, .challenge (ascii "bus_beta") dw β,
      .u64 (ascii "lookup_bus_count") buses.length].map Op.shape =
      [Op.challenge (ascii "bus_gamma") dw γ', .challenge (ascii "bus_beta") dw β',
        .u64 (ascii "lookup_bus_count") buses'.length].map Op.shape := rfl
  have h3 : encode [Op.challenge (ascii "bus_gamma") dw γ, .challenge (ascii "bus_beta") dw β,
      .u64 (ascii "lookup_bus_count") buses.length] ++ (encode (heightsOps buses) ++
        (encode (pointsOps dw buses) ++
          (encode ((hRoot.map fun r => [Op.message (ascii "logup_h_root") r]).getD []) ++ s))) =
      encode [Op.challenge (ascii "bus_gamma") dw γ', .challenge (ascii "bus_beta") dw β',
        .u64 (ascii "lookup_bus_count") buses'.length] ++ (encode (heightsOps buses') ++
        (encode (pointsOps dw buses') ++
          (encode ((hRoot'.map fun r => [Op.message (ascii "logup_h_root") r]).getD []) ++
            s'))) := by
    simpa [encode, List.append_assoc] using h2
  have hv3 : ∀ o ∈ [Op.challenge (ascii "bus_gamma") dw γ, .challenge (ascii "bus_beta") dw β,
      .u64 (ascii "lookup_bus_count") buses.length], o.Valid := fun o ho => hv o (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> simp [prefixOps, lookupOps])
  have hv3' : ∀ o ∈ [Op.challenge (ascii "bus_gamma") dw γ', .challenge (ascii "bus_beta") dw β',
      .u64 (ascii "lookup_bus_count") buses'.length], o.Valid := fun o ho => hv' o (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> simp [prefixOps, lookupOps])
  obtain ⟨hg, h4⟩ := encode_append_inj hγβ hv3 hv3' h3
  simp only [List.cons.injEq, Op.challenge.injEq, Op.u64.injEq, true_and, and_true] at hg
  obtain ⟨rfl, rfl, hn⟩ := hg
  obtain ⟨hhts, h5⟩ := encode_append_inj (by rw [shape_heightsOps, shape_heightsOps, hn])
    (fun o ho => hv o (by simp [prefixOps, lookupOps, ho]))
    (fun o ho => hv' o (by simp [prefixOps, lookupOps, ho])) h4
  have hidn := heightsOps_inj hhts
  have hlens : buses.map (fun b => b.point.length) = buses'.map fun b => b.point.length := by
    have h1 : buses.map (fun b => b.point.length) = buses.map fun b => Nat.log2 b.nMax :=
      List.map_congr_left fun b hb => hw b hb
    have h2 : buses'.map (fun b => b.point.length) = buses'.map fun b => Nat.log2 b.nMax :=
      List.map_congr_left fun b hb => hw' b hb
    rw [h1, h2]
    have := congrArg (List.map fun p : List (Fin 256) × ℕ => Nat.log2 p.2) hidn
    simpa [List.map_map, Function.comp_def] using this
  have hps := shape_pointsOps_eq (dw := dw) hlens
  obtain ⟨hpts, h6⟩ := encode_append_inj hps
    (fun o ho => hv o (by simp [prefixOps, lookupOps, ho]))
    (fun o ho => hv' o (by simp [prefixOps, lookupOps, ho])) h5
  have hb := pointsOps_inj hidn hw hw' hpts
  subst hb
  have hrs : ((hRoot.map fun r => [Op.message (ascii "logup_h_root") r]).getD []).map Op.shape =
      ((hRoot'.map fun r => [Op.message (ascii "logup_h_root") r]).getD []).map Op.shape := by
    cases hRoot <;> cases hRoot' <;> simp [Op.shape] at hh ⊢
  obtain ⟨hroot, rfl⟩ := encode_append_inj hrs
    (fun o ho => hv o (by simp [prefixOps, lookupOps, ho]))
    (fun o ho => hv' o (by simp [prefixOps, lookupOps, ho])) h6
  exact ⟨by simp only [prefixOps, lookupOps, hc, hroot], rfl⟩

/-- The verifier's transcript up to the `h` root is determined by its stream
(`prefixOps_append_inj`). -/
theorem prefixOps_eq_of_encode {width dw : ℕ} {c c' : Committed} {γ β γ' β' : List (Fin 256)}
    {buses buses' : List LookupBus} {hRoot hRoot' : Option (List (Fin 256))}
    (hs : (c.ops width).map Op.shape = (c'.ops width).map Op.shape)
    (hh : hRoot.isSome = hRoot'.isSome)
    (hw : ∀ b ∈ buses, b.WellFormed) (hw' : ∀ b ∈ buses', b.WellFormed)
    (hv : ∀ o ∈ prefixOps width dw c γ β buses hRoot, o.Valid)
    (hv' : ∀ o ∈ prefixOps width dw c' γ' β' buses' hRoot', o.Valid)
    (h : encode (prefixOps width dw c γ β buses hRoot) =
      encode (prefixOps width dw c' γ' β' buses' hRoot')) :
    prefixOps width dw c γ β buses hRoot = prefixOps width dw c' γ' β' buses' hRoot' :=
  (prefixOps_append_inj (s := []) (s' := []) hs hh hw hw' hv hv' (by simpa using h)).1

/-- One table's zerocheck as the verifier reads it (`HekateVerifier::verify_table`,
`HekateVerifier::verify_zerocheck`, `hekate_verifier::sumcheck::verify_skip`,
`hekate_verifier::sumcheck::verify`): its claimed sums, α, its point's coordinates, the skip round,
the rounds, the final value, the bus columns' values at the point and, unmasked, the claims.
Challenges are digests `dw` bytes wide, field elements `width`. -/
structure TableZerocheck where
  claimedSums : List (List (Fin 256))
  alpha : List (Fin 256)
  point : List (List (Fin 256))
  skip : Option (List (List (Fin 256)) × List (Fin 256))
  rounds : List (List (List (Fin 256)) × List (Fin 256))
  finalVal : List (Fin 256)
  hEvals : List (List (Fin 256))
  claims : Option (List (List (Fin 256)))

/-- The claimed sums, absorbed before α (`hekate_core::protocol::absorb_logup_claimed_sums`). -/
def TableZerocheck.sumsOps (width : ℕ) (z : TableZerocheck) : List Op :=
  .u64 (ascii "logup_claim_count") z.claimedSums.length ::
    z.claimedSums.map (.field (ascii "logup_claim_sum") width)

/-- Everything a table's zerocheck reads after α, the bus columns' values by
`hekate_core::protocol::absorb_logup_h_evals` among them. -/
def TableZerocheck.restOps (width dw : ℕ) (z : TableZerocheck) : List Op :=
  z.point.map (.challenge (ascii "r_zerocheck") dw) ++
    (z.skip.map fun sk => [.fieldList (ascii "skip_poly") width sk.1,
      .challenge (ascii "skip_r") dw sk.2]).getD [] ++
    z.rounds.flatMap (fun rd => [.fieldList (ascii "round_poly") width rd.1,
      .challenge (ascii "challenge_r") dw rd.2]) ++
    [.field (ascii "final_val") width z.finalVal,
      .u64 (ascii "logup_h_count") z.hEvals.length] ++
    z.hEvals.map (.field (ascii "logup_h_eval") width) ++
    (z.claims.map fun cs => [.fieldList (ascii "claimed_val") width cs]).getD []

/-- One table's zerocheck: the claimed sums, α, then the rest. -/
def TableZerocheck.ops (width dw : ℕ) (z : TableZerocheck) : List Op :=
  z.sumsOps width ++ .challenge (ascii "alpha") dw z.alpha :: z.restOps width dw

/-- The verifier's transcript through every table's zerocheck, the chiplets before the main table
(`HekateVerifier::verify_chiplet_zerochecks`, then the main table). -/
def zerocheckOps (width dw : ℕ) (c : Committed) (γ β : List (Fin 256)) (buses : List LookupBus)
    (hRoot : Option (List (Fin 256))) (tables : List TableZerocheck) : List Op :=
  prefixOps width dw c γ β buses hRoot ++ tables.flatMap (TableZerocheck.ops width dw)

/-- A table's α is drawn after the committed part, γ, β, every lookup point, the `h` root, every
earlier table's zerocheck and the table's own claimed sums: what precedes it is exactly these. -/
theorem take_alpha (width dw : ℕ) (c : Committed) (γ β : List (Fin 256))
    (buses : List LookupBus) (hRoot : Option (List (Fin 256))) (pre : List TableZerocheck)
    (z : TableZerocheck) (post : List TableZerocheck) :
    let ops := zerocheckOps width dw c γ β buses hRoot (pre ++ z :: post)
    let before := prefixOps width dw c γ β buses hRoot ++
      pre.flatMap (TableZerocheck.ops width dw) ++ z.sumsOps width
    ops.take before.length = before ∧
      ops[before.length]? = some (.challenge (ascii "alpha") dw z.alpha) := by
  intro ops before
  have hops : ops = before ++ .challenge (ascii "alpha") dw z.alpha :: (z.restOps width dw ++
      post.flatMap (TableZerocheck.ops width dw)) := by
    simp [ops, before, zerocheckOps, TableZerocheck.ops, List.flatMap_append, List.append_assoc]
  rw [hops]
  exact ⟨by simp, by simp⟩

/-- A sumcheck past the zerochecks as `hekate_verifier::sumcheck::verify` replays it: each round's
polynomial, then its challenge, and the final value. -/
structure Sumcheck where
  rounds : List (List (List (Fin 256)) × List (Fin 256))
  finalVal : List (Fin 256)

def Sumcheck.ops (width dw : ℕ) (s : Sumcheck) : List Op :=
  s.rounds.flatMap (fun rd => [.fieldList (ascii "round_poly") width rd.1,
    .challenge (ascii "challenge_r") dw rd.2]) ++ [.field (ascii "final_val") width s.finalVal]

/-- The pool eval up to its fold (`EvaluatorVerifier::verify`): the batch's marker, η, the ρ
draws, the r'' draws when a unit lies over a subfield, the eval sumcheck, then the masters of the
data polynomials and of the masks. -/
structure PoolEval where
  eta : List (Fin 256)
  rho : List (List (Fin 256))
  rmix : List (List (Fin 256))
  sumcheck : Sumcheck
  masters : List (List (Fin 256))
  maskMasters : List (List (Fin 256))

def PoolEval.ops (width dw : ℕ) (e : PoolEval) : List Op :=
  [.message (ascii "eval_batch_start") [], .challenge (ascii "eval_eta") dw e.eta] ++
    e.rho.map (.challenge (ascii "eval_rho") dw) ++
    e.rmix.map (.challenge (ascii "eval_rmix") dw) ++ e.sumcheck.ops width dw ++
    [.fieldList (ascii "eval_masters") width e.masters,
      .fieldList (ascii "eval_masks") width e.maskMasters]

/-- A fold step: the round polynomial's two coefficients, then the step's challenge. -/
def foldStepOps (width dw : ℕ) (step : List (List (Fin 256)) × List (Fin 256)) : List Op :=
  [.fieldList (ascii "fold_round") width step.1, .challenge (ascii "fold_challenge") dw step.2]

/-- A fold round before the last: its steps, then its tree's root. -/
structure FoldRound where
  steps : List (List (List (Fin 256)) × List (Fin 256))
  root : List (Fin 256)

def FoldRound.ops (width dw : ℕ) (r : FoldRound) : List Op :=
  r.steps.flatMap (foldStepOps width dw) ++ [.message (ascii "fold_round_root") r.root]

/-- The fold as `hekate_verifier::fold::verify` reads it: λ, the rounds before the last, the last
round's steps, the final layer, then the query draws. `FoldLayout::new` ends the fold on a whole
round, every round `fold_arity_log` steps long, and `Transcript::challenge_indices` squeezes one
digest for each `dw / 8` indices. -/
structure Fold where
  lambda : List (Fin 256)
  rounds : List FoldRound
  last : List (List (List (Fin 256)) × List (Fin 256))
  finalLayer : List (List (Fin 256))
  queries : List (List (Fin 256))

def Fold.ops (width dw : ℕ) (f : Fold) : List Op :=
  [.challenge (ascii "fold_lambda") dw f.lambda] ++ f.rounds.flatMap (FoldRound.ops width dw) ++
    f.last.flatMap (foldStepOps width dw) ++
    [.fieldList (ascii "fold_final_layer") width f.finalLayer] ++
    f.queries.map (.challenge (ascii "fold_query") dw)

/-- A level of a table's product reduction (`HekateVerifier::verify_products`): past the table's
first level, the level's two sums and its τ; then the level's sumcheck. -/
structure ProductLevel where
  sums : Option (List (List (Fin 256)) × List (Fin 256))
  sumcheck : Sumcheck

def ProductLevel.ops (width dw : ℕ) (p : ProductLevel) : List Op :=
  (p.sums.map fun s => [.fieldList (ascii "product_sums") width s.1,
    .challenge (ascii "product_tau") dw s.2]).getD [] ++ p.sumcheck.ops width dw

/-- The outer argument as `hekate_verifier::outer::verify_outer` reads it: the auxiliary root, then
each test's challenges before the prover's answer to them (`DrawnChallenges::draw`,
`LinearChallenges::draw`), then the query draws
(`hekate_core::protocol::challenge_outer_queries`). -/
structure Outer where
  auxRoot : List (Fin 256)
  rData : List (List (Fin 256))
  wData : List (List (Fin 256))
  rMask : List (List (Fin 256))
  wMask : List (List (Fin 256))
  rLin : List (List (Fin 256))
  linear : List (List (Fin 256))
  rQuad : List (List (Fin 256))
  quadratic : List (List (Fin 256))
  columns : List (List (Fin 256))

def Outer.ops (width dw : ℕ) (o : Outer) : List Op :=
  [.message (ascii "aux_root") o.auxRoot] ++ o.rData.map (.challenge (ascii "outer_r_data") dw) ++
    [.fieldList (ascii "outer_w_data") width o.wData] ++
    o.rMask.map (.challenge (ascii "outer_r_mask") dw) ++
    [.fieldList (ascii "outer_w_mask") width o.wMask] ++
    o.rLin.map (.challenge (ascii "outer_r_lin") dw) ++
    [.fieldList (ascii "outer_q") width o.linear] ++
    o.rQuad.map (.challenge (ascii "outer_r_quad") dw) ++
    [.fieldList (ascii "outer_p0") width o.quadratic] ++
    o.columns.map (.challenge (ascii "outer_idx") dw)

/-- What the verifier reads after the last zerocheck (`HekateVerifier::verify_prepared`): under
zero knowledge the claims root, then the pool eval and its fold, then under zero knowledge every
table's product levels, the tables in the zerochecks' order, and the outer argument. -/
structure Tail where
  claimsRoot : Option (List (Fin 256))
  poolEval : PoolEval
  fold : Fold
  products : List ProductLevel
  outer : Option Outer

def Tail.ops (width dw : ℕ) (t : Tail) : List Op :=
  (t.claimsRoot.map fun r => [.message (ascii "claims_root") r]).getD [] ++
    t.poolEval.ops width dw ++ t.fold.ops width dw ++
    t.products.flatMap (ProductLevel.ops width dw) ++ (t.outer.map (Outer.ops width dw)).getD []

/-- The verifier's transcript from `Transcript::new` to its last draw. -/
def scheduleOps (width dw : ℕ) (c : Committed) (γ β : List (Fin 256)) (buses : List LookupBus)
    (hRoot : Option (List (Fin 256))) (tables : List TableZerocheck) (tail : Tail) : List Op :=
  zerocheckOps width dw c γ β buses hRoot tables ++ tail.ops width dw

/-- What the verifier fixes of a table's zerocheck before reading it: the counts of claimed sums
and of `h` values, which `HekateVerifier::verify_zerocheck` checks against the table's bus columns
before absorbing either; the point, the skip round and the rounds, which the table's shape and
height decide; and whether the claims travel in the clear, which the mode decides. -/
def TableZerocheck.form (z : TableZerocheck) : ℕ × ℕ × Bool × ℕ × ℕ × Bool :=
  (z.claimedSums.length, z.point.length, z.skip.isSome, z.rounds.length, z.hEvals.length,
    z.claims.isSome)

/-- The pool eval's ρ and r'' draws and its sumcheck's rounds, which the pool's layout decides. -/
def PoolEval.form (e : PoolEval) : ℕ × ℕ × ℕ :=
  (e.rho.length, e.rmix.length, e.sumcheck.rounds.length)

/-- Every fold round's steps and the query draws, which the pool's layout decides. -/
def Fold.form (f : Fold) : List ℕ × ℕ × ℕ :=
  (f.rounds.map fun r => r.steps.length, f.last.length, f.queries.length)

/-- Whether a product level carries sums, and its sumcheck's rounds, which the table's levels
decide. -/
def ProductLevel.form (p : ProductLevel) : Bool × ℕ :=
  (p.sums.isSome, p.sumcheck.rounds.length)

/-- The outer argument's draws, which its layout decides. -/
def Outer.form (o : Outer) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (o.rData.length, o.rMask.length, o.rLin.length, o.rQuad.length, o.columns.length)

/-- What the verifier fixes of the tail before reading it: whether the claims root appears, which
the mode decides, and every block's form. -/
def Tail.form (t : Tail) :
    Bool × (ℕ × ℕ × ℕ) × (List ℕ × ℕ × ℕ) × List (Bool × ℕ) × Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (t.claimsRoot.isSome, t.poolEval.form, t.fold.form, t.products.map ProductLevel.form,
    t.outer.map Outer.form)

theorem shape_map_const {α : Type*} {f : α → Op} {σ : Shape} (hf : ∀ x, (f x).shape = σ)
    (xs : List α) : (xs.map f).map Op.shape = List.replicate xs.length σ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, hf, ih, List.length_cons, List.replicate_succ]

theorem shape_flatMap_const {α : Type*} {f : α → List Op} {σ : List Shape}
    (hf : ∀ x, (f x).map Op.shape = σ) (xs : List α) :
    (xs.flatMap f).map Op.shape = (List.replicate xs.length σ).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, hf, ih, List.length_cons, List.replicate_succ,
      List.flatten_cons]

theorem shape_flatMap_eq {α β : Type*} {f : α → List Op} {key : α → β}
    (hf : ∀ {x y}, key x = key y → (f x).map Op.shape = (f y).map Op.shape) :
    ∀ {xs ys : List α}, xs.map key = ys.map key →
      (xs.flatMap f).map Op.shape = (ys.flatMap f).map Op.shape
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatMap_cons, List.map_append, hf h.1, shape_flatMap_eq hf h.2]

theorem shape_option_eq {α β : Type*} {g : α → List Op} {key : α → β}
    (hg : ∀ {x y}, key x = key y → (g x).map Op.shape = (g y).map Op.shape) :
    ∀ {o o' : Option α}, o.map key = o'.map key →
      ((o.map g).getD []).map Op.shape = ((o'.map g).getD []).map Op.shape
  | none, none, _ => rfl
  | none, some _, h => by simp at h
  | some _, none, h => by simp at h
  | some _, some _, h => by simpa using hg (by simpa using h)

theorem shape_option_isSome {α : Type*} {g : α → List Op} {σ : List Shape}
    (hg : ∀ x, (g x).map Op.shape = σ) :
    ∀ {o o' : Option α}, o.isSome = o'.isSome →
      ((o.map g).getD []).map Op.shape = ((o'.map g).getD []).map Op.shape
  | none, none, _ => rfl
  | none, some _, h => by simp at h
  | some _, none, h => by simp at h
  | some x, some y, _ => by simp [hg]

theorem shape_map_challenge (l : List (Fin 256)) (w : ℕ) (ds : List (List (Fin 256))) :
    (ds.map (Op.challenge l w)).map Op.shape = List.replicate ds.length (.challenge l w) :=
  shape_map_const (f := Op.challenge l w) (fun _ => rfl) ds

theorem shape_map_field (l : List (Fin 256)) (w : ℕ) (xs : List (List (Fin 256))) :
    (xs.map (Op.field l w)).map Op.shape = List.replicate xs.length (.field l w) :=
  shape_map_const (f := Op.field l w) (fun _ => rfl) xs

theorem shape_rounds (width dw : ℕ) (rs : List (List (List (Fin 256)) × List (Fin 256))) :
    (rs.flatMap fun rd => [Op.fieldList (ascii "round_poly") width rd.1,
      .challenge (ascii "challenge_r") dw rd.2]).map Op.shape =
      (List.replicate rs.length [.fieldList (ascii "round_poly") width,
        .challenge (ascii "challenge_r") dw]).flatten :=
  shape_flatMap_const (f := fun rd => [Op.fieldList (ascii "round_poly") width rd.1,
    .challenge (ascii "challenge_r") dw rd.2]) (fun _ => rfl) rs

theorem shape_foldSteps (width dw : ℕ) (steps : List (List (List (Fin 256)) × List (Fin 256))) :
    (steps.flatMap (foldStepOps width dw)).map Op.shape =
      (List.replicate steps.length [.fieldList (ascii "fold_round") width,
        .challenge (ascii "fold_challenge") dw]).flatten :=
  shape_flatMap_const (f := foldStepOps width dw) (fun _ => rfl) steps

theorem Sumcheck.shape_eq {width dw : ℕ} {s s' : Sumcheck}
    (h : s.rounds.length = s'.rounds.length) :
    (s.ops width dw).map Op.shape = (s'.ops width dw).map Op.shape := by
  simp only [Sumcheck.ops, List.map_append, shape_rounds, h]
  rfl

theorem PoolEval.shape_eq {width dw : ℕ} {e e' : PoolEval} (h : e.form = e'.form) :
    (e.ops width dw).map Op.shape = (e'.ops width dw).map Op.shape := by
  simp only [PoolEval.form, Prod.mk.injEq] at h
  obtain ⟨hr, hm, hs⟩ := h
  simp only [PoolEval.ops, List.map_append, shape_map_challenge, hr, hm, Sumcheck.shape_eq hs]
  rfl

theorem Fold.shape_eq {width dw : ℕ} {f f' : Fold} (h : f.form = f'.form) :
    (f.ops width dw).map Op.shape = (f'.ops width dw).map Op.shape := by
  simp only [Fold.form, Prod.mk.injEq] at h
  obtain ⟨hr, hl, hq⟩ := h
  have hrounds := shape_flatMap_eq (f := FoldRound.ops width dw)
    (key := fun r => r.steps.length) (fun {x y} hxy => by
      simp only [FoldRound.ops, List.map_append, shape_foldSteps, hxy]
      rfl) hr
  simp only [Fold.ops, List.map_append, hrounds, shape_foldSteps, shape_map_challenge, hl, hq]
  rfl

theorem ProductLevel.shape_eq {width dw : ℕ} {p p' : ProductLevel} (h : p.form = p'.form) :
    (p.ops width dw).map Op.shape = (p'.ops width dw).map Op.shape := by
  simp only [ProductLevel.form, Prod.mk.injEq] at h
  simp only [ProductLevel.ops, List.map_append, shape_option_isSome
    (g := fun s : List (List (Fin 256)) × List (Fin 256) => [Op.fieldList (ascii "product_sums")
      width s.1, .challenge (ascii "product_tau") dw s.2])
    (σ := [.fieldList (ascii "product_sums") width, .challenge (ascii "product_tau") dw])
    (fun _ => rfl) h.1, Sumcheck.shape_eq h.2]

theorem Outer.shape_eq {width dw : ℕ} {o o' : Outer} (h : o.form = o'.form) :
    (o.ops width dw).map Op.shape = (o'.ops width dw).map Op.shape := by
  simp only [Outer.form, Prod.mk.injEq] at h
  obtain ⟨hd, hm, hl, hq, hc⟩ := h
  simp only [Outer.ops, List.map_append, shape_map_challenge, hd, hm, hl, hq, hc]
  rfl

theorem TableZerocheck.shape_eq {width dw : ℕ} {z z' : TableZerocheck} (h : z.form = z'.form) :
    (z.ops width dw).map Op.shape = (z'.ops width dw).map Op.shape := by
  simp only [TableZerocheck.form, Prod.mk.injEq] at h
  obtain ⟨hc, hp, hk, hr, he, hcl⟩ := h
  simp only [TableZerocheck.ops, TableZerocheck.sumsOps, TableZerocheck.restOps, List.map_append,
    List.map_cons, shape_map_field, shape_map_challenge, shape_rounds,
    shape_option_isSome (g := fun sk : List (List (Fin 256)) × List (Fin 256) =>
      [Op.fieldList (ascii "skip_poly") width sk.1, .challenge (ascii "skip_r") dw sk.2])
      (σ := [.fieldList (ascii "skip_poly") width, .challenge (ascii "skip_r") dw])
      (fun _ => rfl) hk,
    shape_option_isSome (g := fun cs : List (List (Fin 256)) =>
      [Op.fieldList (ascii "claimed_val") width cs]) (σ := [.fieldList (ascii "claimed_val") width])
      (fun _ => rfl) hcl, hc, hp, hr, he]
  rfl

theorem Tail.shape_eq {width dw : ℕ} {t t' : Tail} (h : t.form = t'.form) :
    (t.ops width dw).map Op.shape = (t'.ops width dw).map Op.shape := by
  simp only [Tail.form, Prod.mk.injEq] at h
  obtain ⟨hc, he, hf, hp, ho⟩ := h
  simp only [Tail.ops, List.map_append,
    shape_option_isSome (g := fun r : List (Fin 256) => [Op.message (ascii "claims_root") r])
      (σ := [.message (ascii "claims_root")]) (fun _ => rfl) hc,
    PoolEval.shape_eq he, Fold.shape_eq hf,
    shape_flatMap_eq (f := ProductLevel.ops width dw) (key := ProductLevel.form)
      (fun hxy => ProductLevel.shape_eq hxy) hp,
    shape_option_eq (g := Outer.ops width dw) (key := Outer.form) (fun hxy => Outer.shape_eq hxy)
      ho]

/-- The verifier's whole transcript is determined by its stream. The prefix decodes against values
decoded before each block (`prefixOps_append_inj`), and every later list has a length the
verifier fixes from the program and the prefix before reading it, refusing a proof whose list
differs (`TableZerocheck.form`, `Tail.form`): two transcripts with one prefix have one form
(`hf`), and the rest decodes against one shape. -/
theorem scheduleOps_eq_of_encode {width dw : ℕ} {c c' : Committed} {γ β γ' β' : List (Fin 256)}
    {buses buses' : List LookupBus} {hRoot hRoot' : Option (List (Fin 256))}
    {tables tables' : List TableZerocheck} {tail tail' : Tail}
    (hs : (c.ops width).map Op.shape = (c'.ops width).map Op.shape)
    (hh : hRoot.isSome = hRoot'.isSome)
    (hw : ∀ b ∈ buses, b.WellFormed) (hw' : ∀ b ∈ buses', b.WellFormed)
    (hf : prefixOps width dw c γ β buses hRoot = prefixOps width dw c' γ' β' buses' hRoot' →
      tables.map TableZerocheck.form = tables'.map TableZerocheck.form ∧ tail.form = tail'.form)
    (hv : ∀ o ∈ scheduleOps width dw c γ β buses hRoot tables tail, o.Valid)
    (hv' : ∀ o ∈ scheduleOps width dw c' γ' β' buses' hRoot' tables' tail', o.Valid)
    (h : encode (scheduleOps width dw c γ β buses hRoot tables tail) =
      encode (scheduleOps width dw c' γ' β' buses' hRoot' tables' tail')) :
    scheduleOps width dw c γ β buses hRoot tables tail =
      scheduleOps width dw c' γ' β' buses' hRoot' tables' tail' := by
  simp only [scheduleOps, zerocheckOps, List.append_assoc, encode_append] at h hv hv' ⊢
  obtain ⟨hp, hrest⟩ := prefixOps_append_inj hs hh hw hw'
    (fun o ho => hv o (List.mem_append_left _ ho)) (fun o ho => hv' o (List.mem_append_left _ ho))
    h
  have hforms := hf hp
  have hshape : (tables.flatMap (TableZerocheck.ops width dw) ++ tail.ops width dw).map Op.shape =
      (tables'.flatMap (TableZerocheck.ops width dw) ++ tail'.ops width dw).map Op.shape := by
    rw [List.map_append, List.map_append,
      shape_flatMap_eq (f := TableZerocheck.ops width dw) (key := TableZerocheck.form)
        (fun hxy => TableZerocheck.shape_eq hxy) hforms.1, Tail.shape_eq hforms.2]
  obtain ⟨hr, -⟩ := encode_append_inj (s := []) (s' := []) hshape
    (fun o ho => hv o (List.mem_append_right _ ho))
    (fun o ho => hv' o (List.mem_append_right _ ho)) (by simpa [encode_append] using hrest)
  rw [hp, hr]

/-- Every challenge past the committed part binds the operations before it. Two transcripts whose
committed parts have one shape, and whose whole shape the verifier fixes from the program, the
configuration and the committed part (`hshape`), agree on every operation before the `k`-th once
their streams agree up to it. The committed part holds no challenge, and γ follows it
(`Committed.no_challenge`, `take_committed_prefixOps`, `committed_eq_of_encode`). -/
theorem scheduleOps_take_eq_of_encode {width dw : ℕ} {c c' : Committed}
    {γ β γ' β' : List (Fin 256)} {buses buses' : List LookupBus}
    {hRoot hRoot' : Option (List (Fin 256))} {tables tables' : List TableZerocheck}
    {tail tail' : Tail}
    (hs : (c.ops width).map Op.shape = (c'.ops width).map Op.shape)
    (hshape : c.ops width = c'.ops width →
      (scheduleOps width dw c γ β buses hRoot tables tail).map Op.shape =
        (scheduleOps width dw c' γ' β' buses' hRoot' tables' tail').map Op.shape)
    (hv : ∀ o ∈ scheduleOps width dw c γ β buses hRoot tables tail, o.Valid)
    (hv' : ∀ o ∈ scheduleOps width dw c' γ' β' buses' hRoot' tables' tail', o.Valid)
    {k : ℕ} (hk : (c.ops width).length ≤ k)
    (h : encode ((scheduleOps width dw c γ β buses hRoot tables tail).take k) =
      encode ((scheduleOps width dw c' γ' β' buses' hRoot' tables' tail').take k)) :
    (scheduleOps width dw c γ β buses hRoot tables tail).take k =
      (scheduleOps width dw c' γ' β' buses' hRoot' tables' tail').take k := by
  obtain ⟨rest, hops⟩ : ∃ rest, scheduleOps width dw c γ β buses hRoot tables tail =
      c.ops width ++ rest :=
    ⟨_, by simp only [scheduleOps, zerocheckOps, prefixOps, List.append_assoc]; rfl⟩
  obtain ⟨rest', hops'⟩ : ∃ rest', scheduleOps width dw c' γ' β' buses' hRoot' tables' tail' =
      c'.ops width ++ rest' :=
    ⟨_, by simp only [scheduleOps, zerocheckOps, prefixOps, List.append_assoc]; rfl⟩
  have hlen : (c.ops width).length = (c'.ops width).length := by
    simpa using congrArg List.length hs
  have hk' : (c'.ops width).length ≤ k := by
    rw [← hlen]
    exact hk
  have hc : c.ops width = c'.ops width := by
    have h2 := h
    rw [hops, hops', List.take_append, List.take_append, List.take_of_length_le hk,
      List.take_of_length_le hk', encode_append, encode_append] at h2
    exact (encode_append_inj hs (fun o ho => hv o (by rw [hops]; exact List.mem_append_left _ ho))
      (fun o ho => hv' o (by rw [hops']; exact List.mem_append_left _ ho)) h2).1
  exact take_eq_of_encode (hshape hc) hv hv' k h

/-- The pool eval's η is drawn after every table's zerocheck, the claims root under zero knowledge,
and the batch's marker: what precedes it is exactly these. -/
theorem take_eta (width dw : ℕ) (c : Committed) (γ β : List (Fin 256)) (buses : List LookupBus)
    (hRoot : Option (List (Fin 256))) (tables : List TableZerocheck) (tail : Tail) :
    let ops := scheduleOps width dw c γ β buses hRoot tables tail
    let before := zerocheckOps width dw c γ β buses hRoot tables ++
      (tail.claimsRoot.map fun r => [Op.message (ascii "claims_root") r]).getD [] ++
      [.message (ascii "eval_batch_start") []]
    ops.take before.length = before ∧
      ops[before.length]? = some (.challenge (ascii "eval_eta") dw tail.poolEval.eta) := by
  intro ops before
  have hops : ops = before ++ .challenge (ascii "eval_eta") dw tail.poolEval.eta ::
      ((tail.poolEval.ops width dw).drop 2 ++ tail.fold.ops width dw ++
        tail.products.flatMap (ProductLevel.ops width dw) ++
        (tail.outer.map (Outer.ops width dw)).getD []) := by
    simp [ops, before, scheduleOps, Tail.ops, PoolEval.ops, List.append_assoc]
  rw [hops]
  exact ⟨by simp, by simp⟩

/-- The fold's λ is drawn after everything before it, the masters of the data polynomials and of
the masks last: what precedes it is exactly these. -/
theorem take_lambda (width dw : ℕ) (c : Committed) (γ β : List (Fin 256))
    (buses : List LookupBus) (hRoot : Option (List (Fin 256))) (tables : List TableZerocheck)
    (tail : Tail) :
    let ops := scheduleOps width dw c γ β buses hRoot tables tail
    let before := zerocheckOps width dw c γ β buses hRoot tables ++
      (tail.claimsRoot.map fun r => [Op.message (ascii "claims_root") r]).getD [] ++
      [.message (ascii "eval_batch_start") [], .challenge (ascii "eval_eta") dw tail.poolEval.eta] ++
      tail.poolEval.rho.map (.challenge (ascii "eval_rho") dw) ++
      tail.poolEval.rmix.map (.challenge (ascii "eval_rmix") dw) ++
      tail.poolEval.sumcheck.ops width dw ++
      [.fieldList (ascii "eval_masters") width tail.poolEval.masters,
        .fieldList (ascii "eval_masks") width tail.poolEval.maskMasters]
    ops.take before.length = before ∧
      ops[before.length]? = some (.challenge (ascii "fold_lambda") dw tail.fold.lambda) := by
  intro ops before
  have hops : ops = before ++ .challenge (ascii "fold_lambda") dw tail.fold.lambda ::
      ((tail.fold.ops width dw).tail ++ tail.products.flatMap (ProductLevel.ops width dw) ++
        (tail.outer.map (Outer.ops width dw)).getD []) := by
    simp [ops, before, scheduleOps, Tail.ops, PoolEval.ops, Fold.ops, List.append_assoc]
  rw [hops]
  exact ⟨by simp, by simp⟩

end Hekate.Transcript
