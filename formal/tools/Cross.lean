-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

import CrossData
import Hekate.Air.SatCheck
import Hekate.Join
import Hekate.Preimage
import Hekate.Transcript.Schedule

/-!
# The cross-check

`lake env lean --run tools/Cross.lean data data/*.txt`, from `formal/` after `lake build`, holds
the model to hekate's code on the cases `formal_cross` writes, each program read from the bytes
its id hashes. `Sat` must agree with preflight on each kind of rule and with the verifier on every
proof, and `scheduleOps` must give the operations the verifier records. Any feature no case of
`data` reaches fails the run, and no theorem rests on the run, which Lean's interpreter decides.
-/

open Hekate Hekate.Transcript CrossData

namespace Cross

/-- An operation as the verifier records it, with its kind, its label and its count or value. -/
structure Rec where
  kind : Char
  label : String
  n : ℕ
deriving BEq, Inhabited

instance : ToString Rec := ⟨fun r => s!"{r.kind} {r.label} {r.n}"⟩

/-- A break: its edits, preflight's verdict on each kind of rule, and the verifier's verdict on
a proof of the broken traces under each configuration, with the check that refused it. -/
structure Break where
  name : String
  verdict : List Bool
  edits : Array (ℕ × ℕ × ℕ × ℕ)
  proofs : Array (String × Bool × String)

/-- The configuration of a run, its values in the order `bind_statement` absorbs them. -/
structure Settings where
  zeroKnowledge : Bool
  numQueries : ℕ
  logInvRate : ℕ
  foldArityLog : ℕ
  earlyStopVars : ℕ
  merkleArityLog : ℕ
  fixedTree : Bool
  outerQueries : ℕ
deriving BEq, Repr

structure Run where
  name : String
  settings : Settings
  ops : Array Rec

structure Case where
  name : String := ""
  digest : ℕ := 0
  preimage : List (Fin 256) := []
  heights : List ℕ := []
  inputs : List ℕ := []
  tables : Array (Array (Array ℕ)) := #[]
  widths : Array ℕ := #[]
  breaks : Array Break := #[]
  runs : Array Run := #[]

/-! ## Reading a case -/

def pushOp (c : Case) (o : Rec) : Except String Case := do
  if c.runs.isEmpty then throw "operation before any config"
  return { c with runs := c.runs.modify (c.runs.size - 1) fun r => { r with ops := r.ops.push o } }

def parseCase (text : String) : Except String Case := do
  let mut c : Case := {}
  for line in ← lines text do
    match (line.splitOn " ").filter (· ≠ "") with
    | ["case", n] => c := { c with name := n }
    | ["digest", w] => c := { c with digest := ← parseNat w }
    | ["preimage", b] => c := { c with preimage := ← parseBytes b }
    | "heights" :: hs => c := { c with heights := ← hs.mapM parseNat }
    | "public" :: ps => c := { c with inputs := ← ps.mapM parseHex }
    | ["table", i, w] =>
      unless (← parseNat i) = c.tables.size do throw s!"table {i} out of order"
      c := { c with tables := c.tables.push #[], widths := c.widths.push (← parseNat w) }
    | "col" :: cells =>
      if c.tables.isEmpty then throw "column before any table"
      let cells := (← cells.mapM parseHex).toArray
      c := { c with tables := c.tables.modify (c.tables.size - 1) (·.push cells) }
    | ["break", n, a, b, d, e] =>
      c := { c with breaks := c.breaks.push ⟨n, [a, b, d, e].map (· == "1"), #[], #[]⟩ }
    | ["edit", t, col, row, v] =>
      if c.breaks.isEmpty then throw "edit before any break"
      let e := (← parseNat t, ← parseNat col, ← parseNat row, ← parseHex v)
      let breaks := c.breaks.modify (c.breaks.size - 1) fun b => { b with edits := b.edits.push e }
      c := { c with breaks }
    | "proof" :: n :: verdict =>
      if c.breaks.isEmpty then throw "proof before any break"
      let proof ← match verdict with
        | ["1"] => pure (n, true, "")
        | ["0", check] => pure (n, false, check)
        | _ => throw s!"unreadable line '{line}'"
      let breaks := c.breaks.modify (c.breaks.size - 1) fun b =>
        { b with proofs := b.proofs.push proof }
      c := { c with breaks }
    | ["config", n, z, q, l, a, e, m, f, o] =>
      let settings : Settings := ⟨z == "1", ← parseNat q, ← parseNat l, ← parseNat a,
        ← parseNat e, ← parseNat m, f == "1", ← parseNat o⟩
      c := { c with runs := c.runs.push ⟨n, settings, #[]⟩ }
    | ["op", k, l] => c := ← pushOp c ⟨k.front, l, 0⟩
    | ["op", k, l, v] => c := ← pushOp c ⟨k.front, l, ← parseNat v⟩
    | _ => throw s!"unreadable line '{line}'"
  unless c.tables.map (·.size) == c.widths do
    throw s!"tables of {c.tables.map (·.size)} columns under headers declaring {c.widths}"
  return c

/-! ## `Sat` against preflight -/

def cellsOf (tables : Array (Array (Array ℕ))) : Array (Array (Array GF256)) :=
  tables.map (·.map (·.map Coords.ofNat))

def traceOf (cells : Array (Array (Array GF256))) : ℕ → ℕ → ℕ → GF256 :=
  fun t c r => ((cells[t]?.bind (·[c]?)).bind (·[r]?)).getD 0

/-- Each table with its trace, height and public inputs, the main table first. -/
def placedTables (π : Program) (h : Heights) (pub : List GF256) (T : ℕ → ℕ → ℕ → GF256) :
    List (Table × (ℕ → ℕ → GF256) × ℕ × List GF256) :=
  (π.main, T 0, h.main, pub) ::
    π.chiplets.zipIdx.map fun (t, i) => (t, T (i + 1), h.chiplets.getD i 0, [])

/-- A cell of row `r` as preflight reads it (`hekate_sdk::preflight::evaluate_air_row`).
A pinned cell of the row reads its shape's value, the last pin of its column deciding,
and every other cell reads the trace. -/
def preflightRead (t : Table) (V : ℕ → ℕ → GF256) (n r : ℕ) (cell : ProgramCell) : GF256 :=
  match cell.nextRow, (t.fixed.filter (·.col = cell.col)).getLast? with
  | false, some f => f.shape.valueAtRow r n
  | _, _ => ProgramCell.read V (2 ^ n) r cell

/-- Whether every root vanishes on every row as preflight reads it. Where every pin holds, this is `rulesCheck`.
A broken pin leaves the rules reading its shape, and preflight reports the pin alone. -/
def rulesKind (t : Table) (P : ℕ → ℕ → GF256) (n : ℕ) : Bool :=
  (List.range (2 ^ n)).all fun r =>
    let vs := t.ast.valuesNat fun c => Coords.toNat (preflightRead t (t.virtualTrace P) n r c)
    t.ast.roots.all fun i => vs[i]?.getD 0 == 0

/-- Whether constraints, boundaries, fixed columns and buses hold, preflight's four verdicts. -/
def kinds (π : Program) (h : Heights) (pub : List GF256) (T : ℕ → ℕ → ℕ → GF256) : List Bool :=
  let ts := placedTables π h pub T
  [ts.all fun (t, P, n, _) => rulesKind t P n,
    ts.all fun (t, P, n, p) => t.boundariesCheck P n p,
    ts.all fun (t, P, n, _) => t.fixedCheck P n,
    π.permutationCheck h T && π.lookupCheck h T]

def checkTraces (c : Case) (π : Program) (h : Heights) : Except String Unit := do
  unless c.tables.size = π.chiplets.length + 1 do
    throw s!"{c.name}: {c.tables.size} traces for {π.chiplets.length + 1} tables"
  for (t, i) in (π.main :: π.chiplets).zipIdx do
    let n := (h.main :: h.chiplets).getD i 0
    let cols := c.tables[i]!
    unless cols.size = t.layout.length ∧ cols.all (·.size = 2 ^ n) do
      throw s!"{c.name}: trace {i} is not {t.layout.length} columns of {2 ^ n} rows"
  let pub := c.inputs.map Coords.ofNat
  let T := traceOf (cellsOf c.tables)
  unless π.satCheck h pub T do throw s!"{c.name}: Sat refuses the honest traces"
  for b in c.breaks do
    let mut tables := c.tables
    for (t, col, row, v) in b.edits do
      let some cell := (tables[t]?.bind (·[col]?)).bind (·[row]?)
        | throw s!"{c.name}: break {b.name} edits table {t} column {col} row {row}, no such cell"
      if cell = v then
        throw s!"{c.name}: break {b.name} sets table {t} column {col} row {row} to its own value"
      tables := tables.modify t (·.modify col (·.set! row v))
    let T := traceOf (cellsOf tables)
    let ts := placedTables π h pub T
    unless ts.all fun (t, P, n, _) => t.typesCheck P n do
      throw s!"{c.name}: break {b.name} writes a cell outside its column's field"
    let model := kinds π h pub T
    unless model == b.verdict do
      throw s!"{c.name}: break {b.name}: the model's verdict {model}, preflight's {b.verdict}"
    unless b.proofs.map (·.1) == c.runs.map (·.name) do
      throw s!"{c.name}: break {b.name} proved under {b.proofs.map (·.1)}, the runs are \
        {c.runs.map (·.name)}"
    let sat := π.satCheck h pub T
    for (config, accepted, check) in b.proofs do
      unless accepted == sat do
        throw s!"{c.name}: break {b.name}: Sat {if sat then "holds" else "fails"}, and the \
          verifier {if accepted then "accepts" else "refuses"} its proof under {config}"
      if check == "program" || check == "malformed" then
        throw s!"{c.name}: break {b.name}: the verifier refuses its proof under {config} as \
          {check}, before it reads a rule"

/-! ## The schedule against the recorded transcript -/

/-- The digest width the cross-check reads, the default hasher's.
A case recorded under another width is refused. -/
def digestBytes : ℕ := 32

/-- `Transcript::challenge_indices` reads an index from every eight
bytes of a digest and squeezes the next digest when they run out. -/
def expand (ops : Array Rec) : List Rec :=
  ops.toList.flatMap fun o => match o.kind with
    | 'i' => List.replicate ((o.n + digestBytes / 8 - 1) / (digestBytes / 8)) ⟨'c', o.label, 0⟩
    | _ => [o]

def text (l : List (Fin 256)) : String := String.ofList (l.map fun b => Char.ofNat b.val)

def Op.rec : Op → Rec
  | .message l _ => ⟨'m', text l, 0⟩
  | .u64 l v => ⟨'u', text l, v⟩
  | .field l _ _ => ⟨'f', text l, 0⟩
  | .fieldList l _ es => ⟨'l', text l, es.length⟩
  | .challenge l _ _ => ⟨'c', text l, 0⟩

abbrev P := StateT (List Rec) (Except String)

def isNext (kind : Char) (label : String) : P Bool := do
  match ← get with
  | o :: _ => return o.kind == kind && o.label == label
  | [] => return false

def next (kind : Char) (label : String) : P ℕ := do
  match ← get with
  | o :: rest =>
    unless o.kind == kind && o.label == label do
      throw s!"expected {kind} {label}, read {o}"
    set rest
    return o.n
  | [] => throw s!"expected {kind} {label}, read the end"

def takeAll (kind : Char) (label : String) : P (List ℕ) := do
  let mut out := #[]
  repeat
    if ← isNext kind label then out := out.push (← next kind label) else break
  return out.toList

def optional (kind : Char) (label : String) : P (Option (List (Fin 256))) := do
  if ← isNext kind label then
    let _ ← next kind label
    return some []
  return none

def blanks (n : ℕ) : List (List (Fin 256)) := List.replicate n []

def pin : P Pin := do
  let col ← next 'u' "chiplet_bnd_col"
  let row ← next 'u' "chiplet_bnd_row"
  match ← next 'u' "chiplet_bnd_kind" with
  | 0 => return ⟨col, row, .publicInput (← next 'u' "chiplet_bnd_pub")⟩
  | 1 =>
    let _ ← next 'f' "chiplet_bnd_const"
    return ⟨col, row, .constant []⟩
  | k => throw s!"boundary pin of kind {k}"

def pins : P (List Pin) := do
  let mut out := #[]
  repeat
    if ← isNext 'u' "chiplet_bnd_col" then out := out.push (← pin) else break
  return out.toList

def statement : P Statement := do
  let _ ← next 'm' "program_id"
  let numColumns ← next 'u' "num_columns"
  let numRows ← next 'u' "num_rows"
  let zk ← next 'u' "zero_knowledge"
  let numQueries ← next 'u' "num_queries"
  let logInvRate ← next 'u' "log_inv_rate"
  let foldArityLog ← next 'u' "fold_arity_log"
  let earlyStopVars ← next 'u' "early_stop_vars"
  let merkleArityLog ← next 'u' "merkle_arity_log"
  let fixedTree ← next 'u' "fixed_tree"
  let outerQueries ← next 'u' "outer_queries"
  let mainRowBytes ← next 'u' "main_row_bytes"
  let publicInputs ← next 'l' "public_input"
  return { programId := [], numColumns, numRows, zeroKnowledge := zk == 1, numQueries,
           logInvRate, foldArityLog, earlyStopVars, merkleArityLog,
           fixedTree := fixedTree == 1, outerQueries, mainRowBytes,
           publicInputs := blanks publicInputs, pins := ← pins }

def chipletHeader : P ChipletHeader := do
  let _ ← next 'm' "chiplet_name"
  let numRows ← next 'u' "chiplet_num_rows"
  let numCols ← next 'u' "chiplet_num_cols"
  let rowBytes ← next 'u' "chiplet_row_bytes"
  return ⟨[], numRows, numCols, rowBytes, ← pins⟩

def committed : P Committed := do
  let s ← statement
  let mut chiplets := #[]
  repeat
    if ← isNext 'm' "chiplet_name" then chiplets := chiplets.push (← chipletHeader) else break
  let fixedRoot ← optional 'm' "fixed_root"
  let _ ← next 'm' "trace_root"
  let padRoot ← optional 'm' "pad_root"
  return ⟨[], s, chiplets.toList, fixedRoot, [], padRoot⟩

def lookups : P (List LookupBus) := do
  let count ← next 'u' "lookup_bus_count"
  let heights ← (List.range count).mapM fun _ => do
    let _ ← next 'm' "lookup_bus_id"
    next 'u' "lookup_bus_n_max"
  heights.mapM fun nMax => do
    let _ ← next 'm' "lookup_bus_id"
    return ⟨[], nMax, blanks (← takeAll 'c' "r_bus").length⟩

def rounds : P (List (List (List (Fin 256)) × List (Fin 256))) := do
  let mut out := #[]
  repeat
    if ← isNext 'l' "round_poly" then
      let n ← next 'l' "round_poly"
      let _ ← next 'c' "challenge_r"
      out := out.push (blanks n, [])
    else break
  return out.toList

def sumcheck : P Sumcheck := do
  let rs ← rounds
  let _ ← next 'f' "final_val"
  return ⟨rs, []⟩

def zerocheck : P TableZerocheck := do
  let sums ← next 'u' "logup_claim_count"
  for _ in [0:sums] do
    let _ ← next 'f' "logup_claim_sum"
  let _ ← next 'c' "alpha"
  let point ← takeAll 'c' "r_zerocheck"
  let skip ← if ← isNext 'l' "skip_poly" then do
      let n ← next 'l' "skip_poly"
      let _ ← next 'c' "skip_r"
      pure (some (blanks n, []))
    else pure none
  let rs ← rounds
  let _ ← next 'f' "final_val"
  let hs ← next 'u' "logup_h_count"
  for _ in [0:hs] do
    let _ ← next 'f' "logup_h_eval"
  let claims ← if ← isNext 'l' "claimed_val" then do
      pure (some (blanks (← next 'l' "claimed_val")))
    else pure none
  return ⟨blanks sums, [], blanks point.length, skip, rs, [], blanks hs, claims⟩

def poolEval : P PoolEval := do
  let _ ← next 'm' "eval_batch_start"
  let _ ← next 'c' "eval_eta"
  let rho ← takeAll 'c' "eval_rho"
  let rmix ← takeAll 'c' "eval_rmix"
  let sc ← sumcheck
  let masters ← next 'l' "eval_masters"
  let masks ← next 'l' "eval_masks"
  return ⟨[], blanks rho.length, blanks rmix.length, sc, blanks masters, blanks masks⟩

def fold : P Fold := do
  let _ ← next 'c' "fold_lambda"
  let mut done := #[]
  let mut steps := #[]
  repeat
    if ← isNext 'l' "fold_round" then
      let n ← next 'l' "fold_round"
      let _ ← next 'c' "fold_challenge"
      steps := steps.push (blanks n, [])
    else if ← isNext 'm' "fold_round_root" then
      let _ ← next 'm' "fold_round_root"
      done := done.push (⟨steps.toList, []⟩ : FoldRound)
      steps := #[]
    else break
  let final ← next 'l' "fold_final_layer"
  let queries ← takeAll 'c' "fold_query"
  return ⟨[], done.toList, steps.toList, blanks final, blanks queries.length⟩

def products : P (List ProductLevel) := do
  let mut out := #[]
  repeat
    if ← isNext 'l' "product_sums" then
      let n ← next 'l' "product_sums"
      let _ ← next 'c' "product_tau"
      out := out.push ⟨some (blanks n, []), ← sumcheck⟩
    else if (← isNext 'l' "round_poly") || (← isNext 'f' "final_val") then
      out := out.push ⟨none, ← sumcheck⟩
    else break
  return out.toList

def outer : P Outer := do
  let _ ← next 'm' "aux_root"
  let rData ← takeAll 'c' "outer_r_data"
  let wData ← next 'l' "outer_w_data"
  let rMask ← takeAll 'c' "outer_r_mask"
  let wMask ← next 'l' "outer_w_mask"
  let rLin ← takeAll 'c' "outer_r_lin"
  let linear ← next 'l' "outer_q"
  let rQuad ← takeAll 'c' "outer_r_quad"
  let quadratic ← next 'l' "outer_p0"
  let columns ← takeAll 'c' "outer_idx"
  return ⟨[], blanks rData.length, blanks wData, blanks rMask.length, blanks wMask,
    blanks rLin.length, blanks linear, blanks rQuad.length, blanks quadratic,
    blanks columns.length⟩

def tail : P Tail := do
  let claimsRoot ← optional 'm' "claims_root"
  let pe ← poolEval
  let f ← fold
  let ps ← products
  let o ← if ← isNext 'm' "aux_root" then some <$> outer else pure none
  return ⟨claimsRoot, pe, f, ps, o⟩

/-- The schedule's arguments, read off the recording; `scheduleOps` alone then decides whether
the recording is its transcript. -/
structure Parsed where
  committed : Committed
  buses : List LookupBus
  hRoot : Option (List (Fin 256))
  tables : List TableZerocheck
  tail : Tail

def schedule : P Parsed := do
  let c ← committed
  let _ ← next 'c' "bus_gamma"
  let _ ← next 'c' "bus_beta"
  let buses ← lookups
  let hRoot ← optional 'm' "logup_h_root"
  let tables ← (List.range (c.chiplets.length + 1)).mapM fun _ => zerocheck
  let t ← tail
  if let o :: _ := ← get then throw s!"{o} past the last draw"
  return ⟨c, buses, hRoot, tables, t⟩

def pinOf (b : BoundaryConstraint) : ℕ × ℕ × Option ℕ :=
  (b.col, b.row, match b.target with | .publicInput i => some i | .constant _ => none)

def Pin.key (p : Pin) : ℕ × ℕ × Option ℕ :=
  (p.col, p.row, match p.target with | .publicInput i => some i | .constant _ => none)

/-- `ConstraintAst::max_degree`, the largest degree of a root, where a cell has degree one, a constant degree zero,
a product the sum of its factors' degrees and any other node the largest degree among its children.
The code's sum saturates at `usize::MAX`, past every degree `TableShape::unleveled` admits. -/
def maxDegree (ast : ConstraintAst GF256) : ℕ :=
  let degrees := ast.arena.foldl (fun (done : Array ℕ) e =>
    let d := fun i => done[i]?.getD 0
    done.push (match e with
      | .cell _ => 1
      | .const _ => 0
      | .add a b => max (d a) (d b)
      | .mul a b => d a + d b
      | .scale _ a => d a
      | .sum cs => (cs.map d).foldl max 0)) #[]
  (ast.roots.map fun r => degrees[r]?.getD 0).foldl max 0

/-- A table's bus columns, as `permutation::columns::bus_columns` lays them out at the sumcheck
degree `TableShape::unleveled` derives. A `Lookup` spec takes a column of its own, and two
`Permutation` specs share one when the degree leaves room for two fractions. -/
def busColumns (t : Table) : ℕ :=
  let degree := max (maxDegree t.ast + 1)
    (max (if t.boundaries.isEmpty then 0 else 2) (if t.buses.isEmpty then 0 else 3))
  let perColumn := max 1 (min 2 (degree - 2))
  let step := fun ((count, waiting) : ℕ × Bool) ((_, s) : String × BusSpec) =>
    match s.kind, waiting with
    | .lookup, _ => (count + 1, waiting)
    | .permutation, true => (count, false)
    | .permutation, false => (count + 1, perColumn > 1)
  (t.buses.foldl step (0, false)).1

/-- The `h` values a bus column reports, one for each B128 plane
of an element of GF(2²⁵⁶) (`TableShape::h_columns`). -/
def hPlanes : ℕ := 2

/-- Whether the fixed tree commits a polynomial, which some table's overlay pin
or rank clock puts in it; `FixedTree::new` derives no root without one. -/
def fixedPolynomial (π : Program) (h : Heights) : Bool :=
  (π.main :: π.chiplets).any (fun t => t.fixed.any fun f => decide f.shape.Overlay) ||
    (π.placed h).any fun p => !p.spec.rankSlots.isEmpty

def checkRun (c : Case) (π : Program) (h : Heights) (r : Run) : Except String Parsed := do
  let recorded := expand r.ops
  let parsed ← match schedule.run recorded with
    | .ok (p, _) => pure p
    | .error e => throw s!"{c.name} {r.name}: {e}"
  let model := (scheduleOps 32 digestBytes parsed.committed [] [] parsed.buses parsed.hRoot
    parsed.tables parsed.tail).map Op.rec
  unless model.head? == some ⟨'m', "hekate-transcript-v2", 0⟩ do
    throw s!"{c.name} {r.name}: the schedule does not open on the domain header"
  unless model.tail == recorded do
    let i := ((model.tail.zip recorded).findIdx? fun (a, b) => a != b).getD
      (min model.tail.length recorded.length)
    throw s!"{c.name} {r.name}: operation {i}: the schedule gives {model.tail[i]?}, the \
      verifier records {recorded[i]?}"
  let s := parsed.committed.statement
  let zk := r.settings.zeroKnowledge
  let fail (what : String) : Except String Unit := throw s!"{c.name} {r.name}: {what}"
  let absorbed : Settings := ⟨s.zeroKnowledge, s.numQueries, s.logInvRate, s.foldArityLog,
    s.earlyStopVars, s.merkleArityLog, s.fixedTree, s.outerQueries⟩
  unless absorbed == r.settings do
    fail s!"the statement absorbs {repr absorbed}, the run's configuration is {repr r.settings}"
  unless s.numColumns = π.main.virtualLayout.length do
    fail "num_columns is not the main table's virtual columns"
  unless s.numRows = 2 ^ h.main do fail "num_rows is not the main table's height"
  unless s.publicInputs.length = c.inputs.length do fail "public_input does not count the inputs"
  unless parsed.committed.chiplets.map (·.numRows) = h.chiplets.map (2 ^ ·) do
    fail "chiplet headers are not the chiplets' heights"
  unless parsed.committed.chiplets.map (·.numCols) = π.chiplets.map (·.virtualLayout.length) do
    fail "chiplet headers do not count the chiplets' virtual columns"
  unless s.pins.map Pin.key = π.main.boundaries.map pinOf do
    fail "the statement's pins are not the main table's boundaries"
  unless parsed.committed.chiplets.map (·.pins.map Pin.key) =
      π.chiplets.map (·.boundaries.map pinOf) do
    fail "chiplet pins are not the chiplets' boundaries"
  unless parsed.buses.map (·.nMax) = (π.lookupBuses h).map (·.2) do
    fail "lookup heights are not the program's lookup buses in the order of their ids"
  unless parsed.buses.all fun b => b.point.length = Nat.log2 b.nMax do
    fail "a lookup point does not have log₂ of its bus's height in coordinates"
  let tables := π.chiplets.zip h.chiplets ++ [(π.main, h.main)]
  unless parsed.tables.length = tables.length do
    fail s!"{parsed.tables.length} zerochecks for {tables.length} tables"
  for ((z, t, n), i) in (parsed.tables.zip tables).zipIdx do
    unless z.point.length = n do
      fail s!"zerocheck {i} draws {z.point.length} coordinates for {n} variables"
    unless z.claimedSums.length = busColumns t ∧ z.hEvals.length = hPlanes * busColumns t do
      fail s!"zerocheck {i} carries {z.claimedSums.length} claimed sums and {z.hEvals.length} \
        h values for {busColumns t} bus columns"
  let fold := parsed.tail.fold
  unless (fold.last :: fold.rounds.map (·.steps)).all (·.length = s.foldArityLog) do
    fail "a fold round does not take fold_arity_log steps"
  let draws := r.ops.toList.filter (·.kind == 'i')
  let queries : List Rec := ⟨'i', "fold_query", s.numQueries⟩ ::
    if zk then [⟨'i', "outer_idx", s.outerQueries⟩] else []
  unless draws == queries do fail s!"index draws {draws}, the configuration gives {queries}"
  unless parsed.committed.fixedRoot.isSome = (s.fixedTree && fixedPolynomial π h) do
    fail "a fixed root absorbed without a fixed polynomial, or missing under the fixed tree"
  unless parsed.committed.padRoot.isSome = zk ∧ parsed.tail.claimsRoot.isSome = zk ∧
      parsed.tail.outer.isSome = zk do
    fail "zero-knowledge parts outside zero knowledge"
  unless parsed.tables.all (·.claims.isSome = !zk) do
    fail "claims in the clear under zero knowledge, or hidden without it"
  unless parsed.tail.poolEval.maskMasters.length = if zk then 2 else 0 do
    fail "the pool eval carries masks other than two under zero knowledge and none without it"
  return parsed

/-! ## Coverage -/

def columnFeature : ColumnType → String
  | .bit => "column bit" | .b8 => "column b8" | .b16 => "column b16"
  | .b32 => "column b32" | .b64 => "column b64" | .b128 => "column b128"

def nodeFeature : ConstraintExpr GF256 → String
  | .cell c => if c.nextRow then "node next-row cell" else "node cell"
  | .const _ => "node const" | .add _ _ => "node add" | .mul _ _ => "node mul"
  | .scale _ _ => "node scale" | .sum _ => "node sum"

def entryKindFeature : EntryKind → String
  | .expandBits _ s => s!"expand bits of {columnFeature s}"
  | .passThrough _ _ => "expand whole"
  | .controlBits _ => "expand control bits"

def entryFeatures (e : ExpansionEntry) : List String :=
  entryKindFeature e.kind :: if e.reuse then ["expand reuse"] else []

def targetFeature : BoundaryTarget → String
  | .publicInput _ => "boundary public input" | .constant _ => "boundary constant"

def shapeFeature : FixedShape → String
  | .lastRow => "fixed last row" | .firstRow => "fixed first row" | .custom _ => "fixed custom"
  | .periodic _ _ => "fixed periodic" | .sparse _ => "fixed sparse" | .dense _ => "fixed dense"
  | .cadence _ _ _ _ => "fixed cadence" | .segments _ => "fixed segments"

def sourceFeature : BusSource → String
  | .column _ => "source column" | .columns _ => "source columns"
  | .rowIndexLeBytes _ => "source row index bytes" | .const _ => "source const"
  | .rowIndexByte _ => "source row index byte" | .phaseColumn _ => "source phase column"
  | .emitRank .request => "source rank request" | .emitRank .response => "source rank response"

def kindFeature : BusKind → String
  | .permutation => "bus permutation" | .lookup => "bus lookup"

def tableFeatures (t : Table) : List String :=
  t.layout.map columnFeature ++ t.ast.arena.toList.map nodeFeature ++
    (t.expander.map fun x => x.entries.flatMap entryFeatures).getD [] ++
    t.boundaries.map (targetFeature ·.target) ++ t.fixed.map (shapeFeature ·.shape) ++
    t.buses.flatMap fun (_, s) => kindFeature s.kind :: s.sources.map sourceFeature ++
      [if s.selector.isSome then "selector pinned" else "selector none"] ++
      if s.recvSelector.isSome then ["receive selector"] else []

def programFeatures (π : Program) (h : Heights) : List String :=
  let ps := π.placed h
  (π.main :: π.chiplets).flatMap tableFeatures ++
    ps.filterMap (fun p => if p.spec.rankSlots = [] then none
      else p.selectorShape.map fun s => s!"rank clock on {shapeFeature s}") ++
    (if ps.any (fun p => p.spec.rankSlots ≠ [] ∧
        (ps.filter fun q => q.busId = p.busId ∧ q.spec.rankSide = p.spec.rankSide).length > 1)
      then ["rank clock with several endpoints on a side"] else []) ++
    (if (h.main :: h.chiplets).eraseDups.length > 1 then ["tables of different heights"] else []) ++
    (if (π.main :: π.chiplets).any (fun t => busColumns t < t.buses.length)
      then ["two fractions in one column"] else []) ++
    (ps.filter (·.spec.kind = .lookup)).filterMap fun p =>
      if (ps.filter fun q => q.busId = p.busId ∧ q.numVars ≠ p.numVars) = [] then none
      else some "lookup across heights"

/-- An operation's kind and label. -/
def opForm : Op → Char × List (Fin 256)
  | .message l _ => ('m', l)
  | .u64 l _ => ('u', l)
  | .field l _ _ => ('f', l)
  | .fieldList l _ _ => ('l', l)
  | .challenge l _ _ => ('c', l)

def formFeature (f : Char × List (Fin 256)) : String := s!"op {f.1} {text f.2}"

/-- Every kind and label of an operation the schedule emits, `scheduleOps_formed`
 proving that no operation falls outside the list. -/
def forms : List (Char × List (Fin 256)) :=
  [('m', ascii "hekate-transcript-v2"), ('m', ascii "program_id"), ('u', ascii "num_columns"),
    ('u', ascii "num_rows"), ('u', ascii "zero_knowledge"), ('u', ascii "num_queries"),
    ('u', ascii "log_inv_rate"), ('u', ascii "fold_arity_log"), ('u', ascii "early_stop_vars"),
    ('u', ascii "merkle_arity_log"), ('u', ascii "fixed_tree"), ('u', ascii "outer_queries"),
    ('u', ascii "main_row_bytes"), ('l', ascii "public_input"), ('u', ascii "chiplet_bnd_col"),
    ('u', ascii "chiplet_bnd_row"), ('u', ascii "chiplet_bnd_kind"),
    ('u', ascii "chiplet_bnd_pub"), ('f', ascii "chiplet_bnd_const"),
    ('m', ascii "chiplet_name"), ('u', ascii "chiplet_num_rows"),
    ('u', ascii "chiplet_num_cols"), ('u', ascii "chiplet_row_bytes"), ('m', ascii "fixed_root"),
    ('m', ascii "trace_root"), ('m', ascii "pad_root"), ('c', ascii "bus_gamma"),
    ('c', ascii "bus_beta"), ('u', ascii "lookup_bus_count"), ('m', ascii "lookup_bus_id"),
    ('u', ascii "lookup_bus_n_max"), ('c', ascii "r_bus"), ('m', ascii "logup_h_root"),
    ('u', ascii "logup_claim_count"), ('f', ascii "logup_claim_sum"), ('c', ascii "alpha"),
    ('c', ascii "r_zerocheck"), ('l', ascii "skip_poly"), ('c', ascii "skip_r"),
    ('l', ascii "round_poly"), ('c', ascii "challenge_r"), ('f', ascii "final_val"),
    ('u', ascii "logup_h_count"), ('f', ascii "logup_h_eval"), ('l', ascii "claimed_val"),
    ('m', ascii "claims_root"), ('m', ascii "eval_batch_start"), ('c', ascii "eval_eta"),
    ('c', ascii "eval_rho"), ('c', ascii "eval_rmix"), ('l', ascii "eval_masters"),
    ('l', ascii "eval_masks"), ('c', ascii "fold_lambda"), ('l', ascii "fold_round"),
    ('c', ascii "fold_challenge"), ('m', ascii "fold_round_root"),
    ('l', ascii "fold_final_layer"), ('c', ascii "fold_query"), ('l', ascii "product_sums"),
    ('c', ascii "product_tau"), ('m', ascii "aux_root"), ('c', ascii "outer_r_data"),
    ('l', ascii "outer_w_data"), ('c', ascii "outer_r_mask"), ('l', ascii "outer_w_mask"),
    ('c', ascii "outer_r_lin"), ('l', ascii "outer_q"), ('c', ascii "outer_r_quad"),
    ('l', ascii "outer_p0"), ('c', ascii "outer_idx")]

/-- Every operation of `ops` has its kind and label among `forms`. -/
def Formed (ops : List Op) : Prop := ∀ o ∈ ops, opForm o ∈ forms

theorem formed_nil : Formed [] := by simp [Formed]

theorem formed_cons {o : Op} {l : List Op} : Formed (o :: l) ↔ opForm o ∈ forms ∧ Formed l := by
  simp [Formed]

theorem formed_append {a b : List Op} : Formed (a ++ b) ↔ Formed a ∧ Formed b := by
  simp only [Formed, List.mem_append]
  exact ⟨fun h => ⟨fun o ho => h o (.inl ho), fun o ho => h o (.inr ho)⟩,
    fun h o ho => ho.elim (h.1 o) (h.2 o)⟩

theorem formed_map {α : Type} {l : List α} {f : α → Op} :
    Formed (l.map f) ↔ ∀ x ∈ l, opForm (f x) ∈ forms := by
  simp [Formed]

theorem formed_flatMap {α : Type} {l : List α} {f : α → List Op} :
    Formed (l.flatMap f) ↔ ∀ x ∈ l, Formed (f x) := by
  simp only [Formed, List.mem_flatMap]
  exact ⟨fun h x hx o ho => h o ⟨x, hx, ho⟩, fun h o ⟨x, hx, ho⟩ => h x hx o ho⟩

theorem formed_getD {α : Type} {x : Option α} {f : α → List Op} :
    Formed ((x.map f).getD []) ↔ ∀ a ∈ x, Formed (f a) := by
  cases x <;> simp [formed_nil]

theorem pin_formed (w : ℕ) (p : Pin) : Formed (p.ops w) := by
  rcases p with ⟨_, _, _ | _⟩ <;> simp [Pin.ops, formed_cons, formed_nil, opForm, forms]

theorem committed_formed (w : ℕ) (c : Committed) : Formed (c.ops w) := by
  simp [Committed.ops, Statement.ops, ChipletHeader.ops, formed_append, formed_cons, formed_nil,
    formed_flatMap, formed_getD, pin_formed, opForm, forms]

theorem zerocheck_formed (w dw : ℕ) (z : TableZerocheck) : Formed (z.ops w dw) := by
  simp [TableZerocheck.ops, TableZerocheck.sumsOps, TableZerocheck.restOps, formed_append,
    formed_cons, formed_nil, formed_map, formed_flatMap, formed_getD, opForm, forms]

theorem sumcheck_formed (w dw : ℕ) (s : Sumcheck) : Formed (s.ops w dw) := by
  simp [Sumcheck.ops, formed_append, formed_cons, formed_nil, formed_flatMap, opForm, forms]

theorem tail_formed (w dw : ℕ) (t : Tail) : Formed (t.ops w dw) := by
  simp [Tail.ops, PoolEval.ops, Fold.ops, FoldRound.ops, foldStepOps, ProductLevel.ops,
    Outer.ops, formed_append, formed_cons, formed_nil, formed_map, formed_flatMap, formed_getD,
    sumcheck_formed, opForm, forms]

theorem scheduleOps_formed (w dw : ℕ) (c : Committed) (γ β : List (Fin 256))
    (buses : List LookupBus) (hRoot : Option (List (Fin 256))) (tables : List TableZerocheck)
    (tail : Tail) : Formed (scheduleOps w dw c γ β buses hRoot tables tail) := by
  simp [scheduleOps, zerocheckOps, prefixOps, lookupOps, heightsOps, pointsOps, formed_append,
    formed_cons, formed_nil, formed_map, formed_flatMap, formed_getD, committed_formed,
    zerocheck_formed, tail_formed, opForm, forms]

def zerocheckOptions : TableZerocheck → List (String × Bool)
  | ⟨_, _, _, skip, _, _, _, claims⟩ =>
    [("skip round", skip.isSome), ("claims in the clear", claims.isSome)]

def productOptions : ProductLevel → List (String × Bool)
  | ⟨sums, _⟩ => [("product sums", sums.isSome)]

/-- Every optional part of a run's schedule and whether it is present, read by a match
on every structure that carries one, which a new field breaks until it is read here. -/
def runOptions : Parsed → List (String × Bool)
  | ⟨⟨_, _, _, fixedRoot, _, padRoot⟩, _, hRoot, tables, ⟨claimsRoot, _, _, products, outer⟩⟩ =>
    [("fixed root", fixedRoot.isSome), ("pad root", padRoot.isSome), ("h root", hRoot.isSome),
      ("claims root", claimsRoot.isSome), ("outer argument", outer.isSome)] ++
      tables.flatMap zerocheckOptions ++ products.flatMap productOptions

def optionNames : List String :=
  ["fixed root", "pad root", "h root", "claims root", "outer argument", "skip round",
    "claims in the clear", "product sums"]

theorem option_mem_optionNames (p : Parsed) : ∀ x ∈ runOptions p, x.1 ∈ optionNames := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, _, tables, ⟨_, _, _, products, _⟩⟩ := p
  intro x hx
  simp only [runOptions, List.mem_append, List.mem_flatMap] at hx
  rcases hx with (hx | ⟨z, -, hx⟩) | ⟨q, -, hx⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [optionNames]
  · obtain ⟨_, _, _, _, _, _, _, _⟩ := z
    simp only [zerocheckOptions, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [optionNames]
  · obtain ⟨_, _⟩ := q
    simp only [productOptions, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    simp [optionNames]

def pinFeature : PinTarget → String
  | .publicInput _ => "pin public input"
  | .constant _ => "pin constant"

def runFeatures (p : Parsed) : List String :=
  let s := p.committed.statement
  let on (b : Bool) (what : String) := s!"{what} {if b then "on" else "off"}"
  let ops := scheduleOps 32 digestBytes p.committed [] [] p.buses p.hRoot p.tables p.tail
  [on s.zeroKnowledge "zero knowledge", on s.fixedTree "fixed tree",
    on (p.committed.chiplets ≠ []) "chiplets", on (p.buses ≠ []) "lookup buses",
    s!"merkle arity log {s.merkleArityLog}"] ++
    (if s.fixedTree && p.committed.fixedRoot.isNone
      then ["fixed tree without fixed polynomial"] else []) ++
    (runOptions p).map (fun (name, present) =>
      s!"{name} {if present then "present" else "absent"}") ++
    ops.map (formFeature ∘ opForm) ++
    (s.pins ++ p.committed.chiplets.flatMap (·.pins)).map (pinFeature ·.target)

def breakFeatures (b : Break) : List String :=
  let broken := (["constraints", "boundaries", "fixed columns", "buses"].zip b.verdict).filterMap
    fun (what, holds) => if holds then none else some s!"break {what}"
  if broken.isEmpty then ["break none"] else broken

def allColumnTypes : List ColumnType := [.bit, .b8, .b16, .b32, .b64, .b128]

theorem mem_allColumnTypes (t : ColumnType) : t ∈ allColumnTypes := by
  cases t <;> simp [allColumnTypes]

/-- One representative of every constructor the features name, each proved complete below. -/
def nodes : List (ConstraintExpr GF256) :=
  [.cell ⟨0, false⟩, .cell ⟨0, true⟩, .const 0, .add 0 0, .mul 0 0, .scale 0 0, .sum []]

theorem feature_mem_nodes (e : ConstraintExpr GF256) : nodeFeature e ∈ nodes.map nodeFeature := by
  cases e with
  | cell c => cases h : c.nextRow <;> simp [nodeFeature, nodes, h]
  | _ => simp [nodeFeature, nodes]

def shapes : List FixedShape :=
  [.lastRow, .firstRow, .custom [], .periodic 0 [], .sparse [], .dense [], .cadence 0 0 0 [],
    .segments []]

theorem feature_mem_shapes (s : FixedShape) : shapeFeature s ∈ shapes.map shapeFeature := by
  cases s <;> simp [shapeFeature, shapes]

def sources : List BusSource :=
  [.column 0, .columns [], .rowIndexLeBytes 0, .const 0, .rowIndexByte 0, .phaseColumn 0,
    .emitRank .request, .emitRank .response]

theorem feature_mem_sources (s : BusSource) : sourceFeature s ∈ sources.map sourceFeature := by
  cases s with
  | emitRank side => cases side <;> simp [sourceFeature, sources]
  | _ => simp [sourceFeature, sources]

def pinTargets : List PinTarget := [.publicInput 0, .constant []]

theorem feature_mem_pinTargets (t : PinTarget) : pinFeature t ∈ pinTargets.map pinFeature := by
  cases t <;> simp [pinFeature, pinTargets]

/-- One representative of every entry kind an expander admits,
`Expandable` keeping bit expansion to B8, B16, B32 and B64. -/
def entryKinds : List EntryKind :=
  [.expandBits 0 .b8, .expandBits 0 .b16, .expandBits 0 .b32, .expandBits 0 .b64,
    .passThrough 0 .bit, .controlBits 0]

theorem feature_mem_entryKinds (k : EntryKind) (hk : k.Expandable) :
    entryKindFeature k ∈ entryKinds.map entryKindFeature := by
  cases k with
  | expandBits n s =>
    simp only [EntryKind.Expandable, List.mem_cons, List.not_mem_nil, or_false] at hk
    exact List.mem_map.mpr ⟨.expandBits 0 s,
      by rcases hk with rfl | rfl | rfl | rfl <;> simp [entryKinds], rfl⟩
  | passThrough n s => exact List.mem_map.mpr ⟨.passThrough 0 .bit, by simp [entryKinds], rfl⟩
  | controlBits n => exact List.mem_map.mpr ⟨.controlBits 0, by simp [entryKinds], rfl⟩

def targets : List BoundaryTarget := [.publicInput 0, .constant 0]

theorem feature_mem_targets (t : BoundaryTarget) : targetFeature t ∈ targets.map targetFeature := by
  cases t <;> simp [targetFeature, targets]

def busKinds : List BusKind := [.permutation, .lookup]

theorem feature_mem_busKinds (k : BusKind) : kindFeature k ∈ busKinds.map kindFeature := by
  cases k <;> simp [kindFeature, busKinds]

def required : List String :=
  allColumnTypes.map columnFeature ++ nodes.map nodeFeature ++
    entryKinds.map entryKindFeature ++ ["expand reuse"] ++ targets.map targetFeature ++
    shapes.map shapeFeature ++ busKinds.map kindFeature ++
    sources.map sourceFeature ++
    ["selector pinned", "selector none", "receive selector"] ++
    [FixedShape.cadence 0 0 0 [], .segments [], .periodic 0 [], .sparse []].map
      (fun s => s!"rank clock on {shapeFeature s}") ++
    ["rank clock with several endpoints on a side", "tables of different heights",
      "lookup across heights", "two fractions in one column"] ++
    ["zero knowledge on", "zero knowledge off", "fixed tree on", "fixed tree off",
      "chiplets on", "chiplets off", "lookup buses on", "lookup buses off", "merkle arity log 1",
      "merkle arity log 2", "fixed tree without fixed polynomial"] ++
    pinTargets.map pinFeature ++ optionNames.flatMap (fun n => [s!"{n} present", s!"{n} absent"]) ++
    forms.map formFeature ++
    ["break none", "break constraints", "break boundaries", "break fixed columns", "break buses"]

/-! ## The run -/

/-- The case `text` records, with the program its preimage decodes to and its heights. -/
def decodeCase (text : String) : Except String (Case × Program × Heights) := do
  let c ← parseCase text
  unless c.digest = digestBytes do
    throw s!"{c.name}: recorded under {c.digest}-byte digests, where the cross-check reads \
      {digestBytes}"
  let some stream := Preimage.decode 32 (by norm_num) c.preimage
    | throw s!"{c.name}: the preimage does not decode"
  let some π := stream.program
    | throw s!"{c.name}: the preimage decodes to no program"
  let some main := c.heights.head? | throw s!"{c.name}: no heights"
  return (c, π, ⟨main, c.heights.tail⟩)

/-- Features the case reaches with its program,
its breaks and its runs, each run held to the schedule. -/
def caseFeatures (c : Case) (π : Program) (h : Heights) : Except String (List String) := do
  let mut features := programFeatures π h ++ c.breaks.toList.flatMap breakFeatures
  for r in c.runs do
    features := features ++ runFeatures (← checkRun c π h r)
  return features

/-- Checks case `text` whole, its traces and breaks against `Sat`, then its runs. -/
def checkCase (text : String) : Except String String := do
  let (c, π, h) ← decodeCase text
  checkTraces c π h
  discard <| caseFeatures c π h
  let count (n : ℕ) (what : String) := s!"{n} {what}{if n = 1 then "" else "s"}"
  return s!"{c.name}: Sat on {count c.tables.size "table"} and {count c.breaks.size "break"}, \
    schedule on {count c.runs.size "config"}"

/-- Refuses the cases of directory `dir` when together they leave some feature of
the model unreached, their runs held to the schedule and their traces left unchecked. -/
def checkCoverage (dir : System.FilePath) : IO (Except String String) := do
  let files := ((← dir.readDir).map (·.path)).filter (·.extension == some "txt")
  let mut features : List String := []
  for file in files.qsort (·.toString < ·.toString) do
    match decodeCase (← IO.FS.readFile file) >>= fun (c, π, h) => caseFeatures c π h with
    | .ok fs => features := features ++ fs
    | .error e => return .error s!"{file}: {e}"
  let missing := required.filter (!features.contains ·)
  unless missing.isEmpty do
    return .error s!"no case reaches {missing}"
  return .ok s!"{files.size} cases reach all {required.length} features"

/-- Checks the case file `path` whole, or the coverage of the cases in directory `path`. -/
def checkUnit (path : System.FilePath) : IO (Except String String) := do
  if ← path.isDir then checkCoverage path
  else return checkCase (← IO.FS.readFile path)

end Cross

def main (args : List String) : IO UInt32 :=
  runChecks Cross.checkUnit args
