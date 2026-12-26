-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

import CrossData
import Hekate.Air.SatCheck
import Hekate.Preimage
import HekateGadgets

/-!
# The cross-check

This check holds the transcriptions of this package to the hekate code they copy. hekate's test
`formal_cross` records what that code builds, and the check rebuilds it from the transcriptions
and fails on the first difference. `lake env lean --run Cross.lean <record>...` runs it
from this directory after `lake build`, on `../../formal/data/atoms.txt` or `data/modmul.txt`.
-/

open Hekate HekateGadgets.IntArith CrossData

namespace AtomsCross

structure Case where
  digest : ℕ := 0
  preimage : List (Fin 256) := []

/-- Reads the digest width and the preimage, and passes over the other lines of the model's
cross-check by their first word. -/
def parseCase (text : String) : Except String Case := do
  let mut c : Case := {}
  for line in ← lines text do
    match (line.splitOn " ").filter (· ≠ "") with
    | ["digest", w] => c := { c with digest := ← parseNat w }
    | ["preimage", b] => c := { c with preimage := ← parseBytes b }
    | word :: _ =>
      unless ["case", "heights", "public", "table", "col", "break", "edit", "proof", "config",
          "op"].contains word do
        throw s!"unreadable line '{line}'"
    | [] => throw "empty line"
  return c

/-! ## The transcriptions over polynomials -/

/-- A root as a polynomial in the cells, the ring the transcriptions run in here. -/
structure Root where
  poly : Poly

instance : Add Root := ⟨fun p q => ⟨polyAdd p.poly q.poly⟩⟩
instance : Mul Root := ⟨fun p q => ⟨polyMul p.poly q.poly⟩⟩
instance : Zero Root := ⟨⟨[]⟩⟩
instance : One Root := ⟨⟨[([], 1)]⟩⟩

/-- Cell `k` on the current row. -/
def cell (k : ℕ) : Root := ⟨[([2 * k], 1)]⟩

/-- The constant whose tower coordinates hold `v`. -/
def const (v : ℕ) : Root := ⟨polyScale v [([], 1)]⟩

def cells (ks : List ℕ) : List Root := ks.map cell

/-! ## The calls -/

def operandWidth : ℕ := 4
def modulus : ℕ := 13
def factor : ℕ := 11
def vacuousBound : ℕ := 16
def wideWidth : ℕ := 40
def wideModulus : List ℕ := [5, 1]
def power : ℕ := 8

/-- The next `count` cells. -/
def alloc (count : ℕ) : StateM ℕ (List ℕ) :=
  modifyGet fun next => (List.range' next count, next + count)

/-- Names the branch `rangeCheck` takes for bound `limbs` on `n` bits. -/
def rangeBranch (n : ℕ) (limbs : List ℕ) : String :=
  if (List.range' n (32 * limbs.length - n)).any (limbBit limbs) then "vacuous bound"
  else if limbs.length = 1 then "bound of one limb" else "bound of several limbs"

/-- Names the branch `mulConst` takes for constant `c`, by its count of signed digits. -/
def mulBranch (c : ℕ) : String :=
  match (nafDigits c).length with
  | 0 => "constant of no digit"
  | 1 => "constant of one digit"
  | _ => "constant of several digits"

/-- Names the branch `modAdd` takes for modulus `limbs`. -/
def modBranch (limbs : List ℕ) : String :=
  if limbs.length = 1 then "modulus of one limb" else "modulus of several limbs"

/-- Names the branch `schoolbookMul` takes for multiplier bits `b`. -/
def multiplierBranch (b : List Root) : String :=
  if b.length = 1 then "multiplier of one bit" else "multiplier of several bits"

/-- Every branch of the transcriptions that the test's calls must reach. -/
def branches : List String :=
  ["addition", "addition from carry", "subtraction", "vacuous bound", "bound of one limb",
    "bound of several limbs", "constant of no digit", "constant of one digit",
    "constant of several digits", "modulus of one limb", "modulus of several limbs",
    "multiplier of one bit", "multiplier of several bits", "reduction", "packing"]

/-- Roots of the test's calls with the branch each reaches, cells allocated in
`Cells::new`'s order, and the count of cells they read as bits.
The reduction's scratch takes the widths of `ModReductionLayout::new`. -/
def calls : List Root × List String × ℕ :=
  let n := operandWidth
  let times := mulConstLayout n factor
  let stages := schoolbookMulLayout n n
  let reduce := mulConstLayout n modulus
  let one := schoolbookMulLayout n 1
  let parts : StateM ℕ (List (List Root × String)) := do
    let x ← alloc n
    let y ← alloc n
    let carryIn ← alloc 1
    let sum ← alloc n
    let sumCarries ← alloc n
    let sumIn ← alloc n
    let sumInCarries ← alloc n
    let diff ← alloc n
    let diffBorrows ← alloc n
    let below ← alloc (n - 1)
    let vacuous ← alloc (n - 1)
    let timesResult ← alloc times.resultWidth
    let timesResults ← times.scratchResultWidths.mapM alloc
    let timesCarries ← times.scratchCarryWidths.mapM alloc
    let modSum ← alloc n
    let modCarries ← alloc n
    let modBorrows ← alloc n
    let modFlag ← alloc 1
    let modBelow ← alloc (n - 1)
    let pp0 ← alloc stages.pp0Width
    let stageSums ← stages.sumWidths.mapM alloc
    let stageCarries ← stages.carryWidths.mapM alloc
    let product ← alloc stages.productWidth
    let quotient ← alloc n
    let remainder ← alloc n
    let multiple ← alloc reduce.resultWidth
    let multipleResults ← reduce.scratchResultWidths.mapM alloc
    let multipleCarries ← reduce.scratchCarryWidths.mapM alloc
    let reduceCarries ← alloc (max stages.productWidth reduce.resultWidth)
    let reduceBelow ← alloc (n - 1)
    let onePp0 ← alloc one.pp0Width
    let oneProduct ← alloc one.productWidth
    let wideX ← alloc wideWidth
    let wideY ← alloc wideWidth
    let wideBelow ← alloc (wideWidth - 1)
    let wideSum ← alloc wideWidth
    let wideCarries ← alloc wideWidth
    let wideBorrows ← alloc wideWidth
    let wideFlag ← alloc 1
    let wideModBelow ← alloc (wideWidth - 1)
    let timesPower ← alloc (mulConstLayout n power).resultWidth
    let timesZero ← alloc (mulConstLayout n 0).resultWidth
    let count ← get
    let word := cell (32 * ((count + 31) / 32))
    return [
      (addCarryChain (cells x) (cells y) (cells sum) (cells sumCarries), "addition"),
      (addCarryChainWithCarryIn ((cells carryIn).headD 0) (cells x) (cells y) (cells sumIn)
        (cells sumInCarries), "addition from carry"),
      (subBorrowChain (cells x) (cells y) (cells diff) (cells diffBorrows), "subtraction"),
      (rangeCheck (cells x) (cells below) [modulus], rangeBranch n [modulus]),
      (rangeCheck (cells y) (cells vacuous) [vacuousBound], rangeBranch n [vacuousBound]),
      (rangeCheck (cells wideX) (cells wideBelow) wideModulus, rangeBranch wideWidth wideModulus),
      (mulConst (cells x) (cells timesResult) (timesResults.map cells) (timesCarries.map cells)
        factor, mulBranch factor),
      (mulConst (cells x) (cells timesPower) [] [] power, mulBranch power),
      (mulConst (cells x) (cells timesZero) [] [] 0, mulBranch 0),
      (modAdd (cells x) (cells y) (cells modSum) (cells modCarries) (cells modBorrows)
        ((cells modFlag).headD 0) (cells modBelow) [modulus], modBranch [modulus]),
      (modAdd (cells wideX) (cells wideY) (cells wideSum) (cells wideCarries) (cells wideBorrows)
        ((cells wideFlag).headD 0) (cells wideModBelow) wideModulus, modBranch wideModulus),
      (schoolbookMul (cells x) (cells y) (cells product) (cells pp0) (stageSums.map cells)
        (stageCarries.map cells), multiplierBranch (cells y)),
      (modReduction (cells product) (cells quotient) (cells remainder) (cells multiple)
        (multipleResults.map cells) (multipleCarries.map cells) (cells reduceCarries)
        (cells reduceBelow) modulus, "reduction"),
      (schoolbookMul (cells x) (cells carryIn) (cells oneProduct) (cells onePp0) [] [],
        multiplierBranch (cells carryIn)),
      ([bitPacking const word (cells x)], "packing")]
  let (ps, count) := parts.run 0
  (ps.flatMap (·.1), ps.map (·.2), count)

/-! ## The check -/

/-- The atoms' calls must reach every branch, their roots must be the recorded table's as
polynomials in the cells, and every cell they read as bit must be one of its bit columns. -/
def check (text : String) : Except String String := do
  let c ← parseCase text
  unless c.digest = 32 do throw s!"recorded under {c.digest}-byte digests, where the check reads 32"
  let some stream := Preimage.decode 32 (by norm_num) c.preimage
    | throw "the preimage does not decode"
  let some π := stream.program | throw "the preimage decodes to no program"
  let t := π.main
  let (roots, reached, count) := calls
  for b in branches do
    unless reached.contains b do throw s!"the test's calls reach no {b}"
  for k in List.range count do
    unless t.virtualLayout[k]? = some .bit do throw s!"cell {k}, read as bit, is no bit column"
  unless t.virtualLayout[32 * ((count + 31) / 32)]? = some .b32 do
    throw "the packed word is no B32 column"
  let ours := (roots.map Root.poly).mergeSort fun p q => comparePoly p q != .gt
  let theirs := rootPolys t.ast
  unless ours.length = theirs.length do
    throw s!"the table has {theirs.length} roots, the atoms {ours.length}"
  for (i, p, q) in (List.range ours.length).zip (ours.zip theirs) do
    unless comparePoly p q = .eq do
      throw s!"sorted root {i} differs: the atoms' has {p.length} monomials, the table's \
        {q.length}"
  return s!"the table's {theirs.length} roots are the atoms', over {count} bit cells"

end AtomsCross

namespace ModmulCross

open HekateGadgets.Modmul

def recordHeader : String := "hekate-formal-modmul 1"

structure CallCount where
  count : ℕ
  rows : Option ℕ
  fixed : Array FixedColumn := #[]

structure TableLines where
  layout : List ColumnType := []
  virtualLayout : List ColumnType := []
  entries : Option (List Preimage.Entry) := none
  boundaries : ℕ := 0
  buses : List (String × BusSpec) := []
  roots : ℕ := 0
  plans : Array ℕ := #[]
  sums : Array ℕ := #[]

structure ParamSet where
  params : Params
  lines : Option TableLines := none
  counts : Array CallCount := #[]

/-! ## Reading the record -/

def readType : String → Except String ColumnType
  | "bit" => pure .bit
  | "b8" => pure .b8
  | "b16" => pure .b16
  | "b32" => pure .b32
  | "b64" => pure .b64
  | "b128" => pure .b128
  | w => throw s!"no column type '{w}'"

def readRuns : List String → Except String (List ColumnType)
  | [] => pure []
  | ty :: n :: rest => do
    return List.replicate (← parseNat n) (← readType ty) ++ (← readRuns rest)
  | [w] => throw s!"run of '{w}' with no count"

def readEntry : List String → Except String Preimage.Entry
  | ["expandBits", n, ty] => do return .expandBits (← parseNat n) (← readType ty)
  | ["passThrough", n, ty] => do return .passThrough (← parseNat n) (← readType ty)
  | ["controlBits", n] => do return .controlBits (← parseNat n)
  | ["reusePassThrough", s, n, ty] => do
    return .reusePassThrough (← parseNat s) (← parseNat n) (← readType ty)
  | ["reuseExpandBits", s, n, ty] => do
    return .reuseExpandBits (← parseNat s) (← parseNat n) (← readType ty)
  | ws => throw s!"unreadable entry '{" ".intercalate ws}'"

def readColumn : String → Except String (Option ℕ)
  | "-" => pure none
  | w => do return some (← parseNat w)

def readSource (w : String) : Except String BusSource :=
  match w.splitOn ":" with
  | ["column", c] => do return .column (← parseNat c)
  | ["emitRank", "request"] => pure (.emitRank .request)
  | ["emitRank", "response"] => pure (.emitRank .response)
  | _ => throw s!"unreadable source '{w}'"

def readBus : List String → Except String (String × BusSpec)
  | busId :: kind :: selector :: recv :: sources => do
    let kind ← match kind with
      | "permutation" => pure BusKind.permutation
      | "lookup" => pure .lookup
      | k => throw s!"no bus kind '{k}'"
    let spec : BusSpec := {
      kind
      sources := ← sources.mapM readSource
      selector := ← readColumn selector
      recvSelector := ← readColumn recv }
    return (busId, spec)
  | ws => throw s!"unreadable bus '{" ".intercalate ws}'"

def readValues (ws : List String) : Except String (List GF256) :=
  ws.mapM fun w => do return Coords.ofNat (← parseHex w)

def readFixed : List String → Except String FixedColumn
  | col :: "cadence" :: stride :: count :: origin :: vs => do
    let shape := .cadence (← parseNat stride) (← parseNat count) (← parseNat origin)
      (← readValues vs)
    return ⟨← parseNat col, shape⟩
  | [col, "segments"] => do return ⟨← parseNat col, .segments []⟩
  | ws => throw s!"unreadable fixed column '{" ".intercalate ws}'"

def readSegment : List String → Except String CadenceSegment
  | stride :: count :: origin :: vs => do
    return ⟨← parseNat stride, ← parseNat count, ← parseNat origin, ← readValues vs⟩
  | ws => throw s!"unreadable segment '{" ".intercalate ws}'"

def readParams : List String → Except String Params
  | name :: busId :: words :: digit :: limb :: perRow :: degree :: modulus => do
    let modulus ← match modulus with
      | ["public"] => pure Modulus.onBus
      | ["unreduced"] => pure Modulus.unreduced
      | "fixed" :: ws => Modulus.fixed <$> ws.mapM parseHex
      | _ => throw s!"unreadable modulus of {name}"
    return ⟨name, busId, ← parseNat words, ← parseNat digit, ← parseNat limb,
      ← parseNat perRow, ← parseNat degree, modulus⟩
  | ws => throw s!"unreadable parameters '{" ".intercalate ws}'"

def withLines (s : ParamSet) (f : TableLines → Except String TableLines) :
    Except String ParamSet := do
  return { s with lines := some (← f (s.lines.getD {})) }

def withLastCount (s : ParamSet) (f : CallCount → Except String CallCount) :
    Except String ParamSet := do
  let some c := s.counts.back? | throw "fixed column before any call count"
  return { s with counts := s.counts.pop.push (← f c) }

def readLine (s : ParamSet) : List String → Except String ParamSet
  | "layout" :: rs => withLines s fun d => do return { d with layout := ← readRuns rs }
  | "virtual" :: rs => withLines s fun d => do return { d with virtualLayout := ← readRuns rs }
  | ["expander", "some"] => withLines s fun d => pure { d with entries := some [] }
  | ["expander", "none"] => withLines s fun d => pure { d with entries := none }
  | "entry" :: ws => withLines s fun d => do
    let some es := d.entries | throw "entry after 'expander none'"
    return { d with entries := some (es ++ [← readEntry ws]) }
  | ["boundaries", n] => withLines s fun d => do return { d with boundaries := ← parseNat n }
  | "bus" :: ws => withLines s fun d => do return { d with buses := d.buses ++ [← readBus ws] }
  | ["roots", n] => withLines s fun d => do return { d with roots := ← parseNat n }
  | ["plan", h] => withLines s fun d => do return { d with plans := d.plans.push (← parseHex h) }
  | ["sum", h] => withLines s fun d => do return { d with sums := d.sums.push (← parseHex h) }
  | ["calls", n, "rows", r] => do
    return { s with counts := s.counts.push ⟨← parseNat n, some (← parseNat r), #[]⟩ }
  | "calls" :: n :: "rejected" :: _ => do
    return { s with counts := s.counts.push ⟨← parseNat n, none, #[]⟩ }
  | "fixed" :: ws => withLastCount s fun c => do
    return { c with fixed := c.fixed.push (← readFixed ws) }
  | "segment" :: ws => withLastCount s fun c => do
    let some f := c.fixed.back? | throw "segment before any fixed column"
    let .segments segs := f.shape | throw "segment after fixed column of another shape"
    return { c with fixed := c.fixed.pop.push ⟨f.col, .segments (segs ++ [← readSegment ws])⟩ }
  | ws => throw s!"unreadable line '{" ".intercalate ws}'"

def readRecord (text : String) : Except String (Array ParamSet) := do
  let ls := (text.splitOn "\n").filter (· ≠ "")
  unless ls.head? == some recordHeader do throw s!"first line is not '{recordHeader}'"
  let mut sets : Array ParamSet := #[]
  for line in ls.tail do
    match (line.splitOn " ").filter (· ≠ "") with
    | "params" :: ws => sets := sets.push { params := ← readParams ws }
    | ws =>
      let some s := sets.back? | throw s!"'{line}' before any parameter set"
      sets := sets.pop.push (← readLine s ws)
  return sets

/-! ## The roots at a pseudo-random point -/

/-- `word` of hekate's `formal_cross` test. -/
def mix (salt row : ℕ) : ℕ :=
  let x := ((row + 1) * 0x9E3779B97F4A7C15 + salt * 0xD1B54A32D192ED03) % 2 ^ 64
  (x <<< 23 ||| x >>> 41) % 2 ^ 64

def pseudo (salt index : ℕ) : ℕ := mix salt index + 2 ^ 64 * mix (salt + 1) index

def tables16 : Option (Array ℕ × Array ℕ) := Id.run do
  let mut exp : Array ℕ := Array.mkEmpty 65535
  let mut log : Array ℕ := Array.replicate 65536 65535
  let mut x := 1
  for i in [0:65535] do
    if log[x]?.getD 0 ≠ 65535 then return none
    exp := exp.push x
    log := log.set! x i
    x := mul16 x 264
  if x ≠ 1 then return none
  return some (exp, log)

def mul16T (exp log : Array ℕ) (a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0 else (exp[(log[a]?.getD 0 + log[b]?.getD 0) % 65535]?).getD 0

def mul128T (exp log : Array ℕ) : ℕ → ℕ → ℕ :=
  mulStep (mulStep (mulStep (mul16T exp log) (Coords.width GF16) (Coords.toNat τ16))
    (Coords.width GF32) (Coords.toNat τ32)) (Coords.width GF64) (Coords.toNat τ64)

/-- `mul256`, through `mul` where both operands lie below 2¹²⁸ and it equals `mul128`. -/
def mulLow (mul : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  if a < 2 ^ 128 ∧ b < 2 ^ 128 then mul a b else mul256 a b

def evalLow (mul : ℕ → ℕ → ℕ) (read : ProgramCell → ℕ) (done : Array ℕ) :
    ConstraintExpr GF256 → ℕ
  | .mul a b => mulLow mul (done[a]?.getD 0) (done[b]?.getD 0)
  | .scale v a => mulLow mul (Coords.toNat v) (done[a]?.getD 0)
  | e => e.evalNat read done

def rootSums (t : Table) : Array ℕ :=
  let mul := match tables16 with
    | some (exp, log) => mul128T exp log
    | none => mul128
  let read (c : ProgramCell) := pseudo (if c.nextRow then 2 else 0) c.col
  let values := t.ast.arena.foldl (fun done e => done.push (evalLow mul read done e)) #[]
  let roots := t.ast.roots.toArray.map fun i => values[i]?.getD 0
  (Array.range ((roots.size + 63) / 64)).map fun k =>
    (List.range 64).foldl (init := 0) fun acc j =>
      match roots[64 * k + j]? with
      | some v => acc ^^^ mul256 (pseudo 4 (64 * k + j)) v
      | none => acc

/-! ## The plan -/

def planPrime : ℕ := 2 ^ 61 - 1

def planBase : ℕ := mix 6 0 % planPrime

def feed (h x : ℕ) : ℕ := (h * planBase + x) % planPrime

def feedCoords (h v : ℕ) : ℕ := [0, 32, 64, 96].foldl (fun h s => feed h (v / 2 ^ s % 2 ^ 32)) h

def feedCell (h : ℕ) (c : Cell) : ℕ := feed (feed h c.col) (if c.next then 1 else 0)

def feedLin (h : ℕ) (l : Lin) : ℕ :=
  l.terms.foldl (fun h (c, k) => feedCoords (feedCell h c) k)
    (feed (feedCoords h l.constant) l.terms.length)

def feedFactor (h : ℕ) (f : Factor) : ℕ :=
  match f.step with
  | .const v => feedCoords (feed (feedCell h f.bit) 0) v
  | .cell c => feedCell (feed (feedCell h f.bit) 1) c

def feedRoot (h : ℕ) (r : Root) : ℕ :=
  let h := feedLin h r.out
  match r.form with
  | .linear => feed h 0
  | .product lins factors =>
    factors.foldl feedFactor
      (feed (lins.foldl feedLin (feed (feed h 1) lins.length)) factors.length)
  | .select gate on off => feedLin (feedLin (feedCell (feed h 2) gate) on) off

/-- Hashes of the plan, 64 roots each, folded as `PlanHash` of hekate's `formal_cross` test. -/
def planHashes (roots : List Root) : Array ℕ :=
  let rs := roots.toArray
  (Array.range ((rs.size + 63) / 64)).map fun k =>
    (rs.extract (64 * k) (64 * k + 64)).foldl feedRoot 0

def linCells (l : Lin) : List Cell := l.terms.map (·.1)

def rootCells (r : Root) : List Cell :=
  linCells r.out ++ match r.form with
    | .linear => []
    | .product lins factors =>
      lins.flatMap linCells ++ factors.flatMap fun f =>
        f.bit :: match f.step with
          | .cell c => [c]
          | .const _ => []
    | .select gate on off => gate :: linCells on ++ linCells off

def kindTests : List (String × (List Root → Bool)) :=
  let steps (rs : List Root) := rs.flatMap fun r => match r.form with
    | .product _ factors => factors.map (·.step)
    | _ => []
  [("linear root", fun rs => rs.any (·.form matches .linear)),
   ("product", fun rs => rs.any (·.form matches .product ..)),
   ("select", fun rs => rs.any (·.form matches .select ..)),
   ("constant step", fun rs => (steps rs).any (· matches .const _)),
   ("cell step", fun rs => (steps rs).any (· matches .cell _)),
   ("cell on the next row", fun rs => rs.any fun r => (rootCells r).any (·.next))]

def rootKinds (roots : List Root) : List String :=
  kindTests.filterMap fun (name, test) => if test roots then some name else none

/-! ## The check -/

def presets : List Params :=
  [rsa2048, rsa3072, rsa4096, pallasP, pallasQ, product64, product768, product7040]

def checkLines (t : Table) (d : TableLines) : Except String Unit := do
  unless t.layout = d.layout do throw "the physical layout differs"
  unless t.virtualLayout = d.virtualLayout do throw "the virtual layout differs"
  unless t.expander = d.entries.map fun es => (⟨Preimage.compile 0 es⟩ : Expander) do
    throw "the expander differs"
  unless t.boundaries.length = d.boundaries do
    throw s!"{d.boundaries} boundaries, where the transcription has {t.boundaries.length}"
  unless t.buses = d.buses do throw "the bus differs"
  unless t.ast.roots.length = d.roots do
    throw s!"{d.roots} roots, where the transcription has {t.ast.roots.length}"

def checkRoots (t : Table) (d : TableLines) : Except String Unit := do
  let ours := rootSums t
  unless ours.size = d.sums.size do
    throw s!"{d.sums.size} sums of roots, where the transcription gives {ours.size}"
  for (k, a, b) in (List.range ours.size).zip (ours.toList.zip d.sums.toList) do
    unless a = b do throw s!"sums of roots {64 * k} to {64 * k + 63} differ"

def checkPlan (roots : List Root) (d : TableLines) : Except String Unit := do
  let ours := planHashes roots
  unless ours.size = d.plans.size do
    throw s!"{d.plans.size} plan lines, where the transcription gives {ours.size}"
  for (k, a, b) in (List.range ours.size).zip (ours.toList.zip d.plans.toList) do
    unless a = b do throw s!"plans of roots {64 * k} to {64 * k + 63} differ"

/-- Refuses a preset whose parameters differ from hekate's,
and lists the root kinds of every other set whose sums the record holds. -/
def screenSet (s : ParamSet) : Except String (List String) := do
  let p := s.params
  if let some q := presets.find? (·.name = p.name) then
    unless q = p do throw s!"the transcription's preset {q.name} differs from hekate's"
    return []
  unless s.lines.any (!·.sums.isEmpty) do return []
  let some g := Geometry.new p | throw "Geometry.new refuses the parameters"
  let (_, _, roots) := build g (Consts.new g)
  return rootKinds roots

def checkSet (s : ParamSet) : Except String Unit := do
  let p := s.params
  let mut rooted := false
  for c in s.counts do
    match c.rows with
    | none =>
      if (table p c.count).isSome then
        throw s!"table built for {c.count} calls, which hekate's code refuses"
    | some rows =>
      let some g := Geometry.new p | throw "Geometry.new refuses the parameters"
      unless tableRows g c.count = some rows do
        throw s!"{c.count} calls take other rows than hekate's {rows}"
      let some t := table p c.count | throw s!"{c.count} calls make no table"
      unless t.fixed = c.fixed.toList do throw s!"the fixed columns of {c.count} calls differ"
      let some d := s.lines | throw "call count with rows and no table lines"
      checkLines t d
      unless rooted do
        let (_, _, roots) := build g (Consts.new g)
        checkPlan roots d
        unless d.sums.isEmpty do checkRoots t d
        rooted := true
  if s.lines.isSome && !rooted then throw "table lines with no call count that has rows"

/-- `table` must refuse where hekate's code refuses and elsewhere match its layout,
expander, bus, fixed columns, plan and root values at one pseudo-random point. -/
def check (text : String) : Except String String := do
  let sets ← readRecord text
  for q in presets do
    unless sets.any (·.params.name = q.name) do throw s!"the record has no preset {q.name}"
  let indexed := (List.range sets.size).zip sets.toList
  let within (i : ℕ) (s : ParamSet) (e : String) : String :=
    s!"parameter set {i} ({s.params.name}, {s.params.words} words): {e}"
  let mut covered : List String := []
  for (i, s) in indexed do
    match screenSet s with
    | .ok kinds => covered := covered ++ kinds
    | .error e => throw (within i s e)
  for (kind, _) in kindTests do
    unless covered.contains kind do throw s!"no evaluated set has {kind}"
  for (i, s) in indexed do
    if let .error e := checkSet s then throw (within i s e)
  let counts := sets.toList.flatMap (·.counts.toList)
  let built := counts.countP (·.rows.isSome)
  return s!"table is hekate's modmul table on {built} call counts of {sets.size} parameter \
    sets, and refuses the {counts.length - built} that hekate's code refuses"

end ModmulCross

def main (args : List String) : IO UInt32 :=
  runChecks (fun file => do
    let text ← IO.FS.readFile file
    return if text.startsWith ModmulCross.recordHeader then ModmulCross.check text
      else AtomsCross.check text) args
