-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

import CrossData
import Hekate.Air.SatCheck
import HekateKeccak.Chiplet
import HekateKeccak.Permutation

/-!
# The cross-check

`lake env lean --run Cross.lean ../../formal/data/keccak.txt`, from this directory after
`lake build`, ties `table_permutes` to the chiplet hekate's code builds. `Permutation.permute`
must take the zero state the case publishes to RustCrypto's answer, the chiplet the id pins
must be `table blocks`, and `Table.holdsCheck` must accept its honest trace.
-/

open Hekate HekateKeccak CrossData

namespace KeccakCross

structure Case where
  digest : ℕ := 0
  preimage : List (Fin 256) := []
  heights : List ℕ := []
  inputs : List ℕ := []
  tables : Array (Array (Array ℕ)) := #[]

/-! ## Reading the case -/

/-- Reads the parts of the case this check needs, and passes over the lines of the model's
cross-check by their first word. -/
def parseCase (text : String) : Except String Case := do
  let mut c : Case := {}
  for line in ← lines text do
    match (line.splitOn " ").filter (· ≠ "") with
    | ["digest", w] => c := { c with digest := ← parseNat w }
    | ["preimage", b] => c := { c with preimage := ← parseBytes b }
    | "heights" :: hs => c := { c with heights := ← hs.mapM parseNat }
    | "public" :: ps => c := { c with inputs := ← ps.mapM parseHex }
    | ["table", i, _] =>
      unless (← parseNat i) = c.tables.size do throw s!"table {i} out of order"
      c := { c with tables := c.tables.push #[] }
    | "col" :: cells =>
      if c.tables.isEmpty then throw "column before any table"
      let cells := (← cells.mapM parseHex).toArray
      c := { c with tables := c.tables.modify (c.tables.size - 1) (·.push cells) }
    | word :: _ =>
      unless ["case", "break", "edit", "proof", "config", "op"].contains word do
        throw s!"unreadable line '{line}'"
    | [] => throw "empty line"
  return c

/-! ## Roots as polynomials -/

/-- A monomial, the sorted indices of the cells it multiplies, cell `(col, next)` at `2·col + next`. -/
abbrev Mono := List ℕ

/-- A polynomial in the cells: monomials in increasing order, each with the tower coordinates of
its nonzero coefficient. -/
abbrev Poly := List (Mono × ℕ)

def compareMono : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => (compare a b).then (compareMono as bs)

def comparePoly : Poly → Poly → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (m, a) :: p, (n, b) :: q => ((compareMono m n).then (compare a b)).then (comparePoly p q)

/-- The product of two coefficients, `mul256` with 1 as its unit. -/
def mulCoeff (a b : ℕ) : ℕ :=
  if a = 1 then b else if b = 1 then a else mul256 a b

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | (m, a) :: p, (n, b) :: q =>
    match compareMono m n with
    | .lt => (m, a) :: add p ((n, b) :: q)
    | .gt => (n, b) :: add ((m, a) :: p) q
    | .eq => if a ^^^ b = 0 then add p q else (m, a ^^^ b) :: add p q

/-- Sorts the monomials and adds the coefficients of equal ones. -/
def collect (terms : List (Mono × ℕ)) : Poly :=
  ((terms.mergeSort fun s t => compareMono s.1 t.1 != .gt).foldr (fun t acc => add [t] acc) [])

def mul (p q : Poly) : Poly :=
  collect (p.flatMap fun (m, a) => q.map fun (n, b) => (m.merge n (· ≤ ·), mulCoeff a b))

def scale (v : ℕ) (p : Poly) : Poly :=
  if v = 0 then [] else p.map fun (m, a) => (m, mulCoeff v a)

/-- Node `e`'s polynomial, its children's read from `done` as `ConstraintExpr.evalNat` reads
their values. -/
def nodePoly (done : Array Poly) : ConstraintExpr GF256 → Poly
  | .cell c => [([2 * c.col + if c.nextRow then 1 else 0], 1)]
  | .const v => scale (Coords.toNat v) [([], 1)]
  | .add a b => add (done[a]?.getD []) (done[b]?.getD [])
  | .mul a b => mul (done[a]?.getD []) (done[b]?.getD [])
  | .scale v a => scale (Coords.toNat v) (done[a]?.getD [])
  | .sum cs => cs.foldl (fun acc c => add acc (done[c]?.getD [])) []

/-- The roots' polynomials, sorted. -/
def rootPolys (ast : ConstraintAst GF256) : List Poly :=
  let done := ast.arena.foldl (fun done e => done.push (nodePoly done e)) #[]
  (ast.roots.map fun i => done[i]?.getD []).mergeSort fun p q => comparePoly p q != .gt

/-! ## The checks -/

/-- The blocks the round selector's cadence counts. -/
def blocksOf (t : Table) : Option ℕ :=
  match t.fixed.find? (·.col = sRound) with
  | some ⟨_, .cadence _ count _ _⟩ => some count
  | _ => none

def compareTable (t : Table) (blocks : ℕ) : Except String Unit := do
  let k := table blocks
  unless t.layout = k.layout do throw s!"the chiplet's physical layout differs from table {blocks}'s"
  unless t.virtualLayout = k.virtualLayout do
    throw s!"the chiplet's virtual layout differs from table {blocks}'s"
  unless t.expander = k.expander do throw s!"the chiplet's expander differs from table {blocks}'s"
  unless t.boundaries = k.boundaries do
    throw s!"the chiplet's boundaries differ from table {blocks}'s"
  unless t.fixed = k.fixed do throw s!"the chiplet's fixed columns differ from table {blocks}'s"
  unless t.buses = k.buses do throw s!"the chiplet's bus differs from table {blocks}'s"
  let ours := rootPolys k.ast
  let theirs := rootPolys t.ast
  unless ours.length = theirs.length do
    throw s!"the chiplet has {theirs.length} roots, table {blocks} {ours.length}"
  for (i, p, q) in (List.range ours.length).zip (ours.zip theirs) do
    unless comparePoly p q = .eq do
      throw s!"sorted root {i} differs: table {blocks}'s has {p.length} monomials, the chiplet's \
        {q.length}"

def check (text : String) : Except String String := do
  let c ← parseCase text
  unless c.digest = 32 do throw s!"recorded under {c.digest}-byte digests, where the check reads 32"
  unless c.inputs.length = 50 do throw s!"{c.inputs.length} public inputs, where the case has 50"
  let (state, answer) := c.inputs.splitAt 25
  unless state.all (· = 0) do throw "the published input is not the zero state"
  let permuted := (Permutation.permute (state.map (BitVec.ofNat 64))).map (·.toNat)
  unless permuted = answer do throw "permute of the zero state differs from the published answer"
  let some stream := Preimage.decode 32 (by norm_num) c.preimage
    | throw "the preimage does not decode"
  let some π := stream.program | throw "the preimage decodes to no program"
  let [t] := π.chiplets | throw s!"{π.chiplets.length} chiplets, where the case calls one"
  let some blocks := blocksOf t | throw "no cadence pins the round selector"
  compareTable t blocks
  let some n := c.heights[1]? | throw "no height for the chiplet"
  let some cols := c.tables[1]? | throw "no trace for the chiplet"
  let P : ℕ → ℕ → GF256 := fun col row => Coords.ofNat ((cols[col]?.bind (·[row]?)).getD 0)
  unless (table blocks).holdsCheck P n [] do throw s!"table {blocks} fails on the honest trace"
  return s!"permute gives the zero state's answer, table {blocks} is the chiplet, and it holds \
    on its trace of {2 ^ n} rows"

end KeccakCross

def main (args : List String) : IO UInt32 := do
  let [file] := args | do
    IO.eprintln "usage: lake env lean --run Cross.lean <case file>"
    return 2
  match KeccakCross.check (← IO.FS.readFile file) with
  | .ok line =>
    IO.println s!"cross-check: {line}"
    return 0
  | .error e =>
    IO.eprintln s!"cross-check: {file}: {e}"
    return 1
