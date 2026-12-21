-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Rows
public import Hekate.Tower.Compute

/-!
# Reading the cross-check's data

The model's cross-check and those of the crate packages read the cases of `data/` here,
which the `hekate` crate's `formal_cross` test writes. Format changes land in that test
and here. Where a package compares a table's roots with its transcriptions' as
polynomials in the cells, `rootPolys` writes them in one normal form.
-/

@[expose] public section

namespace CrossData

/-- The first line of every case, which names the format and its version. -/
def header : String := "hekate-formal-cross 2"

def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def parseHex (s : String) : Except String Nat := do
  if s.isEmpty then throw "empty hex number"
  s.foldl (fun acc c => do
    let a ← acc
    match hexDigit c with
    | some d => pure (16 * a + d)
    | none => throw s!"'{s}' is not a hex number") (pure 0)

def parseNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"'{s}' is not a number"

def parseBytes (s : String) : Except String (List (Fin 256)) := do
  let cs := s.toList.toArray
  if cs.size % 2 ≠ 0 then throw "odd-length byte string"
  let mut out := #[]
  for i in [0:cs.size / 2] do
    match hexDigit cs[2 * i]!, hexDigit cs[2 * i + 1]! with
    | some hi, some lo => out := out.push ⟨(16 * hi + lo) % 256, Nat.mod_lt _ (by decide)⟩
    | _, _ => throw "byte string with a non-hex digit"
  return out.toList

/-- Reads the lines of `text` past its header, blank ones dropped. -/
def lines (text : String) : Except String (List String) := do
  let lines := (text.splitOn "\n").filter (· ≠ "")
  unless lines.head? == some header do throw s!"not a {header} file"
  return lines.tail

/-! ## Roots as polynomials -/

section Roots

open Hekate

/-- A monomial, the sorted indices of the cells it multiplies, cell `(col, next)` at `2·col + next`. -/
abbrev Mono := List ℕ

/-- A polynomial in the cells: monomials in increasing order,
each with the tower coordinates of its nonzero coefficient. -/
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

def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | (m, a) :: p, (n, b) :: q =>
    match compareMono m n with
    | .lt => (m, a) :: polyAdd p ((n, b) :: q)
    | .gt => (n, b) :: polyAdd ((m, a) :: p) q
    | .eq => if a ^^^ b = 0 then polyAdd p q else (m, a ^^^ b) :: polyAdd p q

/-- Sorts the monomials and adds the coefficients of equal ones. -/
def collectTerms (terms : List (Mono × ℕ)) : Poly :=
  ((terms.mergeSort fun s t => compareMono s.1 t.1 != .gt).foldr (fun t acc => polyAdd [t] acc) [])

def polyMul (p q : Poly) : Poly :=
  collectTerms (p.flatMap fun (m, a) => q.map fun (n, b) => (m.merge n (· ≤ ·), mulCoeff a b))

def polyScale (v : ℕ) (p : Poly) : Poly :=
  if v = 0 then [] else p.map fun (m, a) => (m, mulCoeff v a)

/-- Node `e`'s polynomial, its children's read from `done` as `ConstraintExpr.evalNat` reads
their values. -/
def nodePoly (done : Array Poly) : ConstraintExpr GF256 → Poly
  | .cell c => [([2 * c.col + if c.nextRow then 1 else 0], 1)]
  | .const v => polyScale (Coords.toNat v) [([], 1)]
  | .add a b => polyAdd (done[a]?.getD []) (done[b]?.getD [])
  | .mul a b => polyMul (done[a]?.getD []) (done[b]?.getD [])
  | .scale v a => polyScale (Coords.toNat v) (done[a]?.getD [])
  | .sum cs => cs.foldl (fun acc c => polyAdd acc (done[c]?.getD [])) []

/-- The roots' polynomials, sorted. -/
def rootPolys (ast : ConstraintAst GF256) : List Poly :=
  let done := ast.arena.foldl (fun done e => done.push (nodePoly done e)) #[]
  (ast.roots.map fun i => done[i]?.getD []).mergeSort fun p q => comparePoly p q != .gt

end Roots

/-- Checks each input in the order given and prints its verdict,
failing if any input is refused. -/
def runChecks (check : System.FilePath → IO (Except String String)) (inputs : List String) :
    IO UInt32 := do
  if inputs.isEmpty then
    IO.eprintln "usage: lake env lean --run <cross-check> <input>..."
    return 2
  let mut refused := 0
  for input in inputs do
    let verdict ← tryCatch (check ⟨input⟩) fun e => pure (.error e.toString)
    match verdict with
    | .ok text =>
      for line in text.splitOn "\n" do
        IO.println s!"cross-check: {input}: {line}"
    | .error e =>
      IO.eprintln s!"cross-check: {input}: refused: {e}"
      refused := refused + 1
  return if refused = 0 then 0 else 1

end CrossData
