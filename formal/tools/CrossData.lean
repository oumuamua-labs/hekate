-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

/-!
# Reading the cross-check's data

The model's cross-check and the Keccak package's both read the cases of `data/` here, which
the `hekate` crate's `formal_cross` test writes. Format changes land in that test and here.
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

end CrossData
