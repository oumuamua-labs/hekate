-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

import Lean

/-!
# The fingerprint walk

Writes each definition the `NAME`s reach and the statement of each theorem it names, one line per
distinct subterm, for `tools/fingerprints.py` to freeze by SHA-256. Binder names and metadata are
dropped, and binder kinds, universe levels and every digit of each literal are kept.
-/

open Lean System

/-- An expression compared by `Expr.equal`. `BEq Expr` ignores binder kinds, and a cache keyed
by it would give an implicit binder the line of an explicit one. -/
structure Exact where
  expr : Expr

instance : BEq Exact := ⟨fun a b => a.expr.equal b.expr⟩

instance : Hashable Exact := ⟨fun a => a.expr.hash⟩

/-- State of the walk, which numbers each subterm and level it writes
and holds the lines and named constants since the last declaration. -/
structure Walk where
  exprs : Std.HashMap Exact Nat := {}
  levels : Std.HashMap Level Nat := {}
  written : Nat := 0
  lines : Array String := #[]
  named : Array Name := #[]

/-- Writes `line` and gives its number, by which later lines name it. -/
def emit (line : String) : StateM Walk Nat :=
  modifyGet fun w => (w.written, { w with written := w.written + 1, lines := w.lines.push line })

def hexBytes (bytes : ByteArray) : String :=
  bytes.foldl (fun s b => (s.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))) ""
where
  digit (d : Nat) : Char := Char.ofNat (if d < 10 then 48 + d else 87 + d)

/-- Spells each name as one token no other name shares, string components
in hexadecimal UTF-8 after `s` and numbers after `n`, joined by dots. -/
def nameToken : Name → String
  | .anonymous => "-"
  | .str .anonymous s => "s" ++ hexBytes s.toUTF8
  | .num .anonymous k => s!"n{k}"
  | .str p s => nameToken p ++ ".s" ++ hexBytes s.toUTF8
  | .num p k => nameToken p ++ s!".n{k}"

def flag (b : Bool) : Nat :=
  if b then 1 else 0

def binderTag : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

partial def level (u : Level) : StateM Walk Nat := do
  if let some i := (← get).levels[u]? then
    return i
  let i ← match u with
    | .zero => emit "Z"
    | .succ v => do emit s!"S @{← level v}"
    | .max v w => do emit s!"M @{← level v} @{← level w}"
    | .imax v w => do emit s!"I @{← level v} @{← level w}"
    | .param n => emit s!"P {nameToken n}"
    | .mvar id => emit s!"V {nameToken id.name}"
  modify fun w => { w with levels := w.levels.insert u i }
  return i

partial def term (e : Expr) : StateM Walk Nat := do
  if let some i := (← get).exprs[(⟨e⟩ : Exact)]? then
    return i
  let i ← match e with
    | .bvar k => emit s!"b {k}"
    | .fvar id => emit s!"f {nameToken id.name}"
    | .mvar id => emit s!"m {nameToken id.name}"
    | .sort u => do emit s!"s @{← level u}"
    | .const n us => do
      modify fun w => { w with named := w.named.push n }
      let refs ← us.mapM level
      emit (" ".intercalate (s!"c {nameToken n}" :: refs.map (s!"@{·}")))
    | .app f a => do emit s!"a @{← term f} @{← term a}"
    | .lam _ t b bi => do emit s!"l {binderTag bi} @{← term t} @{← term b}"
    | .forallE _ t b bi => do emit s!"p {binderTag bi} @{← term t} @{← term b}"
    | .letE _ t v b _ => do emit s!"t @{← term t} @{← term v} @{← term b}"
    | .lit (.natVal n) => emit s!"n {n}"
    | .lit (.strVal s) => emit s!"x h{hexBytes s.toUTF8}"
    | .mdata _ inner => term inner
    | .proj s k inner => do emit s!"j {nameToken s} {k} @{← term inner}"
  modify fun w => { w with exprs := w.exprs.insert ⟨e⟩ i }
  return i

/-- Writes the line of any declaration but theorem or quotient, and gives the constants
it stands for beyond its terms, such as the constructors of inductive types. -/
def declaration (ci : ConstantInfo) : StateM Walk (Option (String × List Name)) := do
  let levels := ci.levelParams.length
  let names (ns : List Name) := s!"{ns.length}" :: ns.map nameToken
  match ci with
  | .defnInfo v =>
    return some (s!"D {levels} {v.safety.ctorIdx} @{← term v.type} @{← term v.value}", [])
  | .opaqueInfo v =>
    return some (s!"O {levels} {flag v.isUnsafe} @{← term v.type} @{← term v.value}", [])
  | .axiomInfo v => return some (s!"A {levels} {flag v.isUnsafe} @{← term v.type}", [])
  | .inductInfo v =>
    let head := s!"T {levels} {v.numParams} {v.numIndices} {flag v.isUnsafe} @{← term v.type}"
    return some (" ".intercalate (head :: names v.ctors ++ names v.all), v.ctors ++ v.all)
  | .ctorInfo v =>
    let line := s!"C {levels} {nameToken v.induct} {v.cidx} {v.numParams} {v.numFields} \
      {flag v.isUnsafe} @{← term v.type}"
    return some (line, [v.induct])
  | .recInfo v =>
    let mut parts := s!"R {levels}" :: names v.all ++ [s!"{v.numParams} {v.numIndices} \
      {v.numMotives} {v.numMinors} {flag v.k} {flag v.isUnsafe} @{← term v.type}",
      s!"{v.rules.length}"]
    for rule in v.rules do
      parts := parts ++ [s!"{nameToken rule.ctor} {rule.nfields} @{← term rule.rhs}"]
    return some (" ".intercalate parts, v.all)
  | .thmInfo _ | .quotInfo _ => return none

/-- Writes each named theorem's statement line, whose kind tells it from unsafe or opaque stand-ins. -/
def statement (ci : ConstantInfo) : StateM Walk String := do
  let kind : Nat := match ci with
    | .thmInfo _ => 0
    | .defnInfo v => 1 + v.safety.ctorIdx
    | .opaqueInfo v => if v.isUnsafe then 5 else 6
    | .axiomInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => 7
  return s!"K {kind} {ci.levelParams.length} @{← term ci.type}"

/-- A theorem, or a definition whose type is a proposition. -/
def isProof (ci : ConstantInfo) : MetaM Bool :=
  match ci with
  | .thmInfo _ => return true
  | .defnInfo _ | .opaqueInfo _ => Meta.isProp ci.type
  | .axiomInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => return false

/-- Writes each declaration the pending names reach and counts them, proofs in `stated` as statements.
Names outside the packages `own` accepts, other proofs and names seen before are passed over. -/
partial def reach (own : Name → Bool) (stated : NameSet) (out : IO.FS.Stream) :
    List Name → NameSet → Walk → Nat → MetaM Nat
  | [], _, _, count => return count
  | name :: rest, seen, walk, count => do
    if seen.contains name || !own name then
      return ← reach own stated out rest seen walk count
    let some ci := (← getEnv).toKernelEnv.find? name
      | throwError "'{name}' is named but not declared"
    let seen := seen.insert name
    let entry : StateM Walk (Option (String × List Name)) :=
      if !(← isProof ci) then declaration ci
      else if stated.contains name then (fun line => some (line, [])) <$> statement ci
      else pure none
    match entry.run walk with
    | (none, walk) => reach own stated out rest seen walk count
    | (some (line, also), walk) =>
      out.putStr (String.join (walk.lines.toList.map (· ++ "\n")) ++ s!"# {line}\n= {name}\n")
      let pending := walk.named.toList ++ also ++ rest
      reach own stated out pending seen { walk with lines := #[], named := #[] } (count + 1)

/-- The declarations a `NAME` argument stands for, and the package it sits in. -/
def resolve (arg : Name) : MetaM (List Name × Name) := do
  let env ← getEnv
  let modules := env.header.moduleNames.filter (arg.isPrefixOf ·)
  match env.find? arg, modules.isEmpty with
  | some _, false => throwError "'{arg}' names both a declaration and a module"
  | none, true => throwError "'{arg}' names neither a declaration nor a loaded module"
  | some _, true =>
    let some idx := env.getModuleIdxFor? arg
      | throwError "'{arg}' is declared in no loaded module"
    return ([arg], env.header.moduleNames[idx.toNat]!.getRoot)
  | none, false =>
    let members := env.constants.fold (init := #[]) fun acc name ci =>
      match env.getModuleIdxFor? name with
      | some idx => if arg.isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push ci else acc
      | none => acc
    let defs ← members.filterM fun ci => return !(← isProof ci)
    return (defs.toList.map (·.name), arg.getRoot)

/-- Writes each declaration the arguments reach. -/
def protect (args : List Name) (out : IO.FS.Stream) : MetaM Unit := do
  let env ← getEnv
  let resolved ← args.mapM resolve
  let roots := (resolved.flatMap (·.1)).toArray.qsort (·.toString < ·.toString)
  let packages := resolved.map (·.2)
  let own : Name → Bool := fun name =>
    match env.getModuleIdxFor? name with
    | some idx => packages.contains env.header.moduleNames[idx.toNat]!.getRoot
    | none => false
  let named ← args.filterM fun arg => do
    match env.find? arg with
    | some ci => isProof ci
    | none => pure false
  let stated := named.foldl NameSet.insert {}
  if (← reach own stated out roots.toList {} {} 0) == 0 then
    throwError "{args} reach no declaration"

def main (args : List String) : IO UInt32 := do
  let usage := "usage: lean --run Fingerprints.lean SEARCH_PATH ROOT... -- NAME..."
  let projectPath :: rest := args
    | IO.eprintln usage
      return 2
  let roots := rest.takeWhile (· != "--")
  let names := (rest.dropWhile (· != "--")).drop 1
  unless !roots.isEmpty && !names.isEmpty do
    IO.eprintln usage
    return 2
  let parsed := (roots ++ names).map fun arg => (arg, arg.toName)
  if let some (arg, _) := parsed.find? (·.2.isAnonymous) then
    IO.eprintln s!"error: '{arg}' is not a module or declaration name"
    return 1
  let builtin ← getBuiltinSearchPath (← findSysroot)
  searchPathRef.set (SearchPath.parse projectPath ++ builtin)
  let env ← try importModules (roots.toArray.map fun r => { module := r.toName }) {}
    catch e =>
      IO.eprintln s!"error: cannot load {roots}: {e}"
      return 1
  let context : Core.Context := {
    fileName := "<fingerprints>"
    fileMap := default
    maxHeartbeats := 0
  }
  let out ← IO.getStdout
  try
    let _ ← ((protect (names.map String.toName) out).run' {} {}).toIO context { env }
    out.flush
    return 0
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1
