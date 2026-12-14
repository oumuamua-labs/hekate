-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

import Lean

/-!
# The axiom gate

`lake env bash tools/axioms.sh DIR:ROOT...`, from `formal/`, after a build, with this checker
loaded from the toolchain alone. Every module with a source under `DIR` must sit in `ROOT`'s
import closure, and every constant those modules declare rests on `Init`'s `propext`,
`Classical.choice` and `Quot.sound` alone and is neither compiled code nor elaborator code.
-/

open Lean System

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- A root of the gate: its module, and the package directory its source sits under. -/
structure Root where
  dir : FilePath
  module : Name

def Root.parse (arg : String) : Except String Root :=
  match arg.splitOn ":" with
  | [dir, module] =>
    if dir.isEmpty || module.isEmpty then
      .error s!"root '{arg}' is not DIR:MODULE"
    else
      .ok { dir := dir, module := module.toName }
  | _ => .error s!"root '{arg}' is not DIR:MODULE"

/-- The modules with a source file under the root: its own file, and every `.lean` file in the
directory of the same name. -/
def Root.sources (root : Root) : IO (Array Name) := do
  let base := root.module.components.foldl (fun path part => path / part.toString) root.dir
  let file := base.addExtension "lean"
  unless ← file.pathExists do
    throw (IO.userError s!"root '{root.module}' has no source file {file}")
  let depth := (root.dir.components.filter (!·.isEmpty)).length
  let mut modules := #[root.module]
  if ← base.isDir then
    for entry in ← base.walkDir do
      let parts := ((entry.withExtension "").components.filter (!·.isEmpty)).drop depth
      let hidden := parts.any (·.startsWith ".")
      if entry.extension == some "lean" && !hidden && !(← entry.isDir) then
        modules := modules.push (parts.foldl Name.str .anonymous)
  return modules

def standardAxioms : IO (List (Name × AxiomVal)) := do
  let env ← importModules #[{ module := `Init }] {}
  allowed.mapM fun name => do
    let some (.axiomInfo info) := env.find? name
      | throw (IO.userError s!"the toolchain's Init declares no axiom '{name}'")
    return (name, info)

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

/-- The axiom is outside the allowed three, or an allowed name whose declaration differs from
`Init`'s. -/
def foreign (env : Environment) (expected : List (Name × AxiomVal)) (ax : Name) : Bool :=
  match expected.lookup ax, env.find? ax with
  | some standard, some (.axiomInfo found) =>
    !(found.type == standard.type && found.levelParams == standard.levelParams &&
      found.isUnsafe == standard.isUnsafe)
  | _, _ => true

/-- Each foreign axiom `name` depends on, by `collectAxioms`. -/
def violations (env : Environment) (expected : List (Name × AxiomVal)) (name : Name) :
    List Name :=
  let (axioms, _) := (collectAxioms (m := StateM Environment) name).run env
  axioms.toList.filter (foreign env expected)

/-- Every axiom reachable from the constants still to visit, through the edges `collectAxioms`
follows, in one walk where a call per declaration would walk each closure afresh. -/
partial def reachableAxioms (env : Environment) :
    List Name → NameSet → NameSet → NameSet
  | [], _, axioms => axioms
  | c :: rest, visited, axioms =>
    if visited.contains c then
      reachableAxioms env rest visited axioms
    else
      let visited := visited.insert c
      let uses (e : Expr) : List Name := e.getUsedConstants.toList
      match env.checked.get.find? c with
      | some (.axiomInfo v) => reachableAxioms env (uses v.type ++ rest) visited (axioms.insert c)
      | some (.defnInfo v) =>
        reachableAxioms env (uses v.type ++ uses v.value ++ rest) visited axioms
      | some (.thmInfo v) =>
        reachableAxioms env (uses v.type ++ uses v.value ++ rest) visited axioms
      | some (.opaqueInfo v) =>
        reachableAxioms env (uses v.type ++ uses v.value ++ rest) visited axioms
      | some (.ctorInfo v) => reachableAxioms env (uses v.type ++ rest) visited axioms
      | some (.recInfo v) => reachableAxioms env (uses v.type ++ rest) visited axioms
      | some (.inductInfo v) => reachableAxioms env (uses v.type ++ v.ctors ++ rest) visited axioms
      | some (.quotInfo _) | none => reachableAxioms env rest visited axioms

/-- The types `syntax`, `notation` and `macro` declare, code that rewrites syntax and runs nothing. -/
def syntaxTypes : List Name :=
  [``ParserDescr, ``TrailingParserDescr, ``Macro, ``PrettyPrinter.Unexpander]

/-- Each way the constant escapes the kernel or runs while the model builds. A definition whose
type names an `IO` or `Lean` constant is runtime or elaborator code. The compiler's tag reader
of an inductive `I`, `I.ctorIdx` implemented by the unsafe `I.ctorIdx._impl`, passes. -/
def escapes (env : Environment) (ci : ConstantInfo) : List String :=
  let isInductive (ind : Name) : Bool := match env.find? ind with
    | some (.inductInfo _) => true
    | _ => false
  let tagReader := match ci.name with
    | .str ind "ctorIdx" => isInductive ind
    | _ => false
  let tagImpl := match ci.name with
    | .str (.str ind "ctorIdx") "_impl" => isInductive ind
    | _ => false
  let code := match ci with
    | .defnInfo _ | .opaqueInfo _ =>
      ci.type.getUsedConstants.toList.filter fun c =>
        !syntaxTypes.contains c && [`IO, `EIO, `BaseIO, `Lean].any (·.isPrefixOf c)
    | _ => []
  let replaced := (Compiler.implementedByAttr.getParam? env ci.name).toList.filter
    fun target => !(tagReader && target == .str ci.name "_impl")
  (if ci.isUnsafe && !tagImpl then ["is unsafe"] else []) ++
    replaced.map (s!"is implemented by '{·}'") ++
    (if isExtern env ci.name then ["is extern"] else []) ++
    code.map (s!"is code for the elaborator or the runtime, its type naming '{·}'")

def main (args : List String) : IO UInt32 := do
  let usage := "usage: axioms.sh DIR:ROOT..."
  let projectPath :: rootArgs := args
    | IO.eprintln usage
      return 2
  if rootArgs.isEmpty then
    IO.eprintln usage
    return 2
  let roots ← rootArgs.mapM fun arg => IO.ofExcept (Root.parse arg)
  let sources ← roots.mapM Root.sources
  let builtin ← getBuiltinSearchPath (← findSysroot)
  searchPathRef.set builtin
  let expected ← standardAxioms
  searchPathRef.set (SearchPath.parse projectPath ++ builtin)
  let rootNames := roots.map (·.module)
  let env ← importModules (rootNames.toArray.map fun module => { module }) {}
  let mut failed := 0
  for (root, modules) in roots.zip sources do
    for module in modules do
      unless env.header.moduleNames.contains module do
        IO.eprintln s!"error: '{module}' sits under '{root.module}', which does not import it"
        failed := failed + 1
  let ours : Name → Bool := fun name =>
    match env.getModuleIdxFor? name with
    | some idx => rootNames.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
    | none => false
  let names := env.constants.fold (fun acc name _ => if ours name then acc.push name else acc) #[]
  if names.isEmpty then
    IO.eprintln s!"error: no declaration found under {rootNames}"
    return 1
  let full := env.setExporting false
  for name in names do
    let some ci := full.find? name
      | continue
    for reason in escapes full ci do
      IO.eprintln s!"error: '{name}' {reason}"
      failed := failed + 1
  let reached := reachableAxioms full names.toList {} {}
  let stray := reached.toList.filter (foreign env expected)
  unless stray.isEmpty do
    let before := failed
    for name in names do
      let bad := violations env expected name
      unless bad.isEmpty do
        IO.eprintln s!"error: '{name}' depends on {bad}"
        failed := failed + 1
    if failed == before then
      IO.eprintln s!"error: the declarations reach {stray}"
      failed := failed + 1
  let modules := sources.foldl (· + ·.size) 0
  if failed == 0 then
    let scope := s!"{names.size} declarations in {modules} modules under {rootNames}"
    IO.println s!"axioms: {scope} rest on {allowed} alone, none of them compiled or meta code"
    return 0
  else
    IO.eprintln s!"axioms: {failed} failures among {names.size} declarations in {modules} modules"
    return 1
