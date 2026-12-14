-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

import Lean
import LeanExport.Basic

/-!
# The export for the independent kernels

`lake env bash tools/export.sh ROOT...`, from `formal/`, after a build, writes to standard output
the lean4export stream of every declaration in the modules under each `ROOT`, private and auxiliary
ones included, with every constant they rest on down to the axioms. `tools/kernels.sh` hands the
stream to kernels other than the build's, which check each declaration from nothing. Lean compiles
a function defined by well-founded recursion a second time, as a partial `_unsafe_rec` copy that
no safe declaration can name; those copies stay out, as does any unsafe declaration.
-/

open Lean System

def safe : ConstantInfo → Bool
  | .defnInfo v => v.safety == .safe
  | ci => !ci.isUnsafe

def main (args : List String) : IO UInt32 := do
  let usage := "usage: export.sh ROOT..."
  let projectPath :: roots := args
    | IO.eprintln usage
      return 2
  if roots.isEmpty then
    IO.eprintln usage
    return 2
  let rootNames := roots.map String.toName
  if let some (root, _) := (roots.zip rootNames).find? (·.2.isAnonymous) then
    IO.eprintln s!"error: '{root}' is not a module name"
    return 1
  let builtin ← getBuiltinSearchPath (← findSysroot)
  searchPathRef.set (SearchPath.parse projectPath ++ builtin)
  let env ← try importModules (rootNames.toArray.map fun module => { module }) {}
    catch e =>
      IO.eprintln s!"error: cannot load {roots}: {e}"
      return 1
  let ours : Name → Bool := fun name =>
    match env.getModuleIdxFor? name with
    | some idx => rootNames.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
    | none => false
  let names := env.constants.fold (init := #[]) fun acc name ci =>
    if ours name && safe ci then acc.push name else acc
  if names.isEmpty then
    IO.eprintln s!"error: no declaration found under {roots}"
    return 1
  LeanExport.dumpEnv env (some (names.qsort (·.toString < ·.toString)).toList) []
  return 0
