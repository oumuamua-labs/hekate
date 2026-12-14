#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

# Negative controls: each check must refuse the escape planted for it, with its own diagnostic.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

control=HekateTests/Control.lean
dep=HekateTests/ControlDep.lean
record=.lake/control-fingerprints.txt
short_record=.lake/control-fingerprints-short.txt
export_file=.lake/control-export.ndjson
pinned=.lake/control-pins
pin_record=.lake/control-pins.txt
cross_data=.lake/control-data
tool=.lake/ControlTool.lean

cleanup() {
  rm -f "$control" "$dep" "$record" "$short_record" "$export_file" "$pin_record" "$tool"
  rm -rf "$pinned" "$cross_data"
  rm -f .lake/build/lib/lean/HekateTests/Control.* \
    .lake/build/lib/lean/HekateTests/ControlDep.*
  rm -f .lake/build/ir/HekateTests/Control.* .lake/build/ir/HekateTests/ControlDep.*
}

trap cleanup EXIT

plant() {
  printf 'module\n\n@[expose] public section\n\n%s\n' "$1" > "$control"
}

refused() {
  local what=$1 expected=$2
  shift 2
  local output
  if output=$("$@" 2>&1); then
    echo "control failed: $what was accepted" >&2
    exit 1
  fi
  if ! grep -qF -- "$expected" <<<"$output"; then
    echo "control failed: $what was refused without '$expected':" >&2
    echo "$output" >&2
    exit 1
  fi
  echo "control: $what refused"
}

accepted() {
  local what=$1
  shift
  local output
  if ! output=$("$@" 2>&1); then
    echo "control failed: $what was refused before the check under test ran:" >&2
    echo "$output" >&2
    exit 1
  fi
}

scan=(python3 -I tools/escape_scan.py .)
build=(lake build HekateTests.Control)
gate=(lake env bash tools/axioms.sh .:HekateTests.Control)
kernels=(bash tools/kernels.sh "$export_file")

export_control() {
  lake env bash tools/export.sh HekateTests.Control > "$export_file"
}

plant $'axiom plantedAxiom : False\n\ntheorem usesPlantedAxiom : False := plantedAxiom'
refused "escape scan of a declared axiom" "Control.lean:5: axiom" "${scan[@]}"
accepted "build of a declared axiom" "${build[@]}"
refused "axiom gate on a declared axiom" "depends on [plantedAxiom]" "${gate[@]}"
accepted "export of a declared axiom" export_control
refused "nanoda on a declared axiom" "export file declares unpermitted axiom" "${kernels[@]}"

plant 'theorem plantedEscape : 2 + 2 = 4 := by native_decide'
refused "escape scan of native_decide" "Control.lean:5: native_decide" "${scan[@]}"
accepted "build of native_decide" "${build[@]}"
refused "axiom gate on native_decide" "error: 'plantedEscape' depends on [" "${gate[@]}"

plant 'theorem plantedEscape : 2 + 2 = 4 := by decide +native'
refused "escape scan of decide +native" "Control.lean:5: +native" "${scan[@]}"
accepted "build of decide +native" "${build[@]}"
refused "axiom gate on decide +native" "error: 'plantedEscape' depends on [" "${gate[@]}"

plant 'theorem plantedEscape : 1 = 2 := sorry'
refused "escape scan of sorry" "Control.lean:5: sorry" "${scan[@]}"
refused "build of sorry" "declaration uses" "${build[@]}"

plant $'def quote : Char := \'"\'\n\ntheorem plantedEscape : 1 = 2 := sorry'
refused "escape scan of sorry after a quote char" "Control.lean:7: sorry" "${scan[@]}"

plant $'set_option maxHeartbeats 0\n\ntheorem plantedEscape : 1 = 1 := rfl'
refused "escape scan of a file-wide heartbeat budget" \
  "Control.lean:5: set_option maxHeartbeats 0" "${scan[@]}"

plant $'set_option\n  maxHeartbeats 0\n\ntheorem plantedEscape : 1 = 1 := rfl'
refused "escape scan of a heartbeat budget across lines" \
  "Control.lean:5: set_option maxHeartbeats 0" "${scan[@]}"

plant $'set_option «debug».skipKernelTC true\n\ntheorem plantedEscape : 1 = 1 := rfl'
refused "escape scan of a quoted skipKernelTC" "Control.lean:5: skipKernelTC" "${scan[@]}"

while IFS='|' read -r body expected; do
  plant "$body"
  refused "escape scan of $expected" "Control.lean:5: $expected" "${scan[@]}"
done <<'PLANTED'
theorem plantedEscape : 1 = 2 := by admit|admit
theorem plantedEscape : True := by bv_decide|bv_decide
@[implemented_by id] def plantedEscape (n : Nat) : Nat := n|implemented_by
@[extern "planted"] opaque plantedEscape : Nat → Nat|extern
unsafe def plantedEscape : Nat := 0|unsafe
theorem plantedEscape : True := Lean.ofReduceBool _ _ rfl|ofReduceBool
theorem plantedEscape : True := Lean.trustCompiler|trustCompiler
theorem plantedEscape : True := by decide (config := { native := true })|native := true
set_option autoImplicit true|set_option autoImplicit
set_option relaxedAutoImplicit true|set_option relaxedAutoImplicit
set_option warningAsError false|set_option warningAsError
set_option maxRecDepth 100000|set_option maxRecDepth
set_option linter.unusedVariables false|set_option linter.unusedVariables
theorem plantedEscape : True := Lean.ofReduceNat _ _ rfl|ofReduceNat
def plantedEscape : Bool := Lean.reduceBool true|reduceBool
#eval 1|#eval
run_cmd pure ()|run_cmd
run_elab pure ()|run_elab
run_meta pure ()|run_meta
theorem plantedEscape : True := by run_tac pure (); trivial|run_tac
def plantedEscape : Nat := by_elab pure (Lean.mkNatLit 0)|by_elab
initialize pure ()|initialize
builtin_initialize pure ()|builtin_initialize
elab "planted" : command => pure ()|elab
elab_rules : command|elab_rules
theorem plantedEscape : 1 = 2 := sorryAx _ false|sorryAx
set_option debug.byAsSorry true|byAsSorry
simproc plantedEscape (Nat.succ _) := fun _ => return .continue|simproc
dsimproc plantedEscape (Nat.succ _) := fun _ => return .continue|dsimproc
@[init plantedInit] def plantedEscape : Nat := 0|@[init
attribute [command_elab Lean.Parser.Command.eval] plantedEscape|attribute [command_elab
@[term_elab Lean.Parser.Term.app] def plantedEscape : Nat := 0|@[term_elab
@[tactic Lean.Parser.Tactic.done] def plantedEscape : Nat := 0|@[tactic
PLANTED

plant $'def plantedEscape : String := s!"{(by run_tac pure () : Nat)}"'
refused "escape scan of run_tac in an interpolated string" "Control.lean:5: run_tac" "${scan[@]}"

plant $'def «planted"name» : Nat := 0\n\ntheorem plantedEscape : 1 = 2 := sorry\n
def plantedQuote : Char := \'"\''
refused "escape scan of sorry after a name holding a quote" "Control.lean:7: sorry" "${scan[@]}"

plant $'def plantedBrace : String := "{"'
refused "escape scan of a string no interpolated reading closes" \
  "unterminated string, its strings read as interpolated" "${scan[@]}"

plant $'set_option maxHeartbeats 400000 in\ntheorem plantedEscape : 1 = 1 := rfl'
accepted "escape scan of a heartbeat budget on one declaration" "${scan[@]}"

# Code the axiom gate refuses however it is spelled, and the syntax it lets through.
plant_lean() {
  printf 'module\n\npublic import Lean\n\n@[expose] public section\n\n%s\n' "$1" > "$control"
}

while IFS='|' read -r body what expected; do
  plant_lean "$body"
  accepted "build of $what" "${build[@]}"
  refused "axiom gate on $what" "$expected" "${gate[@]}"
done <<'PLANTED'
@[implemented_by Nat.succ] def plantedEscape (n : Nat) : Nat := n|implemented_by|is implemented by
@[extern "planted_escape"] opaque plantedEscape : Nat → Nat|extern|is extern
unsafe def plantedEscape : Nat := 0|an unsafe definition|is unsafe
elab "planted_command" : command => pure ()|an elaborator|code for the elaborator or the runtime
initialize pure ()|an initializer|code for the elaborator or the runtime
PLANTED

plant $'local macro "planted_tactic" : tactic => `(tactic| rfl)\n
local notation "PlantedNat" => Nat\n\ntheorem plantedEscape : (1 : PlantedNat) = 1 := by planted_tactic'
accepted "build of a macro and a notation" "${build[@]}"
accepted "axiom gate on a macro and a notation" "${gate[@]}"

plant 'theorem plantedOrphan : 1 = 1 := rfl'
accepted "build of a module its root does not import" "${build[@]}"
refused "axiom gate on a module its root does not import" \
  "'HekateTests.Control' sits under 'HekateTests', which does not import it" \
  lake env bash tools/axioms.sh .:HekateTests

# A known answer with one byte changed, the 't' of the program's name.
printf 'module\n\npublic import HekateTests.Preimage\n\n@[expose] public section\n\n%s\n' \
  'theorem plantedAnswer :
    Hekate.Preimage.decode 16 (by norm_num) (Hekate.Tests.baselinePreimage.set 28 0x75) =
      some Hekate.Tests.baseline := by
  decide +kernel' > "$control"
refused "build of a known answer with one byte changed" \
  "Tactic \`decide\` proved that the proposition" "${build[@]}"

# A protected module over an unprotected one of its package.
plant_pair() {
  printf 'module\n\n@[expose] public section\n\n%s\n' "$2" > "$dep"
  printf 'module\n\npublic import HekateTests.ControlDep\n\n@[expose] public section\n\n%s\n' \
    "$1" > "$control"
}

fingerprints=(lake env python3 -I tools/fingerprints.py)
fingerprint_check=("${fingerprints[@]}" check "$record" HekateTests.Control -- HekateTests.Control)

# In the unprotected module, reached from the protected plantedClaim only through its constructor:
# the route the definitions in `Accepted`'s fields take.
prop_structure=$'structure PlantedProp (n : Nat) : Prop where\n  holds : plantedField n = n + 1'

# The check must refuse with exactly these diagnostics.
fingerprints_refused() {
  local what=$1
  shift
  local output expected
  if output=$("${fingerprint_check[@]}" 2>&1); then
    echo "control failed: $what was accepted" >&2
    exit 1
  fi
  expected=$(printf 'error: %s\n' "$@" | sort)
  if [[ $(grep '^error: ' <<<"$output" | sort) != "$expected" ]]; then
    echo "control failed: $what was refused without exactly:" >&2
    echo "$expected" >&2
    echo "$output" >&2
    exit 1
  fi
  echo "control: $what refused"
}

plant_pair $'def plantedSum (n m : Nat) : Nat := n - plantedDep m

def plantedExplicit (n : Nat) : Nat := n

def plantedKind (n : Nat) : Nat := n

def plantedWide : Nat := 18446744073709551617

def plantedGone : Nat := 0

theorem plantedFact : plantedSum 5 1 = 3 := rfl

theorem plantedRec : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (plantedRec n)

def plantedClaim (n : Nat) : Prop := PlantedProp n' \
  "$(printf '%s\n\n' 'def plantedDep (m : Nat) : Nat := m * 2' \
    'def plantedField (n : Nat) : Nat := n + 1' "$prop_structure")"
accepted "build of the fingerprinted pair" "${build[@]}"
accepted "fingerprint record of the pair" \
  "${fingerprints[@]}" record "$record" HekateTests.Control -- HekateTests.Control
perl -pe 's/^[0-9a-f]{48}// if $. == 1' "$record" > "$short_record"
refused "fingerprint check of a record cut to 64-bit fingerprints" "is not '<sha256> <name>'" \
  "${fingerprints[@]}" check "$short_record" HekateTests.Control -- HekateTests.Control

plant_pair $'def plantedSum (a b : Nat) : Nat := a - plantedDep b

def plantedExplicit (k : Nat) : Nat := k

def plantedKind (k : Nat) : Nat := k

def plantedWide : Nat := 18446744073709551617

def plantedGone : Nat := 0

theorem plantedFact : plantedSum 5 1 = 3 := by decide

theorem plantedRec : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => by rw [Nat.add_succ, plantedRec n]

def plantedClaim (n : Nat) : Prop := PlantedProp n' \
  "$(printf '%s\n\n' 'def plantedDep (x : Nat) : Nat := x * 2' \
    'def plantedField (k : Nat) : Nat := k + 1' "$prop_structure")"
accepted "build of renamed binders and new proofs" "${build[@]}"
accepted "fingerprint check of renamed binders and new proofs" "${fingerprint_check[@]}"

plant_pair $'def plantedSum (n m : Nat) : Nat := n + plantedDep m

def plantedExplicit (n : Nat) : Nat := n

def plantedKind {n : Nat} : Nat := n

def plantedWide : Nat := 36893488147419103233

def plantedNew : Nat := 0

theorem plantedFact : plantedSum 5 1 = 8 := rfl

theorem plantedRec : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (plantedRec n)

def plantedClaim (n : Nat) : Prop := PlantedProp n' \
  "$(printf '%s\n\n' 'def plantedDep (m : Nat) : Nat := m * 3' \
    'def plantedField (n : Nat) : Nat := n + 2' "$prop_structure")"
accepted "build of changed definitions" "${build[@]}"
fingerprints_refused "fingerprint check of a changed body, binder kind, wide literal, dependency \
and Prop structure field, a new and a removed declaration" \
  "changed: plantedDep" "changed: plantedField" "changed: plantedKind" "changed: plantedSum" \
  "changed: plantedWide" "missing: plantedGone" "unrecorded: plantedNew"

plant_pair $'def plantedSum (m n : Nat) : Nat := n - plantedDep m

def plantedExplicit (n : Nat) : Nat := n

def plantedKind (n : Nat) : Nat := n

def plantedWide : Nat := 18446744073709551617

def plantedGone : Nat := 0

theorem plantedFact : plantedSum 5 1 = 0 := rfl

theorem plantedRec : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (plantedRec n)

def plantedClaim (n : Nat) : Prop := PlantedProp n' \
  "$(printf '%s\n\n' 'def plantedDep (m : Nat) : Nat := m * 2' \
    'def plantedField (n : Nat) : Nat := n + 1' "$prop_structure")"
accepted "build of swapped parameters" "${build[@]}"
fingerprints_refused "fingerprint check of swapped parameters" "changed: plantedSum"

refused "fingerprint gate on a name that is not declared" \
  "'HekateTests.Nowhere' names neither a declaration nor a loaded module" \
  "${fingerprints[@]}" check "$record" HekateTests.Control -- HekateTests.Nowhere

# A named theorem's statement is frozen with the definitions it names, and its proof never is.
statement=("${fingerprints[@]}" check "$record" HekateTests.Control -- plantedStated)

plant $'def plantedValue : Nat := 3\n\ntheorem plantedStated : plantedValue = 3 := rfl'
accepted "build of a stated theorem" "${build[@]}"
accepted "fingerprint record of the stated theorem" \
  "${fingerprints[@]}" record "$record" HekateTests.Control -- plantedStated

plant $'def plantedValue : Nat := 3\n\ntheorem plantedStated : plantedValue = 3 := by decide'
accepted "build of a new proof of the statement" "${build[@]}"
accepted "fingerprint check of a new proof of the statement" "${statement[@]}"

plant $'def plantedValue : Nat := 3\n\ntheorem plantedStated : plantedValue ≤ 3 := by decide'
accepted "build of a weakened statement" "${build[@]}"
refused "fingerprint check of a weakened statement" "changed: plantedStated" "${statement[@]}"

plant $'def plantedValue : Nat := 2 + 1\n\ntheorem plantedStated : plantedValue = 3 := rfl'
accepted "build of a changed definition a statement names" "${build[@]}"
refused "fingerprint check of a changed definition a statement names" "changed: plantedValue" \
  "${statement[@]}"

plant 'theorem plantedSum : 12345 + 1 = 12346 := rfl'
accepted "build of a theorem to export" "${build[@]}"
accepted "export of the theorem" export_control
accepted "kernels on the theorem's export" "${kernels[@]}"
if [[ $(grep -c '"natVal":"12346"' "$export_file") != 1 ]]; then
  echo "control failed: the export holds the literal 12346 other than once" >&2
  exit 1
fi
perl -pi -e 's/"natVal":"12346"/"natVal":"12347"/' "$export_file"
refused "Lean's kernel on an export whose statement was changed" \
  "Lean default kernel rejects the solution" "${kernels[@]}"
refused "nanoda on an export whose statement was changed" "error: nanoda refuses the export" \
  "${kernels[@]}"

# A crate whose library is $1, a configuration naming it, and a Lean file citing $2.
pins_layout() {
  rm -rf "$pinned"
  mkdir -p "$pinned/plant/src" "$pinned/lean"
  printf '%s\n' "$1" > "$pinned/plant/src/lib.rs"
  printf '[crates]\nplant = { path = "plant" }\n' > "$pinned/pins.toml"
  printf '/-! Follows %s. -/\n' "$2" > "$pinned/lean/Cite.lean"
}

pins_on() {
  python3 -I tools/pins.py "$1" "$pin_record" "$pinned/pins.toml" "$pinned/lean"
}

planted_item=$'pub struct Planted;\n\nimpl Planted {\n'
planted_item+=$'    pub fn value() -> u8 {\n        1\n    }\n}'
pins_layout "$planted_item" '`plant::Planted::value`'
accepted "pin record of a planted item" pins_on record
pins_layout $'pub struct Planted;\n\n// Reformatted.\nimpl Planted { pub fn value() -> u8 { 1 } }' \
  '`plant::Planted::value`'
accepted "pin check of the item reformatted and commented" pins_on check
pins_layout "${planted_item/1/2}" '`plant::Planted::value`'
refused "pin check of a changed item" "error: changed: plant::Planted::value" pins_on check
pins_layout "$planted_item" '`plant::Planted::absent`'
refused "pin check of a citation to no item" "0 impl items named absent for Planted" pins_on check
pins_layout $'pub struct Planted;\n\npub mod other {\n    pub struct Planted;\n}' \
  '`Planted::value`'
refused "pin check of a name two modules define" "Planted is defined in" pins_on check
pins_layout "$planted_item" '`Nowhere::value`'
refused "pin check of a name no crate defines" "Nowhere is defined in no configured crate" \
  pins_on check
pins_layout "$planted_item" 'nothing'
refused "pin check of files that cite nothing" "no citation of a configured crate" pins_on check
pins_layout "$planted_item" '`plant::Planted::value()`'
refused "pin check of a path cited with a call" "a pin needs the bare path" pins_on check
pins_layout "$planted_item" '`Planted::value`'
printf '[crates]\nplant = { path = "plant", anchors = false }\n' > "$pinned/pins.toml"
refused "pin check of a type named from a crate that lends no anchors" \
  "Planted is defined in no configured crate" pins_on check

planted_const=$'pub const PLANTED: u8 = { 1 } + 1;'
pins_layout "$planted_const" '`plant::PLANTED`'
accepted "pin record of a const past its block" pins_on record
pins_layout "${planted_const/+ 1/+ 2}" '`plant::PLANTED`'
refused "pin check of a const changed past its block" "error: changed: plant::PLANTED" \
  pins_on check

planted_columns=$'define_columns! {\n    pub PlantedColumns {\n        A: B32,\n    }\n}'
pins_layout "$planted_columns" '`plant::PlantedColumns`'
accepted "pin record of a define_columns! invocation" pins_on record
pins_layout "${planted_columns/B32/B64}" '`plant::PlantedColumns`'
refused "pin check of a changed define_columns! invocation" \
  "error: changed: plant::PlantedColumns" pins_on check

pins_layout "$planted_item" '`plant::Planted::value`'
perl -0pe 's/(name = "hekate-math"\nversion = "[^"]*"\nsource = "[^"]*"\nchecksum = ")[0-9a-f]/${1}x/' \
  ../Cargo.lock > "$pinned/Cargo.lock"
printf 'hekate_math = { registry = "hekate-math", lock = "Cargo.lock" }\n' >> "$pinned/pins.toml"
refused "pin check of a registry archive its lock's checksum does not pin" \
  "that Cargo.lock pins" pins_on check

# An integration test, a crate rooted at its own file $1, and a Lean file citing $2.
pins_test_layout() {
  rm -rf "$pinned"
  mkdir -p "$pinned/plant/tests" "$pinned/lean"
  printf '%s\n' "$1" > "$pinned/plant/tests/plant.rs"
  printf '[crates]\nplant = { root = "plant/tests/plant.rs" }\n' > "$pinned/pins.toml"
  printf '/-! Follows %s. -/\n' "$2" > "$pinned/lean/Cite.lean"
}

pins_test_layout "$planted_item" '`plant::Planted::value`'
accepted "pin record of an item of an integration test" pins_on record
pins_test_layout "${planted_item/1/2}" '`plant::Planted::value`'
refused "pin check of a changed item of an integration test" \
  "error: changed: plant::Planted::value" pins_on check
pins_test_layout "$planted_item" '`plant::Planted::value`'
rm "$pinned/plant/tests/plant.rs"
refused "pin check of an integration test without its file" "error: crate plant has no" \
  pins_on check

# Every tool runs with warnings as errors, which refuses a theorem of its own left to a sorry.
tool_run=(lake env lean -DwarningAsError=true --run)
printf 'theorem plantedTool : 1 = 2 := by stop rfl\n\ndef main : IO UInt32 := pure 0\n' > "$tool"
refused "run of a tool whose theorem stop closes" "declaration uses" "${tool_run[@]}" "$tool"

# The cross-check over one case alone, planted with what it must refuse.
cross=("${tool_run[@]}" tools/Cross.lean "$cross_data")

plant_case() {
  rm -rf "$cross_data"
  mkdir -p "$cross_data"
  cp "data/${1:-rules}.txt" "$cross_data/"
}

plant_case
perl -pi -e 's/^break rule 0 1 1 1$/break rule 1 1 1 1/' "$cross_data/rules.txt"
refused "cross-check of a verdict preflight did not give" "the model's verdict" "${cross[@]}"

plant_case
perl -0pi -e 's/^proof base 0 \S+$/proof base 1/m' "$cross_data/rules.txt"
refused "cross-check of a verifier accepting a break Sat refuses" \
  "the verifier accepts its proof under base" "${cross[@]}"

plant_case
perl -pi -e 's/^op u outer_queries /op u outer_query /' "$cross_data/rules.txt"
refused "cross-check of a transcript the schedule does not give" \
  "expected u outer_queries, read u outer_query" "${cross[@]}"

plant_case
perl -0pi -e 's/^op c r_zerocheck\n//m' "$cross_data/rules.txt"
refused "cross-check of a recording missing a zerocheck draw" \
  "zerocheck 0 draws 3 coordinates for 4 variables" "${cross[@]}"

plant_case buses
perl -0pi -e 's/(op u logup_claim_count .*?)(op u logup_claim_count .*?)(?=op u logup_claim_count )/$2$1/s' \
  "$cross_data/buses.txt"
refused "cross-check of two zerochecks recorded out of order" \
  "zerocheck 0 draws 3 coordinates for 4 variables" "${cross[@]}"

plant_case
perl -pi -e 's/^(config base \d+ )\d+/${1}5/' "$cross_data/rules.txt"
refused "cross-check of a configuration the statement does not absorb" \
  "the statement absorbs" "${cross[@]}"

plant_case
perl -pi -e 's/^digest 32$/digest 64/' "$cross_data/rules.txt"
refused "cross-check of a case recorded under another digest width" \
  "recorded under 64-byte digests" "${cross[@]}"

plant_case
perl -pi -e 's/^table 0 22$/table 0 21/' "$cross_data/rules.txt"
refused "cross-check of a table its header miscounts" "under headers declaring" "${cross[@]}"

plant_case
perl -pi -e 's/^edit 0 5 6 5$/edit 0 5 99 5/' "$cross_data/rules.txt"
refused "cross-check of an edit outside the traces" "no such cell" "${cross[@]}"

# Case copies that keep none of the breaks or one, for controls on the runs or on that break.
plant_runs() {
  plant_case "$1"
  perl -0pi -e 's/^(?:break|edit|proof) .*\n//mg' "$cross_data/$1.txt"
}

plant_break() {
  plant_case
  perl -0pi -e "s/^break (?!$1 )\\S+ .*\\n(?:(?:edit|proof) .*\\n)*//mg" "$cross_data/rules.txt"
}

while IFS='|' read -r name fault what expected; do
  plant_runs "$name"
  perl -0pi -e "$fault" "$cross_data/$name.txt"
  refused "cross-check of $what" "$expected" "${cross[@]}"
done <<'PLANTED'
rules|s/^op u num_columns 158$/op u num_columns 159/mg|a column count off the program|num_columns is not
rules|s/^op u num_rows 16$/op u num_rows 32/mg|a row count off the heights|num_rows is not
rules|s/^op l public_input 1$/op l public_input 2/mg|an input count off the instance|public_input does not
rules|s/^op u chiplet_bnd_row 7$/op u chiplet_bnd_row 8/mg|a statement pin off the boundaries|the statement's pins
rules|s/^op l fold_round \d+\nop c fold_challenge\n//m|a fold round short of a step|a fold round does not
rules|s/^op i fold_query 4$/op i fold_query 5/mg|a query count off the configuration|index draws
rules|s/^op m fixed_root\n//m|a fixed tree without its root|a fixed root absorbed
rules|s/^op m pad_root\n//m|zero knowledge without its pad root|zero-knowledge parts
rules|s/^op l claimed_val \d+\n//m|base mode without its claims|claims in the clear
rules|s/^op l eval_masks 2$/op l eval_masks 1/m|one mask under zero knowledge|masks other than two
buses|s/^op u chiplet_num_rows 16$/op u chiplet_num_rows 32/mg|a chiplet height off the heights|chiplet headers are not
buses|s/^op u chiplet_num_cols 10$/op u chiplet_num_cols 11/mg|a chiplet's physical columns|virtual columns
buses|s/^op u chiplet_bnd_row 0$/op u chiplet_bnd_row 1/mg|a chiplet pin off its boundaries|chiplet pins are not
buses|s/^op u lookup_bus_n_max 16$/op u lookup_bus_n_max 32/mg|a lookup height off the program|lookup heights are not
buses|s/^op c r_bus\n//m|a lookup point short of a coordinate|a lookup point does not
buses|s/^op u logup_claim_count 2\nop f logup_claim_sum\n/op u logup_claim_count 1\n/m|a claimed sum missing|carries 1 claimed sums
buses|s/^op u logup_h_count 4\nop f logup_h_eval\n/op u logup_h_count 3\n/m|an h value missing|and 3 h values
PLANTED

while IFS='|' read -r kept fault what expected; do
  plant_break "$kept"
  perl -0pi -e "$fault" "$cross_data/rules.txt"
  refused "cross-check of $what" "$expected" "${cross[@]}"
done <<'PLANTED'
indicator|s/^edit 0 14 5 0$/edit 0 14 5 2/m|a bit set to 2|outside its column's field
kept|s/^proof base /proof based /m|a proof under no run's configuration|the runs are
rule|s/^(edit 0 5 6 5\n)/$1$1/m|an edit that leaves its cell as it was|to its own value
rule|s/^proof base 0 \S+$/proof base 0 program/m|a refusal before any rule|before it reads a rule
PLANTED

plant_case
refused "cross-check of cases that leave a feature unreached" "no case reaches" "${cross[@]}"
