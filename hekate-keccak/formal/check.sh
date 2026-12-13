#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

# Every check of the gate, in order, by the tools of
# hekate's formal/, whose own gate runs their controls,
# then this package's cross-check with its controls.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

tools=../../formal/tools

python3 -I "$tools/escape_scan.py" .
python3 -I "$tools/pins.py" check pins.txt pins.toml .

# The shared packages directory holds one revision of each dependency, which both manifests name.
python3 -I -c '
import json, sys
revs = lambda path: {p["name"]: p.get("rev") for p in json.load(open(path))["packages"]
                     if p.get("type") == "git"}
if revs("lake-manifest.json") != revs("../../formal/lake-manifest.json"):
    sys.exit("manifests: a dependency revision differs from ../../formal/lake-manifest.json")
print("manifests: every dependency at the model'"'"'s revision")
'

lake build HekateKeccak CrossData
lake env bash "$tools/axioms.sh" .:HekateKeccak
lake env python3 -I "$tools/fingerprints.py" check fingerprints.txt HekateKeccak -- \
  HekateKeccak.table HekateKeccak.lanes HekateKeccak.Permutation.permute \
  HekateKeccak.table_permutes
lake env bash "$tools/export.sh" HekateKeccak > .lake/export.ndjson
bash "$tools/kernels.sh" "$PWD/.lake/export.ndjson"
rm .lake/export.ndjson

data=../../formal/data/keccak.txt
lake env lean -DwarningAsError=true --run Cross.lean "$data"

# Negative controls: each check of the cross-check must
# refuse the fault planted for it, with its own diagnostic.
planted=.lake/control-keccak.txt
trap 'rm -f "$planted"' EXIT

refused() {
  local what=$1 expected=$2 fault=$3 output
  cp "$data" "$planted"
  perl -0pi -e "$fault" "$planted"
  if cmp -s "$data" "$planted"; then
    echo "control failed: no fault planted for $what" >&2
    exit 1
  fi
  if output=$(lake env lean -DwarningAsError=true --run Cross.lean "$planted" 2>&1); then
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

refused "an answer permute does not give" "permute of the zero state differs" \
  's/^(public(?: \S+){25}) \S+/$1 0/m'
refused "a chiplet whose root reads round bit 0 on the next row" "sorted root" \
  's/^(preimage (?:..)*?)004006000000/${1}004006000001/m'
refused "a chiplet trace off the permutation" "fails on the honest trace" \
  's/^(table 1 \d+\ncol \S+ )\S+/${1}0/m'
refused "a case recorded under another digest width" "recorded under 64-byte digests" \
  's/^digest 32$/digest 64/m'
refused "a case short of a public input" "49 public inputs" \
  's/^(public(?: \S+){49}) \S+$/$1/m'
refused "an input other than the zero state" "not the zero state" \
  's/^public 0 /public 1 /m'
refused "a preimage cut short" "the preimage does not decode" \
  's/^(preimage \S*)..$/$1/m'
refused "a main table whose column count misses its layout" "decodes to no program" \
  's/1a000000000000003200000000000000/1b000000000000003200000000000000/'
refused "a program without its chiplet" "0 chiplets, where the case calls one" \
  's/0100000000000000(0d000000000000004b656363616b436869706c6574(?:..)*?0104000000000000000019000000000000000400010000000000000003030000000000000000190000000000000004020200000000000000)/0000000000000000/'
refused "a round selector the chiplet does not pin" "no cadence pins the round selector" \
  's/2200000000000000790600000000000006/2200000000000000780600000000000006/'
refused "a chiplet layout with a lane widened" "physical layout differs" \
  's/(1c00000000000000(?:04){24})04(030000)/${1}05${2}/'
refused "an expander one lane short" "virtual layout differs" \
  's/0019000000000000000400010000000000000003/0018000000000000000400010000000000000003/'
refused "an expander reusing another column" "expander differs" \
  's/030000000000000000190000000000000004020200000000000000/030100000000000000190000000000000004020200000000000000/'
refused "a chiplet boundary the table does not have" "boundaries differ" \
  's/(1f2d0000)0000000000000000(01000000000000000b00000000000000)/${1}01'"$(printf '%064d' 0)"'${2}/'
refused "a round selector's cadence moved a row" "fixed columns differ" \
  's/(2200000000000000790600000000000006190000000000000001000000000000)0000000000000000/${1}0100000000000000/'
refused "a chiplet bus under another id" "bus differs" \
  's/(1f2d0000000000000000000001000000000000000b000000000000006b656363616b5f6c)69(6e6b)/${1}79${2}/'
refused "a chiplet short of its last root" "1599 roots, table 1 1600" \
  's/4006000000000000((?:.{8}){1599}).{8}(00000000000000000100000000000000)/3f06000000000000${1}${2}/'
refused "a case without the chiplet's height" "no height for the chiplet" \
  's/^heights (\d+) \d+$/heights $1/m'
refused "a case without the chiplet's trace" "no trace for the chiplet" \
  's/^table 1 \d+\n(?:col .*\n)*//m'
