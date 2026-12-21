#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

# The package's libraries, the declarations whose fingerprints are recorded, its cross-check,
# and the faults that cross-check must refuse, run by the gate of ../../formal/tools.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

libraries=(HekateKeccak)
frozen=(
  HekateKeccak.table HekateKeccak.lanes HekateKeccak.Permutation.permute
  HekateKeccak.table_permutes
)
data=../../formal/data/keccak.txt
cross=(Cross.lean "$data")
source ../../formal/tools/gate.sh

plant "$data" "an answer permute does not give" "permute of the zero state differs" \
  's/^(public(?: \S+){25}) \S+/$1 0/m'
plant "$data" "a chiplet whose root reads round bit 0 on the next row" "sorted root" \
  's/^(preimage (?:..)*?)004006000000/${1}004006000001/m'
plant "$data" "a chiplet trace off the permutation" "fails on the honest trace" \
  's/^(table 1 \d+\ncol \S+ )\S+/${1}0/m'
plant "$data" "a case recorded under another digest width" "recorded under 64-byte digests" \
  's/^digest 32$/digest 64/m'
plant "$data" "a case short of a public input" "49 public inputs" \
  's/^(public(?: \S+){49}) \S+$/$1/m'
plant "$data" "an input other than the zero state" "not the zero state" \
  's/^public 0 /public 1 /m'
plant "$data" "a preimage cut short" "the preimage does not decode" \
  's/^(preimage \S*)..$/$1/m'
plant "$data" "a main table whose column count misses its layout" "decodes to no program" \
  's/1a000000000000003200000000000000/1b000000000000003200000000000000/'
plant "$data" "a program without its chiplet" "0 chiplets, where the case calls one" \
  's/0100000000000000(0d000000000000004b656363616b436869706c6574(?:..)*?0104000000000000000019000000000000000400010000000000000003030000000000000000190000000000000004020200000000000000)/0000000000000000/'
plant "$data" "a round selector the chiplet does not pin" "no cadence pins the round selector" \
  's/2200000000000000790600000000000006/2200000000000000780600000000000006/'
plant "$data" "a chiplet layout with a lane widened" "physical layout differs" \
  's/(1c00000000000000(?:04){24})04(030000)/${1}05${2}/'
plant "$data" "an expander one lane short" "virtual layout differs" \
  's/0019000000000000000400010000000000000003/0018000000000000000400010000000000000003/'
plant "$data" "an expander reusing another column" "expander differs" \
  's/030000000000000000190000000000000004020200000000000000/030100000000000000190000000000000004020200000000000000/'
plant "$data" "a chiplet boundary the table does not have" "boundaries differ" \
  's/(1f2d0000)0000000000000000(01000000000000000b00000000000000)/${1}01'"$(printf '%064d' 0)"'${2}/'
plant "$data" "a round selector's cadence moved a row" "fixed columns differ" \
  's/(2200000000000000790600000000000006190000000000000001000000000000)0000000000000000/${1}0100000000000000/'
plant "$data" "a chiplet bus under another id" "bus differs" \
  's/(1f2d0000000000000000000001000000000000000b000000000000006b656363616b5f6c)69(6e6b)/${1}79${2}/'
plant "$data" "a chiplet short of its last root" "1599 roots, table 1 1600" \
  's/4006000000000000((?:.{8}){1599}).{8}(00000000000000000100000000000000)/3f06000000000000${1}${2}/'
plant "$data" "a case without the chiplet's height" "no height for the chiplet" \
  's/^heights (\d+) \d+$/heights $1/m'
plant "$data" "a case without the chiplet's trace" "no trace for the chiplet" \
  's/^table 1 \d+\n(?:col .*\n)*//m'

gate "$@"
