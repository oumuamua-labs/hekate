#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

# The package's libraries, the declarations whose fingerprints are recorded, its cross-check,
# and the faults that cross-check must refuse, run by the gate of ../../formal/tools.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

libraries=(HekateGadgets)
frozen=(
  HekateGadgets.primitiveElement_eq HekateGadgets.groupOrder_eq_prod
  HekateGadgets.orderOf_generator HekateGadgets.powTable_getElem HekateGadgets.bitFactor_eq
  HekateGadgets.generator256_pow_eq_pow_iff
  HekateGadgets.IntArith.chain_add HekateGadgets.IntArith.chain_sub
  HekateGadgets.IntArith.rangeCheck_lt HekateGadgets.IntArith.mulConst_eq
  HekateGadgets.IntArith.schoolbookMul_eq HekateGadgets.IntArith.modAdd_eq
  HekateGadgets.IntArith.modReduction_eq HekateGadgets.IntArith.bitPacking_toNat
  HekateGadgets.Modmul.table_multiplies HekateGadgets.Modmul.request_multiplies
  HekateGadgets.Modmul.single_idle HekateGadgets.Modmul.systolic_idle
)
atoms=../../formal/data/atoms.txt
modmul=data/modmul.txt
cross=(Cross.lean "$atoms" "$modmul")
source ../../formal/tools/gate.sh

plant "$atoms" "case recorded under another digest width" "recorded under 64-byte digests" \
  's/^digest 32$/digest 64/m'
plant "$atoms" "preimage cut short" "the preimage does not decode" \
  's/^(preimage \S*)..$/$1/m'
plant "$atoms" "main table whose column count misses its layout" "decodes to no program" \
  's/0000000000000000e101((?:00){30})$/0000000000000000e201$1/m'
plant "$atoms" "word passed through ahead of the bits" "cell 0, read as bit, is no bit column" \
  's/010200000000000000000f000000000000000301010000000000000003/01020000000000000001010000000000000003000f0000000000000003/'
plant "$atoms" "packed word widened to 64 bits" "the packed word is no B32 column" \
  's/01010000000000000003(0000000000000000e101)/01010000000000000004$1/'
plant "$atoms" "table short of its last root" "the table has 398 roots, the atoms 399" \
  's/8f01000000000000((?:.{8}){398}).{8}(0{48}01)/8e01000000000000${1}${2}/'
plant "$atoms" "table whose first cell is read on the next row" "sorted root" \
  's/((?:03){16}3b0a000000000000)000000000000/${1}000000000001/'

plant "$modmul" "preset with another degree" "preset ModmulRsa2048 differs" \
  's/^(params ModmulRsa2048 modmul_rsa2048 64 24 4 1) 5 /$1 7 /m'
plant "$modmul" "count hekate refuses" "table built for 1 calls" \
  's/^calls 1 rows 2$/calls 1 rejected planted/m'
plant "$modmul" "rows of another height" "1 calls take other rows than hekate's 4" \
  's/^calls 1 rows 2$/calls 1 rows 4/m'
plant "$modmul" "fixed column with another count" "fixed columns of 1 calls differ" \
  's/^fixed 957 cadence 1 1 /fixed 957 cadence 1 2 /m'
plant "$modmul" "layout with one more column" "physical layout differs" \
  's/^layout b32 29 /layout b32 30 /m'
plant "$modmul" "plan hash changed" "plans of roots 0 to 63 differ" \
  's/^plan [0-9a-f]+$/plan 0/m'
plant "$modmul" "sum changed" "sums of roots 0 to 63 differ" \
  's/^sum [0-9a-f]+$/sum 0/m'
plant "$modmul" "record without sums" "no evaluated set has" \
  's/^sum .*\n//mg'
plant "$modmul" "virtual layout one bit column short" "the virtual layout differs" \
  's/^virtual bit 128 /virtual bit 127 /m'
plant "$modmul" "expander reusing another column" "the expander differs" \
  's/^entry reusePassThrough 0 4 b32$/entry reusePassThrough 1 4 b32/m'
plant "$modmul" "boundary the table does not have" "1 boundaries, where the transcription has 0" \
  's/^boundaries 0$/boundaries 1/m'
plant "$modmul" "bus reading another column" "the bus differs" \
  's/^(bus formal_modmul_fixed permutation 957 - column:)128 /${1}127 /m'
plant "$modmul" "record counting one root more" "773 roots, where the transcription has 772" \
  's/^roots 772$/roots 773/m'
plant "$modmul" "preset missing from the record" "the record has no preset ModmulPallasQ" \
  's/^params ModmulPallasQ /params ModmulPallasR /m'
plant "$modmul" "plan line missing" "plan lines, where the transcription gives" \
  's/^plan [0-9a-f]+\n//m'
plant "$modmul" "sum line missing" "sums of roots, where the transcription gives" \
  's/^sum [0-9a-f]+\n//m'
plant "$modmul" "parameters the transcription refuses" "Geometry.new refuses the parameters" \
  's/^(params FormalModmulFixed formal_modmul_fixed 4 32 1 4) 5 /$1 4 /m'
plant "$modmul" "call count with no table lines" "call count with rows and no table lines" \
  's/^(params FormalModmulFixed [^\n]*\n)(?:(?!calls )[^\n]*\n)+/$1/m'

gate "$@"
