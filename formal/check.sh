#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

# The model's libraries, the declarations whose fingerprints are recorded, its cross-check and the
# faults that cross-check must refuse, run by tools/gate.sh beside the tools' own controls.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

# The definitions the trusted base consists of, and the theorems whose statements it reviewed.
frozen=(
  Hekate.Tower Hekate.Transcript Hekate.Preimage Hekate.Join Hekate.Sat Hekate.Accepted
  Hekate.Merkle
  Hekate.sat_or_cancel Hekate.permutation_or_cancel Hekate.lookup_or_cancel
  Hekate.card_cancelSet_le Hekate.card_weightedCancelSet_le
  Hekate.committed_sat_or_cancel Hekate.committedEndpoints_eq_of_encode
  Hekate.permCancelSet_eq_of_encode Hekate.lookupCancelSet_heq_of_encode
  Hekate.lookupHeights_eq_of_encode Hekate.candidates_sat_or_cancel
  Hekate.card_permCandidates_le Hekate.card_lookupCandidates_le
  Hekate.Transcript.take_committed_prefixOps Hekate.Transcript.r_bus_mem_points
  Hekate.Transcript.prefixOps_points Hekate.Transcript.take_alpha Hekate.Transcript.take_eta
  Hekate.Transcript.take_lambda Hekate.Transcript.committed_eq_of_encode
  Hekate.Transcript.prefixOps_eq_of_encode Hekate.Transcript.scheduleOps_eq_of_encode
  Hekate.Transcript.scheduleOps_take_eq_of_encode Hekate.Transcript.take_eq_of_encode
  Hekate.Preimage.decode_encode Hekate.Preimage.encode_decode
  Hekate.Merkle.walk_path Hekate.Merkle.walk_binding Hekate.Merkle.walk_binding_contents
  Hekate.Program.satCheck_iff Hekate.Tests.unordered_accepted Hekate.response_of_request
  Hekate.request_answers
)

libraries=(Hekate HekateTests)
cross=(tools/Cross.lean data data/*.txt)
source tools/gate.sh
extra=(bash tools/controls.sh)

# The cross-check over one case alone, planted with what it must refuse.
plant data/rules.txt "cross-check of a verdict preflight did not give" "the model's verdict" \
  's/^break rule 0 1 1 1$/break rule 1 1 1 1/mg'
plant data/rules.txt "cross-check of a verifier accepting a break Sat refuses" \
  "the verifier accepts its proof under base" 's/^proof base 0 \S+$/proof base 1/m'
plant data/rules.txt "cross-check of a transcript the schedule does not give" \
  "expected u outer_queries, read u outer_query" 's/^op u outer_queries /op u outer_query /mg'
plant data/rules.txt "cross-check of a recording missing a zerocheck draw" \
  "zerocheck 0 draws 3 coordinates for 4 variables" 's/^op c r_zerocheck\n//m'
plant data/buses.txt "cross-check of two zerochecks recorded out of order" \
  "zerocheck 0 draws 3 coordinates for 4 variables" \
  's/(op u logup_claim_count .*?)(op u logup_claim_count .*?)(?=op u logup_claim_count )/$2$1/s'
plant data/rules.txt "cross-check of a configuration the statement does not absorb" \
  "the statement absorbs" 's/^(config base \d+ )\d+/${1}5/mg'
plant data/rules.txt "cross-check of a case recorded under another digest width" \
  "recorded under 64-byte digests" 's/^digest 32$/digest 64/mg'
plant data/rules.txt "cross-check of a table its header miscounts" "under headers declaring" \
  's/^table 0 22$/table 0 21/mg'
plant data/rules.txt "cross-check of an edit outside the traces" "no such cell" \
  's/^edit 0 5 6 5$/edit 0 5 99 5/mg'
plant data/rules.txt "cross-check of cases that leave a feature unreached" "no case reaches" '' dir

# Case copies that keep none of the breaks or one, for plants on the runs or on that break.
runs='s/^(?:break|edit|proof) .*\n//mg;'
while IFS='|' read -r name fault what expected; do
  plant "data/$name.txt" "cross-check of $what" "$expected" "$runs$fault"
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
  plant data/rules.txt "cross-check of $what" "$expected" \
    "s/^break (?!$kept )\\S+ .*\\n(?:(?:edit|proof) .*\\n)*//mg;$fault"
done <<'PLANTED'
indicator|s/^edit 0 14 5 0$/edit 0 14 5 2/m|a bit set to 2|outside its column's field
kept|s/^proof base /proof based /m|a proof under no run's configuration|the runs are
rule|s/^(edit 0 5 6 5\n)/$1$1/m|an edit that leaves its cell as it was|to its own value
rule|s/^proof base 0 \S+$/proof base 0 program/m|a refusal before any rule|before it reads a rule
PLANTED

gate "$@"
