#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

# Every check of the gate, in order.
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
  Hekate.Program.satCheck_iff Hekate.Tests.unordered_accepted
)

python3 -I tools/escape_scan.py .
python3 -I tools/pins.py check pins.txt pins.toml .
lake build Hekate HekateTests CrossData
lake env bash tools/axioms.sh .:Hekate .:HekateTests
lake env python3 -I tools/fingerprints.py check fingerprints.txt Hekate HekateTests -- \
  "${frozen[@]}"
lake env bash tools/export.sh Hekate HekateTests > .lake/export.ndjson
bash tools/kernels.sh .lake/export.ndjson
rm .lake/export.ndjson
lake env lean -DwarningAsError=true --run tools/Cross.lean data
bash tools/controls.sh
