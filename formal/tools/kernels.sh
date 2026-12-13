#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

# Checks an export from tools/export.sh with two kernels besides the build's: Lean's own replaying
# it into an empty environment, which catches a declaration that entered the build unchecked, and
# nanoda, an independent implementation admitting only the three axioms, which catches a bug in
# Lean's kernel. Both run at once and both must accept.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

if [[ $# -ne 1 || ! -f $1 ]]; then
  echo "usage: kernels.sh EXPORT" >&2
  exit 2
fi
export_file=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
if [[ $export_file == *[\"\\]* ]]; then
  echo "error: the export path $export_file holds a quote or a backslash" >&2
  exit 2
fi

bin=$(lean --print-prefix)/bin
mkdir -p .lake
work=$(mktemp -d .lake/kernels.XXXXXX)
trap 'rm -rf "$work"' EXIT

cat > "$work/nanoda.json" <<EOF
{
  "export_file_path": "$export_file",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF

"$bin/leanchecker" --from-export "$export_file" > "$work/lean.log" 2>&1 &
lean=$!
"$bin/nanoda_bin" "$work/nanoda.json" > "$work/nanoda.log" 2>&1 &
nanoda=$!

failed=0
if wait "$lean" && grep -qx 'Lean default kernel accepts the solution' "$work/lean.log"; then
  echo "kernels: Lean's kernel accepts the export, replayed into an empty environment"
else
  echo "error: Lean's kernel refuses the export:" >&2
  cat "$work/lean.log" >&2
  failed=1
fi

checked='Checked [0-9]* declarations with no typechecker errors'
if wait "$nanoda" && count=$(grep -o "$checked" "$work/nanoda.log" | grep -o '[0-9]*'); then
  echo "kernels: nanoda checks $count declarations, admitting propext, Classical.choice, Quot.sound"
else
  echo "error: nanoda refuses the export:" >&2
  cat "$work/nanoda.log" >&2
  failed=1
fi

exit "$failed"
