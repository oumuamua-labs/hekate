#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
project_path=${LEAN_PATH:-}
unset LEAN_PATH
exec lean -DwarningAsError=true --run "$here/Export.lean" "$project_path" "$@"
