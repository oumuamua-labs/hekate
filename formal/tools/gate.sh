#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

# The gate of one formal package. Its check.sh sets `libraries`, `frozen` and `cross`, the
# cross-check with its records, sources this file, may set `extra` to one more command that
# runs beside the last checks, then calls `plant` for each control and finally `gate`.

tools=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=.lake/gate
extra=()
planted=()
faults=()
messages=()

rm -rf "$work"
mkdir -p "$work/controls"
trap 'kill $(jobs -p) 2>/dev/null || true; rm -rf "$work"' EXIT

# Plants the perl program `fault`, run over the whole record, in a copy of `record` that the
# cross-check must refuse with `message`. An empty fault plants the record as it is, and
# `dir` as fifth argument hands the cross-check the copy's directory in place of the file.
plant() {
  local record=$1 what=$2 message=$3 fault=$4 unit=${5:-file}
  local copy
  copy="$work/controls/${#planted[@]}/$(basename "$record")"
  mkdir -p "$(dirname "$copy")"
  cp "$record" "$copy"
  if [[ -n $fault ]]; then
    perl -0pi -e "$fault" "$copy"
    if cmp -s "$record" "$copy"; then
      echo "control failed: no fault planted for $what" >&2
      exit 1
    fi
  fi
  if [[ $unit == dir ]]; then
    copy=$(dirname "$copy")
  fi
  planted+=("$copy")
  faults+=("$what")
  messages+=("$message")
}

manifests() {
  python3 -I - "$tools/../lake-manifest.json" <<'EOF'
import json, sys
revs = lambda path: {p["name"]: p.get("rev") for p in json.load(open(path))["packages"]
                     if p.get("type") == "git"}
if revs("lake-manifest.json") != revs(sys.argv[1]):
    sys.exit("manifests: a dependency revision differs from the model's lake-manifest.json")
print("manifests: every dependency at the model's revision")
EOF
}

export_build() {
  lake env bash "$tools/export.sh" "${libraries[@]}" > "$work/export.ndjson"
}

# Runs the cross-check over its records and every planted copy, split round-robin across one
# process per core, and requires it to accept each record and refuse each copy as planted.
cross_checks() {
  local inputs=("${cross[@]:1}" "${planted[@]}") group=() pids=() pid procs p i
  local output lines record verdict
  procs=$(getconf _NPROCESSORS_ONLN)
  if (( ${#inputs[@]} < procs )); then
    procs=${#inputs[@]}
  fi
  for (( p = 0; p < procs; p++ )); do
    group=()
    for (( i = p; i < ${#inputs[@]}; i += procs )); do
      group+=("${inputs[$i]}")
    done
    lake env lean -DwarningAsError=true --run "${cross[0]}" "${group[@]}" \
      > "$work/cross.$p.log" 2>&1 &
    pids+=($!)
  done
  for pid in "${pids[@]}"; do
    wait "$pid" || true
  done
  output=$(cat "$work"/cross.*.log)
  for record in "${cross[@]:1}"; do
    lines=$(grep -F -- "cross-check: $record: " <<<"$output" || true)
    if [[ -z $lines || $lines == *"cross-check: $record: refused: "* ]]; then
      echo "cross-check failed on $record:" >&2
      echo "$output" >&2
      return 1
    fi
    echo "$lines"
  done
  for i in "${!planted[@]}"; do
    verdict=$(grep -F -- "cross-check: ${planted[$i]}: refused: " <<<"$output" || true)
    if [[ -z $verdict ]]; then
      echo "control failed: ${faults[$i]} was not refused:" >&2
      echo "$output" >&2
      return 1
    fi
    if [[ $verdict != *"${messages[$i]}"* ]]; then
      echo "control failed: ${faults[$i]} was refused without '${messages[$i]}':" >&2
      echo "$verdict" >&2
      return 1
    fi
    echo "control: ${faults[$i]} refused"
  done
}

# Runs job `$1`, a function of this file or `extra`, and reports how long it took.
timed_job() {
  local name=$1 start=$SECONDS status=0
  case $name in
    extra) "${extra[@]}" || status=$? ;;
    *) "$name" || status=$? ;;
  esac
  echo "gate: $name took $(( SECONDS - start )) s"
  return "$status"
}

# Runs the named jobs at once and prints their output in the order named,
# failing if any job failed.
run_jobs() {
  local names=("$@") pids=() failed=0 i
  for i in "${!names[@]}"; do
    timed_job "${names[$i]}" > "$work/${names[$i]}.log" 2>&1 &
    pids+=($!)
  done
  for i in "${!names[@]}"; do
    if wait "${pids[$i]}"; then
      cat "$work/${names[$i]}.log"
    else
      cat "$work/${names[$i]}.log" >&2
      echo "gate: ${names[$i]} failed" >&2
      failed=1
    fi
  done
  return "$failed"
}

axioms() {
  local scopes=() library
  for library in "${libraries[@]}"; do
    scopes+=(".:$library")
  done
  lake env bash "$tools/axioms.sh" "${scopes[@]}"
}

fingerprints() {
  lake env python3 -I "$tools/fingerprints.py" check fingerprints.txt "${libraries[@]}" -- \
    "${frozen[@]}"
}

kernels() {
  bash "$tools/kernels.sh" "$PWD/$work/export.ndjson"
}

# Whether job `$1` runs: every job when the gate names none, else only the jobs it names.
selected() {
  local job=$1 name
  shift
  if (( $# == 0 )); then
    return 0
  fi
  for name in "$@"; do
    if [[ $name == "$job" ]]; then
      return 0
    fi
  done
  return 1
}

# Runs the jobs named, or all of them, after the scans and the build every job needs.
gate() {
  local job imports first=() last=()
  for job in "$@"; do
    case $job in
      axioms | fingerprints | kernels | cross | extra) ;;
      *)
        echo "gate: no job '$job', the jobs are axioms fingerprints kernels cross extra" >&2
        return 2
        ;;
    esac
  done
  python3 -I "$tools/escape_scan.py" .
  python3 -I "$tools/pins.py" check pins.txt pins.toml .
  if [[ $(pwd -P) != "$(cd "$tools/.." && pwd -P)" ]]; then
    manifests
  fi
  read -r -a imports <<<"$(sed -n 's/^import /+/p' "${cross[0]}" | tr '\n' ' ')"
  lake build "${libraries[@]}" "${imports[@]}"
  if selected axioms "$@"; then
    first+=(axioms)
  fi
  if selected fingerprints "$@"; then
    first+=(fingerprints)
  fi
  if selected kernels "$@"; then
    first+=(export_build)
    last+=(kernels)
  fi
  if selected cross "$@"; then
    last+=(cross_checks)
  fi
  if (( ${#extra[@]} )) && selected extra "$@"; then
    last+=(extra)
  fi
  # The export and the axiom scan read every module under the libraries, where the model's
  # own controls plant modules, and those controls start only after both have finished.
  if (( ${#first[@]} )); then
    run_jobs "${first[@]}"
  fi
  if (( ${#last[@]} )); then
    run_jobs "${last[@]}"
  fi
}
