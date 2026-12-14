# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

"""Freeze the declarations the theorems trust by the SHA-256 of their terms.

lake env python3 -I tools/fingerprints.py (check|record) RECORD ROOT... -- NAME...

Each subterm `Fingerprints.lean` writes is hashed with SHA-256 over its children's digests,
and any declaration changed under its recorded fingerprint needs SHA-256 to collide.
"""

import hashlib
import os
import pathlib
import re
import subprocess
import sys

WALK = pathlib.Path(__file__).resolve().parent / "Fingerprints.lean"
RECORD_LINE = re.compile(r"([0-9a-f]{64}) (\S.*)")


class Refusal(Exception):
    pass


def digest(line: str, digests: list[str]) -> str:
    tokens = line.split(" ")
    for i, token in enumerate(tokens):
        if not token.startswith("@"):
            continue
        child = token[1:]
        if not child.isdecimal() or int(child) >= len(digests):
            raise Refusal(f"the walk names a line it has not written: '{line}'")
        tokens[i] = "@" + digests[int(child)]
    return hashlib.sha256(" ".join(tokens).encode()).hexdigest()


def walk(roots: list[str], names: list[str]) -> dict[str, str]:
    """Each declaration the walk writes, by name, with its fingerprint."""
    env = dict(os.environ)
    search_path = env.pop("LEAN_PATH", "")
    command = ["lean", "-DwarningAsError=true", "--run", str(WALK), search_path, *roots, "--",
               *names]
    digests: list[str] = []
    prints: dict[str, str] = {}
    held = None
    with subprocess.Popen(command, env=env, stdout=subprocess.PIPE, text=True,
                          encoding="utf-8") as lean:
        for line in lean.stdout:
            line = line.removesuffix("\n")
            if line.startswith("= "):
                name = line[2:]
                if held is None or name in prints:
                    raise Refusal(f"the walk writes {name} out of turn")
                prints[name], held = held, None
            elif held is not None:
                raise Refusal(f"the walk writes '{line}' between a declaration and its name")
            elif line.startswith("# "):
                held = digest(line, digests)
            else:
                digests.append(digest(line, digests))
    if lean.returncode != 0:
        raise Refusal(f"the walk exited with status {lean.returncode}")
    if held is not None:
        raise Refusal("the walk ends between a declaration and its name")
    return prints


def read_record(record: pathlib.Path) -> dict[str, str]:
    if not record.is_file():
        raise Refusal(f"no record at {record}")
    recorded: dict[str, str] = {}
    for number, line in enumerate(record.read_text(encoding="utf-8").splitlines(), 1):
        match = RECORD_LINE.fullmatch(line)
        if match is None:
            raise Refusal(f"{record}:{number} is not '<sha256> <name>'")
        fingerprint, name = match.groups()
        if name in recorded:
            raise Refusal(f"{record}:{number} records {name} a second time")
        recorded[name] = fingerprint
    return recorded


def main(argv: list[str]) -> int:
    usage = "usage: fingerprints.py (check|record) RECORD ROOT... -- NAME..."
    if len(argv) < 2 or argv[0] not in ("check", "record") or "--" not in argv[2:]:
        print(usage, file=sys.stderr)
        return 2
    mode, record = argv[0], pathlib.Path(argv[1])
    split = argv.index("--", 2)
    roots, names = argv[2:split], argv[split + 1:]
    if not roots or not names:
        print(usage, file=sys.stderr)
        return 2
    try:
        recorded = read_record(record) if mode == "check" else {}
        prints = walk(roots, names)
    except (OSError, Refusal) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    reached = ", ".join(names)
    if mode == "record":
        record.write_text("".join(f"{prints[name]} {name}\n" for name in sorted(prints)),
                          encoding="utf-8")
        print(f"fingerprints: recorded {len(prints)} declarations reached from {reached}")
        return 0
    differ = []
    for name, fingerprint in sorted(prints.items()):
        if name not in recorded:
            differ.append(f"unrecorded: {name}")
        elif recorded[name] != fingerprint:
            differ.append(f"changed: {name}")
    differ += [f"missing: {name}" for name in sorted(recorded) if name not in prints]
    for line in differ:
        print(f"error: {line}", file=sys.stderr)
    if differ:
        print(f"fingerprints: {len(differ)} declarations differ from {record}", file=sys.stderr)
        return 1
    print(f"fingerprints: {len(prints)} declarations reached from {reached} match {record}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
