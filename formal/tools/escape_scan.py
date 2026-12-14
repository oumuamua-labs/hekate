# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

"""Refuse every construct that escapes the kernel or runs code while the model builds.

python3 -I tools/escape_scan.py DIR...

Comments and literals are blanked, and each string is read both plain and interpolated,
since only the parser tells them apart. A file passes when neither reading shows an escape.
"""

import pathlib
import re
import sys
import unicodedata

WORDS = [
    "sorry",
    "sorryAx",
    "byAsSorry",
    "admit",
    "axiom",
    "native_decide",
    "bv_decide",
    "implemented_by",
    "extern",
    "unsafe",
    "ofReduceBool",
    "ofReduceNat",
    "reduceBool",
    "reduceNat",
    "trustCompiler",
    "skipKernelTC",
    "run_cmd",
    "run_elab",
    "run_meta",
    "run_tac",
    "by_elab",
    "initialize",
    "builtin_initialize",
    "elab",
    "elab_rules",
    "simproc",
    "dsimproc",
    "simproc_decl",
    "dsimproc_decl",
    "builtin_simproc",
    "builtin_dsimproc",
]

PATTERNS = [re.compile(rf"\b{word}\b") for word in WORDS] + [
    re.compile(
        r"(?:@|\battribute\s*)\[[^\]]*?"
        r"\b(?:builtin_)?(?:init|command_elab|term_elab|tactic|simproc|dsimproc)\b"
    ),
    re.compile(r"(?<![\w#])#[A-Za-z_][\w!]*(?![\w!\[])"),
    re.compile(r"\+\s*native\b"),
    re.compile(r"\bnative\s*:=\s*true\b"),
    re.compile(r"set_option\s+«?(autoImplicit|relaxedAutoImplicit|warningAsError|maxRecDepth)\b"),
    re.compile(r"set_option\s+«?linter\b[\w.«»]*"),
    re.compile(r"set_option\s+«?maxHeartbeats»?\s+\S+(?!\S)(?!\s+in\b)"),
]

CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'")
RAW = re.compile(r'r(#*)"')


def identifier(char: str) -> bool:
    return char in "_'!?" or unicodedata.category(char)[0] in "LN"


def strip(source: str, interpolate: bool) -> str:
    """Blank comments and literals, keeping line breaks and «…» identifiers.

    With `interpolate` a string's `{…}` stays code, which may open strings of its own.
    """
    out = []
    i = 0
    depth = 0
    n = len(source)
    in_string = False
    # Per open `{…}` of a string, the braces its code has opened since.
    braces = []

    def blank(end: int) -> None:
        nonlocal i
        out.extend("\n" if c == "\n" else " " for c in source[i:end])
        i = end

    def keep(end: int) -> None:
        nonlocal i
        out.append(source[i:end])
        i = end

    while i < n:
        after_identifier = i > 0 and identifier(source[i - 1])
        if depth > 0:
            if source.startswith("/-", i):
                depth += 1
                blank(i + 2)
            elif source.startswith("-/", i):
                depth -= 1
                blank(i + 2)
            else:
                blank(i + 1)
        elif in_string:
            if source[i] == "\\":
                blank(i + 2)
            elif source[i] == '"':
                in_string = False
                blank(i + 1)
            elif source[i] == "{" and interpolate:
                in_string = False
                braces.append(0)
                keep(i + 1)
            else:
                blank(i + 1)
        elif source.startswith("/-", i):
            depth = 1
            blank(i + 2)
        elif source.startswith("--", i):
            end = source.find("\n", i)
            blank(n if end < 0 else end)
        elif source[i] == "«":
            end = source.find("»", i)
            if end < 0:
                raise ValueError("unterminated «» identifier")
            keep(end + 1)
        elif source[i] == "r" and not after_identifier and RAW.match(source, i):
            hashes = RAW.match(source, i).group(1)
            end = source.find('"' + hashes, RAW.match(source, i).end())
            if end < 0:
                raise ValueError("unterminated raw string")
            blank(end + 1 + len(hashes))
        elif source[i] == '"':
            in_string = True
            blank(i + 1)
        elif source[i] == "'" and not after_identifier and CHAR.match(source, i):
            blank(CHAR.match(source, i).end())
        elif braces and source[i] == "{":
            braces[-1] += 1
            keep(i + 1)
        elif braces and source[i] == "}":
            if braces[-1] == 0:
                braces.pop()
                in_string = True
            else:
                braces[-1] -= 1
            keep(i + 1)
        else:
            keep(i + 1)
    if depth > 0:
        raise ValueError("unterminated block comment")
    if in_string or braces:
        raise ValueError("unterminated string")
    return "".join(out)


def scan(root: pathlib.Path) -> list[str]:
    hits = []
    for path in sorted(root.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        source = path.read_text(encoding="utf-8")
        found = set()
        for interpolate in (False, True):
            try:
                code = strip(source, interpolate)
            except ValueError as error:
                reading = "interpolated" if interpolate else "plain"
                found.add((0, f"{error}, its strings read as {reading}"))
                continue
            for pattern in PATTERNS:
                for match in pattern.finditer(code):
                    number = code.count("\n", 0, match.start()) + 1
                    found.add((number, " ".join(match.group(0).split())))
        hits += [
            f"{path}:{number}: {text}" if number else f"{path}: {text}"
            for number, text in sorted(found)
        ]
    return hits


def main(argv: list[str]) -> int:
    if not argv:
        print("usage: escape_scan.py DIR...", file=sys.stderr)
        return 2
    hits = []
    for arg in argv:
        root = pathlib.Path(arg)
        if not root.is_dir():
            print(f"error: {arg} is not a directory", file=sys.stderr)
            return 2
        hits += scan(root)
    for hit in hits:
        print(f"escape: {hit}", file=sys.stderr)
    if hits:
        return 1
    print("escape scan: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
