# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: AGPL-3.0-only

"""Pin each Rust item a transcription cites to the hash of its tokens.

python3 -I tools/pins.py (check|record) RECORD CONFIG DIR...

Each backticked Rust path in the `.lean` files under each DIR, the language's own aside,
must resolve to one item of the crates in CONFIG, and RECORD holds its SHA-256 by full path.
"""

import dataclasses
import hashlib
import io
import os
import pathlib
import re
import shutil
import sys
import tarfile
import tomllib

LANGUAGE = {
    "alloc", "bool", "char", "core", "f32", "f64", "i8", "i16", "i32", "i64", "i128", "isize",
    "std", "str", "u8", "u16", "u32", "u64", "u128", "usize",
}
CITATION = re.compile(r"`([A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)+)`")
SPAN = re.compile(r"`([^`\n]+)`")
PATHLIKE = re.compile(r"\w::\w")
RAW = re.compile(r'[bc]?r(#*)"')
TYPES = {"struct", "enum", "union", "trait", "type"}
CLOSE = {"(": ")", "[": "]", "{": "}"}


class Refusal(Exception):
    pass


@dataclasses.dataclass
class Item:
    kind: str
    name: str | None
    start: int
    end: int


@dataclasses.dataclass
class Module:
    crate: str
    path: tuple[str, ...]
    file: pathlib.Path
    tokens: list[str]
    start: int
    stop: int
    directory: pathlib.Path
    items: list[Item] = dataclasses.field(default_factory=list)


def block_comment_end(source: str, i: int) -> int:
    depth = 0
    while i < len(source):
        if source.startswith("/*", i):
            depth += 1
            i += 2
        elif source.startswith("*/", i):
            depth -= 1
            i += 2
            if depth == 0:
                return i
        else:
            i += 1
    raise Refusal("a block comment is not closed")


def tokenize(source: str) -> list[str]:
    """Rust's tokens, comments dropped: a literal is one token, punctuation one a character."""
    tokens = []
    i, n = 0, len(source)
    while i < n:
        c = source[i]
        word = lambda k: k < n and (source[k].isalnum() or source[k] == "_")
        if c.isspace():
            i += 1
        elif source.startswith("//", i):
            end = source.find("\n", i)
            i = n if end < 0 else end
        elif source.startswith("/*", i):
            i = block_comment_end(source, i)
        elif raw := RAW.match(source, i):
            close = '"' + raw.group(1)
            end = source.find(close, raw.end())
            if end < 0:
                raise Refusal("a raw string is not closed")
            tokens.append(source[i:end + len(close)])
            i = end + len(close)
        elif c == '"' or (c in "bc" and source.startswith('"', i + 1)):
            start = i
            i += 1 if c == '"' else 2
            while i < n and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            tokens.append(source[start:i + 1])
            i += 1
        elif c == "'" or (c == "b" and source.startswith("'", i + 1)):
            start = i
            j = i + 1 if c == "'" else i + 2
            if j < n and source[j] == "\\":
                end = source.find("'", j + 2)
                if end < 0:
                    raise Refusal("a character literal is not closed")
                tokens.append(source[start:end + 1])
                i = end + 1
            elif j + 1 < n and source[j + 1] == "'":
                tokens.append(source[start:j + 2])
                i = j + 2
            else:
                k = j
                while word(k):
                    k += 1
                tokens.append(source[start:k])
                i = k
        elif c.isalpha() or c == "_":
            start = i
            raw_identifier = source.startswith("r#", i) and i + 2 < n
            if raw_identifier and (source[i + 2].isalpha() or source[i + 2] == "_"):
                i += 2
            while word(i):
                i += 1
            tokens.append(source[start:i])
        elif c.isdigit():
            start = i
            while word(i):
                i += 1
            if source.startswith(".", i) and i + 1 < n and source[i + 1].isdigit():
                i += 1
                while word(i):
                    i += 1
            decimal = not source.startswith(("0x", "0o", "0b"), start)
            if decimal and source[i - 1] in "eE" and i < n and source[i] in "+-":
                i += 1
                while i < n and (source[i].isdigit() or source[i] == "_"):
                    i += 1
            tokens.append(source[start:i])
        else:
            tokens.append(c)
            i += 1
    return tokens


def matching(tokens: list[str], i: int) -> int:
    """The index of the bracket that closes the one at `i`."""
    stack = []
    for k in range(i, len(tokens)):
        if tokens[k] in CLOSE:
            stack.append(CLOSE[tokens[k]])
        elif tokens[k] in (")", "]", "}"):
            if not stack or stack.pop() != tokens[k]:
                raise Refusal(f"a '{tokens[k]}' closes nothing")
            if not stack:
                return k
    raise Refusal(f"a '{tokens[i]}' is not closed")


def item_end(tokens: list[str], i: int, stop: int) -> int:
    """The last token of the item at `i`: its `;`, or the `}` closing its first block.

    A `const` or `static` runs to its `;`, past the blocks its initializer holds.
    """
    k = i
    through = tokens[i] in ("const", "static")
    while k < stop:
        match tokens[k]:
            case ";":
                return k
            case "{" if not through:
                return matching(tokens, k)
            case "(" | "[" | "{":
                k = matching(tokens, k) + 1
            case _:
                k += 1
    raise Refusal("an item runs past the end of its module")


def classify(tokens: list[str], k: int, stop: int) -> tuple[str, str | None, int]:
    """The kind and name of the item whose qualifiers start at `k`, and its last token."""
    if tokens[k] == "pub":
        k += 1
        if tokens[k] == "(":
            k = matching(tokens, k) + 1
    while tokens[k] in ("default", "async", "unsafe", "extern", "const") and k + 1 < stop:
        if tokens[k] == "const" and tokens[k + 1] not in ("fn", "unsafe", "async", "extern"):
            break
        if tokens[k] == "extern" and tokens[k + 1] == "crate":
            break
        k += 2 if tokens[k] == "extern" and tokens[k + 1].startswith('"') else 1
    keyword = tokens[k]
    end = item_end(tokens, k, stop)
    match keyword:
        case "fn" | "struct" | "enum" | "union" | "trait" | "type" | "mod" | "const":
            return keyword, tokens[k + 1], end
        case "static":
            return keyword, tokens[k + 2] if tokens[k + 1] == "mut" else tokens[k + 1], end
        case "macro_rules":
            return "macro", tokens[k + 2], end
        case "define_columns" if tokens[k + 1 : k + 3] == ["!", "{"]:
            # `define_columns! { pub Name { … } }` declares the struct `Name`.
            n = k + 3
            if tokens[n] == "pub":
                n += 1
                if tokens[n] == "(":
                    n = matching(tokens, n) + 1
            return "struct", tokens[n], end
        case "impl" | "use" | "extern":
            return keyword, None, end
        case _:
            return "other", None, end


def items(tokens: list[str], start: int, stop: int) -> list[Item]:
    found = []
    k = start
    while k < stop:
        if tokens[k] == ";":
            k += 1
            continue
        begin = k
        while k < stop and tokens[k] == "#":
            inner = tokens[k + 1] == "!"
            k = matching(tokens, k + 2 if inner else k + 1) + 1
            if inner:
                begin = k
        if k >= stop:
            break
        kind, name, end = classify(tokens, k, stop)
        found.append(Item(kind, name, begin, end))
        k = end + 1
    return found


def body(tokens: list[str], item: Item) -> tuple[int, int] | None:
    """The token range inside the item's first block at depth 0, if it has one."""
    k = item.start
    while k <= item.end:
        if tokens[k] == "{":
            return k + 1, matching(tokens, k)
        if tokens[k] in ("(", "["):
            k = matching(tokens, k) + 1
        else:
            k += 1
    return None


def impl_self(tokens: list[str], item: Item) -> str | None:
    """The name of the type an `impl` block is for."""
    span = body(tokens, item)
    head = tokens[item.start:span[0] - 1] if span else []
    k = head.index("impl") + 1
    depth = 0
    names = []
    for i in range(k, len(head)):
        t = head[i]
        if t == "<" and not (i > 0 and head[i - 1] == "-"):
            depth += 1
        elif t == ">" and not (i > 0 and head[i - 1] == "-"):
            depth -= 1
        elif depth == 0 and t == "where":
            break
        elif depth == 0 and t == "for":
            names = []
        elif depth == 0 and (t[0].isalpha() or t[0] == "_") and t not in ("dyn", "mut", "impl"):
            names.append(t)
    return names[-1] if names else None


def variants(tokens: list[str], item: Item) -> set[str]:
    span = body(tokens, item)
    names = set()
    if not span:
        return names
    k, stop = span
    expect = True
    while k < stop:
        t = tokens[k]
        if t == "#":
            k = matching(tokens, k + 1) + 1
            continue
        if expect and (t[0].isalpha() or t[0] == "_"):
            names.add(t)
            expect = False
        elif t in CLOSE:
            k = matching(tokens, k) + 1
            continue
        elif t == ",":
            expect = True
        k += 1
    return names


class Crate:
    def __init__(self, name: str, file: pathlib.Path, anchors: bool):
        if not file.is_file():
            raise Refusal(f"crate {name} has no {file}")
        self.name = name
        self.anchors = anchors
        self.root = self.load(name, (), file, file.parent)
        self.modules = []
        self.walk(self.root)

    @staticmethod
    def load(crate, path, file, directory) -> Module:
        tokens = tokenize(file.read_text())
        module = Module(crate, path, file, tokens, 0, len(tokens), directory)
        module.items = items(tokens, 0, len(tokens))
        return module

    def child(self, module: Module, item: Item) -> Module:
        tokens = module.tokens
        span = body(tokens, item)
        if span:
            child = Module(module.crate, module.path + (item.name,), module.file, tokens, *span,
                           module.directory / item.name)
            child.items = items(tokens, *span)
            return child
        attribute = re.search(r'#\[path="([^"]*)"\]', "".join(tokens[item.start:item.end]))
        if attribute:
            candidates = [module.file.parent / attribute.group(1)]
        else:
            candidates = [module.directory / f"{item.name}.rs",
                          module.directory / item.name / "mod.rs"]
        for file in candidates:
            if file.is_file():
                directory = file.parent if file.name == "mod.rs" else file.with_suffix("")
                return self.load(module.crate, module.path + (item.name,), file, directory)
        raise Refusal(f"module {'::'.join((module.crate,) + module.path + (item.name,))} "
                      f"has no file among {[str(c) for c in candidates]}")

    def walk(self, module: Module) -> None:
        self.modules.append(module)
        module.children = {}
        for item in module.items:
            if item.kind == "mod":
                child = self.child(module, item)
                module.children[item.name] = child
                self.walk(child)


def member(crate: Crate, module: Module, item: Item, rest: list[str]) -> tuple[str, list[str]]:
    """The tokens a path names past `item`, and the path's last segments."""
    tokens = module.tokens
    if not rest:
        return item.name, tokens[item.start:item.end + 1]
    if len(rest) > 1:
        raise Refusal(f"nothing is cited below {item.name}::{rest[0]}")
    name = rest[0]
    if item.kind == "enum" and name in variants(tokens, item):
        return f"{item.name}::{name}", tokens[item.start:item.end + 1]
    if item.kind == "trait":
        span = body(tokens, item)
        inner = [i for i in items(tokens, *span) if i.name == name] if span else []
        if len(inner) == 1:
            return f"{item.name}::{name}", tokens[inner[0].start:inner[0].end + 1]
        raise Refusal(f"trait {item.name} has no single item {name}")
    found = []
    for other in crate.modules:
        for block in other.items:
            if block.kind != "impl" or impl_self(other.tokens, block) != item.name:
                continue
            span = body(other.tokens, block)
            for inner in items(other.tokens, *span) if span else []:
                if inner.name == name:
                    found.append(other.tokens[inner.start:inner.end + 1])
    if len(found) != 1:
        raise Refusal(f"{len(found)} impl items named {name} for {item.name}")
    return f"{item.name}::{name}", found[0]


def resolve(crates: dict[str, Crate], citation: str) -> tuple[str, list[str]]:
    """A citation's full path and the tokens it names."""
    segments = citation.split("::")
    if segments[0] in crates:
        crate = crates[segments[0]]
        module, rest = crate.root, segments[1:]
    else:
        anchors = []
        for crate in (c for c in crates.values() if c.anchors):
            for module in crate.modules:
                anchors += [(crate, module, item) for item in module.items
                            if item.name == segments[0] and item.kind in TYPES | {"mod"}]
        if len(anchors) != 1:
            places = ["::".join((m.crate,) + m.path) for _, m, _ in anchors]
            raise Refusal(f"{segments[0]} is defined in {places or 'no configured crate'}")
        crate, module, item = anchors[0]
        if item.kind == "mod":
            module, rest = module.children[item.name], segments[1:]
        else:
            last, tokens = member(crate, module, item, segments[1:])
            return "::".join((crate.name,) + module.path + (last,)), tokens
    while rest and rest[0] in module.children:
        module, rest = module.children[rest[0]], rest[1:]
    prefix = (crate.name,) + module.path
    if not rest:
        return "::".join(prefix), module.tokens[module.start:module.stop]
    named = [i for i in module.items if i.name == rest[0] and i.kind not in ("impl", "use")]
    if len(named) != 1:
        raise Refusal(f"{'::'.join(prefix)} has {len(named)} items named {rest[0]}")
    last, tokens = member(crate, module, named[0], rest[1:])
    return "::".join(prefix + (last,)), tokens


def crate_root(name: str, spec: dict, base: pathlib.Path) -> pathlib.Path:
    """A configured crate's root file."""
    match spec:
        case {"path": path}:
            return (base / path).resolve() / "src" / "lib.rs"
        case {"root": file}:
            return (base / file).resolve()
        case {"registry": package, "lock": lock}:
            entries = [p for p in tomllib.loads((base / lock).read_text())["package"]
                       if p["name"] == package]
            if len(entries) != 1 or "checksum" not in entries[0]:
                raise Refusal(f"{lock} resolves {package} to "
                              f"{[p['version'] for p in entries] or 'nothing'} with a checksum")
            version, checksum = entries[0]["version"], entries[0]["checksum"]
            home = pathlib.Path(os.environ.get("CARGO_HOME", pathlib.Path.home() / ".cargo"))
            found = sorted((home / "registry" / "cache").glob(f"*/{package}-{version}.crate"))
            if not found:
                raise Refusal(f"{package} {version} is not in {home}/registry/cache: "
                              f"cargo fetch fetches it")
            archive = found[0].read_bytes()
            if hashlib.sha256(archive).hexdigest() != checksum:
                raise Refusal(f"{found[0]} is not the {package} {version} that {lock} pins")
            target = base / ".lake" / "pins" / name
            shutil.rmtree(target, ignore_errors=True)
            with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
                tar.extractall(target, filter="data")
            return target / f"{package}-{version}" / "src" / "lib.rs"
        case _:
            raise Refusal(f"crate {name}: a source is {{ path = ... }}, {{ root = ... }} or "
                          f"{{ registry = ..., lock = ... }}")


def citations(dirs: list[pathlib.Path]) -> list[tuple[pathlib.Path, int, str, bool]]:
    """Each backticked path with its place, and whether it is a citation a pin resolves."""
    found = []
    for directory in dirs:
        for file in sorted(directory.rglob("*.lean")):
            if ".lake" in file.relative_to(directory).parts:
                continue
            text = file.read_text()
            for match in SPAN.finditer(text):
                if PATHLIKE.search(match.group(1)):
                    line = text.count("\n", 0, match.start()) + 1
                    found.append((file, line, match.group(1), bool(CITATION.fullmatch(match[0]))))
    return found


def main(argv: list[str]) -> int:
    usage = "usage: pins.py (check|record) RECORD CONFIG DIR..."
    if len(argv) < 4 or argv[0] not in ("check", "record"):
        print(usage, file=sys.stderr)
        return 2
    mode, record, config = argv[0], pathlib.Path(argv[1]), pathlib.Path(argv[2])
    dirs = [pathlib.Path(d) for d in argv[3:]]
    try:
        specs = tomllib.loads(config.read_text())["crates"]
        for name, spec in specs.items():
            if not isinstance(spec.get("anchors", True), bool):
                raise Refusal(f"crate {name}: anchors is true or false")
        crates = {
            name: Crate(name, crate_root(name, spec, config.parent), spec.get("anchors", True))
            for name, spec in specs.items()
        }
    except (OSError, KeyError, tomllib.TOMLDecodeError, Refusal) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    pins, failures, cited = {}, [], 0
    for file, line, text, canonical in citations(dirs):
        if canonical and text.split("::")[0] in LANGUAGE:
            continue
        cited += 1
        if not canonical:
            failures.append(f"{file}:{line}: `{text}`: a pin needs the bare path, no call or generics")
            continue
        try:
            path, tokens = resolve(crates, text)
        except Refusal as error:
            failures.append(f"{file}:{line}: `{text}`: {error}")
            continue
        pins[path] = hashlib.sha256("\0".join(tokens).encode()).hexdigest()
    for failure in failures:
        print(f"error: {failure}", file=sys.stderr)
    if failures:
        print(f"pins: {len(failures)} of {cited} citations resolve to no single item",
              file=sys.stderr)
        return 1
    if not cited:
        print(f"error: no citation of a configured crate under {[str(d) for d in dirs]}",
              file=sys.stderr)
        return 1
    lines = sorted(f"{h} {path}" for path, h in pins.items())
    if mode == "record":
        record.write_text("".join(line + "\n" for line in lines))
        print(f"pins: recorded {len(lines)} items from {cited} citations")
        return 0
    if not record.is_file():
        print(f"error: no record at {record}", file=sys.stderr)
        return 1
    recorded = {}
    for number, line in enumerate(record.read_text().splitlines(), 1):
        digest, _, path = line.partition(" ")
        if len(digest) != 64 or not path:
            print(f"error: {record}:{number} is not '<sha256> <path>'", file=sys.stderr)
            return 1
        recorded[path] = digest
    differ = []
    for path, digest in sorted(pins.items()):
        if path not in recorded:
            differ.append(f"unrecorded: {path}")
        elif recorded[path] != digest:
            differ.append(f"changed: {path}")
    differ += [f"missing: {path}" for path in sorted(recorded) if path not in pins]
    for line in differ:
        print(f"error: {line}", file=sys.stderr)
    if differ:
        print(f"pins: {len(differ)} items differ from {record}", file=sys.stderr)
        return 1
    print(f"pins: {len(pins)} items from {cited} citations match {record}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
