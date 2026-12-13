"""Index resolved names from Lean's .ilean files, keeping the reader build offline.

Run after a Lean code change, from lean/, once the affected libraries build.
The stored positions count non-comment tokens, so editing a lesson or a
docstring does not require a compiler or change the destinations.
"""
from __future__ import annotations

import argparse
from bisect import bisect_right
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import render_textbook as reader

ROOT = Path(__file__).resolve().parents[1]
MATHLIB = ROOT.parent / "lean-mathlib"
INDEX = ROOT / "book/register/lean-references.json"


def key(module):
    return module.path.removesuffix(".lean").replace("/", ".")


def analysis_modules():
    for p in sorted((MATHLIB / "CollatzAnalysis").rglob("*.lean")):
        yield reader.parse_module(p.relative_to(MATHLIB).as_posix(), p.stem, p.read_text())


def analysis(module):
    return module.path.startswith("CollatzAnalysis/")


def anchor(module, d):
    if analysis(module):
        return "lookup-" + d.qualified_name
    return d.anchor


def tokens(module):
    masked, _ = reader.lex_lean(module.source)
    # Keep literals in the fingerprint. Only comments can change freely.
    clean = list(masked)
    for tok in module.tokens:
        if tok.kind in {"string", "character", "quoted_identifier"}:
            clean[tok.start:tok.end] = module.source[tok.start:tok.end]
    pieces = list(re.finditer(r"\S+", "".join(clean)))
    digest = sha256("\0".join(m[0] for m in pieces).encode()).hexdigest()
    return pieces, digest


def targets(modules):
    names = {}
    for module in modules:
        for d in module.declarations:
            if analysis(module) and d.is_private:
                continue
            name = d.qualified_name
            if d.is_private:
                name = "_private." + key(module) + ".0." + name
            if name in names:
                raise reader.RenderError(f"Duplicate name {name}")
            names[name] = module, d
    return names


def column(line, col):
    # LSP line and column positions start at zero. Columns count UTF-16 units.
    return len(line.encode("utf-16-le")[:2*col].decode("utf-16-le"))


def positions(module, names):
    base = MATHLIB if analysis(module) else ROOT
    file = base / ".lake/build/lib/lean" / Path(module.path).with_suffix(".ilean")
    record = json.loads(file.read_text())
    if record["module"] != key(module) or record["version"] != 6:
        raise reader.RenderError(f"Check Lean's reference format for {module.path}")
    lines = module.source.splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))
    words, digest = tokens(module)
    starts = [w.start() for w in words]
    uses = defaultdict(list)
    known = set()
    refs = record["references"]
    for sym, info in zip(refs[::2], refs[1::2], strict=True):
        if sym[0] != 0:
            continue
        full = sym[2]
        found = names.get(full)
        if found is None:
            # The natural place to read a field or a constructor is its type.
            parent = names.get(full.rpartition(".")[0])
            if parent is None or parent[1].kind not in {"inductive", "structure", "class"}:
                continue
            found = parent
        target, decl = found
        dest = anchor(target, decl)
        for row, a, end_row, b, *_ in info["usages"]:
            if row != end_row or row >= len(lines):
                raise reader.RenderError(f"Check usage of {full} in {module.path} at {row+1}")
            left = offsets[row] + column(lines[row], a)
            right = offsets[row] + column(lines[row], b)
            literal = module.source[left:right]
            k = bisect_right(starts, left) - 1
            if not literal or not (full == literal or full.endswith("." + literal.removeprefix("."))) or k < 0 or right > words[k].end():
                raise reader.RenderError(f"Rebuild {key(module)}. Expected {full} at {row+1}, found {literal!r}")
            if (left, right) in known:
                raise reader.RenderError(f"Ambiguous reference at {module.path}:{row+1}")
            known.add((left, right))
            uses[dest].append([k, left - starts[k], right - left])
    return {"tokens": digest, "references": {k: sorted(a) for k, a in sorted(uses.items())}}


def read(modules):
    saved = json.loads(INDEX.read_text())
    if set(saved) != {key(m) for m in modules}:
        raise reader.RenderError("Module list changed. Refresh the Lean references.")
    links = defaultdict(list)
    for module in modules:
        source = saved[key(module)]
        words, digest = tokens(module)
        if digest != source["tokens"]:
            raise reader.RenderError(f"Rebuild {key(module)} and run scripts/lean_references.py")
        starts = [d.start for d in module.declarations]
        for dest, uses in source["references"].items():
            for k, offset, length in uses:
                left = words[k].start() + offset
                right = left + length
                owner = bisect_right(starts, left) - 1
                if owner < 0:
                    continue
                d = module.declarations[owner]
                if right > d.end or (analysis(module) and d.is_private) or dest == anchor(module, d):
                    continue
                links[anchor(module, d)].append((left - d.start, right - d.start, dest))
    return {k: sorted(v) for k, v in links.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare with a fresh extraction")
    parser.add_argument("--core", action="store_true",
                        help="Read only the fast project's .ilean files and preserve unchanged Mathlib rows")
    args = parser.parse_args()
    paths = sorted((ROOT / "book").glob("chapter??.json"))
    modules = [m for p in paths for m in reader.load_manifest(p, ROOT)[1]] + list(analysis_modules())
    names = targets(modules)
    prior = json.loads(INDEX.read_text()) if args.core else {}
    records = {}
    for m in modules:
        name = key(m)
        if args.core and analysis(m):
            if prior.get(name, {}).get("tokens") != tokens(m)[1]:
                raise reader.RenderError(f"{name} changed. Rebuild the Mathlib project and refresh both.")
            records[name] = prior[name]
        else:
            records[name] = positions(m, names)
    available = {anchor(m, d) for m, d in names.values()}
    for name, row in records.items():
        lost = row["references"].keys() - available
        if lost:
            raise reader.RenderError(f"Rebuild {name} with the current library. Missing {sorted(lost)}")
    entries = []
    for name in sorted(records):
        row = records[name]
        items = ",\n".join(f'    {json.dumps(k)}: {json.dumps(v, separators=(",", ":"))}'
                           for k, v in row["references"].items())
        entries.append(f'  {json.dumps(name)}: {{"tokens": "{row["tokens"]}", "references": {{\n'
                       + items + '\n  }}')
    text = "{\n" + ",\n".join(entries) + "\n}\n"
    if args.check:
        if text != INDEX.read_text():
            raise reader.RenderError("The Lean references are stale")
    else:
        INDEX.write_text(text)
    print(f"{len(records)} modules, {sum(map(len, read(modules).values()))} resolved uses in declaration bodies")


if __name__ == "__main__":
    main()
