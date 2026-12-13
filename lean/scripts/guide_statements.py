"""Select numbered statements and the needed nearby notation from the guide."""
from __future__ import annotations

import json
from pathlib import Path
import re

import render_textbook as reader

SOURCE = "guide/collatz_research_guide.md"
REPOSITORY = "https://github.com/vkuncak/collatz/blob/main/"


def source_links(s, root):
    """Keep the page offline. Only visiting a cited repository file needs GitHub."""
    def link(m):
        name, sep, anchor = m[1].partition("#")
        source = (root / "guide" / name).resolve()
        if not source.is_file() or not source.is_relative_to(root):
            raise reader.RenderError(f"Unknown guide citation {m[1]}")
        return "](" + REPOSITORY + source.relative_to(root).as_posix() + sep + anchor + ")"
    return re.sub(r"\]\((\.\./[^)]+)\)", link, s)


def collect(book: Path):
    root = book.parents[1]
    inventory = json.loads((root / "guide/guide_theorems.json").read_text())
    entries = inventory["statements"]
    ranges = json.loads((book / "register/guide-ranges.json").read_text())
    if not (inventory["count"] == len(entries) == len(ranges)
            and {r["id"] for r in entries} == set(ranges)):
        raise reader.RenderError("The numbered guide statements and selected ranges disagree")
    lines = [""] + (root / SOURCE).read_text().splitlines()
    rows = []
    for r in entries:
        key, line = r["id"], r["line"]
        first, last = ranges[key]
        name = "**" + r["heading"] + "**"
        if not (first <= line <= last and lines[line].startswith(name)
                and lines[first] and not lines[first-1] and lines[last] and not lines[last+1]):
            raise reader.RenderError(f"Check statement boundaries for guide {key}")
        category = r["heading"].split(" ")[0]
        title = r["heading"].removeprefix(category + " " + key).strip().rstrip(".")
        title = title.removeprefix("— ").removeprefix("(").removesuffix(")").split("; ")[-1]
        title = title[0].upper() + title[1:]
        setup = "\n".join(lines[first:line]).strip()
        body = "\n".join(lines[line:last+1]).removeprefix(name).strip()
        if not body or re.search(r"^(?:#|\*\*(?:Theorem|Lemma|Proposition|Corollary) [A-Z]\d+)", body, re.M):
            raise reader.RenderError(f"Guide excerpt has unexpected structure at {key}")
        if setup:
            body = setup + "\n\n" + body
        rows.append({"id": "guide-" + key, "number": key, "type": category,
                     "title": title, "body": source_links(body, root), "source": SOURCE,
                     "line": line, "first": first, "last": last})
    return rows
