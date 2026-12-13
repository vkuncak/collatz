"""Reader index of distinct conclusions, separate from the full lemma list."""
from __future__ import annotations

from collections import Counter, defaultdict
from html import escape
import json
from pathlib import Path
import re

import render_textbook as reader


PAGE = "results.html"
KINDS = {"lean": "Lean", "written": "Written proof", "mixed": "Written proof with Lean lemmas"}


def write(book: Path, chapters: list[dict], references: reader.ReferenceIndex, output: Path) -> dict:
    """Resolve references by full Lean name and check each editorial grouping."""
    entries = {e.name.removeprefix("Collatz."): e for e in references.lemmas.values()}
    if len(entries) != len(references.lemmas):
        raise reader.RenderError("Ambiguous result links after removing the root namespace")
    paths = json.loads((book / "results.json").read_text(encoding="utf-8"))
    labels = {m["chapter"]: m["title"] for m in chapters}
    seen, covered, linked = set(), set(), set()
    sections, totals = defaultdict(list), Counter()
    expressions = 0
    for row in paths:
        anchor = row["id"]
        chapter = row["chapter"]
        if (anchor in seen or not re.fullmatch("[a-z][a-z0-9-]*", anchor)
                or chapter not in labels or not row["statement"] or not row["title"]):
            raise reader.RenderError(f"Invalid or duplicate result {anchor}")
        seen.add(anchor)
        names = row.get("lean", [])
        source = row.get("source")
        if not (names or source):
            raise reader.RenderError(f"No proof for {anchor}")
        kind = "lean" if not source else "mixed" if names else "written"
        totals[kind] += 1
        links = []
        for name in names + row.get("subsumes", []):
            if name not in entries:
                raise reader.RenderError(f"Unknown Lean lemma {name} in {anchor}")
        for name in names:
            entry = entries[name]
            linked.add(name)
            links.append(f'<a href="{escape(entry.target.href(PAGE))}">{escape(name)}</a>')
        note = ""
        if row.get("subsumes"):
            covered.update(row["subsumes"])
            note = '<p class="scope">Includes ' + ", ".join(
                f'<a href="{escape(entries[name].target.href(PAGE))}">{escape(name)}</a>'
                for name in row["subsumes"]) + '.</p>'
        if source:
            root = book.parents[1]
            path = (root / source).resolve()
            if not path.is_relative_to(root) or not path.is_file():
                raise reader.RenderError(f"Missing written source for {anchor}: {source}")
            note += f'<p class="scope">Repository proof <code>{escape(source)}</code></p>'
        statement, _, _, meta = reader.render_markdown(row["statement"], "result-" + anchor)
        expressions += meta["rendered_expression_count"]
        sections[chapter].append(
            f'<article id="r-{anchor}" data-kind="{kind}">'
            f'<div class="type {kind}">{KINDS[kind]}</div>'
            f'<h3><a href="#r-{anchor}">{escape(row["title"])}</a></h3>'
            f'<div class="body">{statement}</div>'
            f'<div class="theorems">{"".join(links)}</div>{note}</article>')
    if covered & linked:
        raise reader.RenderError(f"Replaced result also given a main entry: {covered & linked}")
    if set(sections) != set(labels):
        raise reader.RenderError("The results index must cover every chapter")
    options = "".join(f'<option value="{c}">{c}. {escape(labels[c])}</option>' for c in labels)
    blocks = "".join(
        f'<section data-chapter="{c}"><h2><a href="Chapter{c:02d}.html">'
        f'{c:02d} &nbsp; {escape(labels[c])}</a></h2>{"".join(sections[c])}</section>' for c in labels)
    template = (Path(__file__).parent / "results.html").read_text(encoding="utf-8")
    for key, value in {
        "katex-css": reader.embedded_katex_css(), "katex-js": reader.embedded_katex_js(),
        "count": str(len(seen)), "options": options, "sections": blocks,
    }.items():
        template = template.replace(f"<!-- {key} -->", value)
    output.write_text(template, encoding="utf-8")
    return {"entries": len(seen), "proofs": dict(totals), "linked_lemmas": len(linked),
            "subsumed": sorted(covered), "expressions": expressions}
