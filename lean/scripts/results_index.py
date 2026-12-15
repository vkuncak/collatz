"""Reader index of distinct conclusions, separate from the full lemma list."""
from __future__ import annotations

from collections import Counter, defaultdict
from html import escape
import json
from pathlib import Path
import re

import render_textbook as reader


PAGE = "results.html"
KINDS = {"lean": "Lean", "written": "Written proof", "mixed": "Written proof with Lean lemmas",
         "analysis": "Lean with Mathlib"}


def analysis_panel(root: Path, name: str, anchor: str, library) -> str:
    """Include a self-contained, offline disclosure from the optional project."""
    file, _, theorem = name.partition(".")
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", file) or not theorem:
        raise reader.RenderError(f"Invalid Mathlib reference {name} for {anchor}")
    path = f"lean-mathlib/CollatzAnalysis/{file}.lean"
    text = (root / path).read_text(encoding="utf-8")
    module = reader.parse_module(path, file, text)
    found = [d for d in module.declarations
             if d.qualified_name == "CollatzAnalysis." + theorem and not d.is_private]
    if len(found) != 1:
        raise reader.RenderError(f"Missing or ambiguous Mathlib declaration {name} for {anchor}")
    decl = found[0]
    code = library.code('lookup-' + decl.qualified_name, PAGE)
    users = library.used_by('lookup-' + decl.qualified_name, PAGE)
    return (f'<details class="analysis-code" id="math-{anchor}-{escape(name)}">'
            f'<summary data-analysis="{escape(decl.qualified_name)}"><code>{escape(theorem)}</code></summary>'
            f'<p class="scope">{escape(path)}</p>{users}<pre><code>{code}</code></pre></details>')


def write(book: Path, chapters: list[dict], references: reader.ReferenceIndex, output: Path) -> dict:
    """Resolve references by full Lean name and check each editorial grouping."""
    entries = {e.name.removeprefix("Collatz."): e for e in references.lemmas.values()}
    if len(entries) != len(references.lemmas):
        raise reader.RenderError("Ambiguous result links after removing the root namespace")
    paths = json.loads((book / "results.json").read_text(encoding="utf-8"))
    labels = {m["chapter"]: m["title"] for m in chapters}
    seen, covered, linked = set(), set(), set()
    sections, totals = defaultdict(list), Counter()
    definitions = set()
    expressions = 0
    featured = 0
    tour = defaultdict(list)
    for row in paths:
        anchor = row["id"]
        chapter = row["chapter"]
        if (anchor in seen or not re.fullmatch("[a-z][a-z0-9-]*", anchor)
                or chapter not in labels or not row["statement"] or not row["title"]):
            raise reader.RenderError(f"Invalid or duplicate result {anchor}")
        seen.add(anchor)
        names = row.get("lean", [])
        source = row.get("source")
        analysis = row.get("analysis", [])
        if not (names or source or analysis):
            raise reader.RenderError(f"No proof for {anchor}")
        kind = ("mixed" if names or analysis else "written") if source else (
            "analysis" if analysis else "lean")
        totals[kind] += 1
        links = []
        for name in row.get("definitions", []):
            # The preview library checks uniqueness. Mathlib definitions
            # live in the source index, core definitions in the chapters.
            key = ("lookup-" if name.startswith("CollatzAnalysis.") else "decl-Collatz.") + name
            node = references.library.nodes.get(key)
            if not node or node[1].is_private or node[1].kind in {"theorem", "lemma"}:
                raise reader.RenderError(f"Expected a unique public definition {name} in {anchor}")
            definitions.add(name)
            # Keep a long declaration name together after a namespace break on narrow screens.
            label = escape(name).replace(".", ".<wbr>")
            links.append(f'<a class="definition" href="{escape(node[2].href(PAGE))}">'
                         f'{label}</a>')
        for name in names + row.get("subsumes", []):
            if name not in entries:
                raise reader.RenderError(f"Unknown Lean lemma {name} in {anchor}")
        for name in names:
            entry = entries[name]
            linked.add(name)
            links.append(f'<a href="{escape(entry.target.href(PAGE))}">{escape(name)}</a>')
        note = "".join(analysis_panel(book.parents[1], name, anchor, references.library) for name in analysis)
        if row.get("subsumes"):
            covered.update(row["subsumes"])
            note += '<p class="scope">Includes ' + ", ".join(
                f'<a href="{escape(entries[name].target.href(PAGE))}">{escape(name)}</a>'
                for name in row["subsumes"]) + '.</p>'
        if row.get("also") and not source:
            raise reader.RenderError(f"List the main written proof first at {anchor}")
        if source:
            root = book.parents[1]
            for filename in [source] + row.get("also", []):
                path = (root / filename).resolve()
                if not path.is_relative_to(root) or not path.is_file():
                    raise reader.RenderError(f"Missing written source for {anchor}: {filename}")
                url = "https://github.com/vkuncak/collatz/blob/main/" + filename
                note += (f'<p class="scope">Written proof · <code><a href="{escape(url)}">'
                         f'{escape(filename)}</a></code></p>')
        statement, _, _, meta = reader.render_markdown(row["statement"], "result-" + anchor,
                                                        references=references, page=PAGE)
        expressions += meta["rendered_expression_count"]
        if "open" in row:
            if not row["open"].endswith("?") or "\n" in row["open"]:
                raise reader.RenderError(f"Expected one question after {anchor}")
            prompt, _, _, q = reader.render_markdown("**Open question** " + row["open"],
                                                       "question-" + anchor, references=references, page=PAGE)
            note += prompt
            expressions += q["rendered_expression_count"]
        feature = ' data-featured="true"' if row.get("featured") else ""
        featured += bool(feature)
        if "start" in row:
            shortcut = row["start"]
            if not feature or not isinstance(shortcut, str) or not shortcut.strip():
                raise reader.RenderError(f"Expected a short tour label on a highlight at {anchor}")
            tour[chapter].append(f'<a href="#r-{anchor}">{escape(shortcut)}</a>')
            feature += ' data-tour="true"'
        label = '<span class="no-lean">[NoLean]</span> ' if source else ""
        sections[chapter].append(
            f'<article id="r-{anchor}" data-kind="{kind}"{feature}>'
            f'<div class="type {kind}">{KINDS[kind]}</div>'
            f'<h3><a href="#r-{anchor}">{label}{escape(row["title"])}</a></h3>'
            f'<div class="body">{statement}</div>'
            f'<div class="theorems">{"".join(links)}</div>{note}</article>')
    if covered & linked:
        raise reader.RenderError(f"Replaced result also given a main entry: {covered & linked}")
    if set(sections) != set(labels):
        raise reader.RenderError("The results index must cover every chapter")
    options = "".join(f'<option value="{c}">{c}. {escape(labels[c])}</option>' for c in labels)
    blocks = "".join(
        f'<section data-chapter="{c}" id="chapter-{c}"><h2><a href="Chapter{reader.chapter_tag(c)}.html">'
        f'{reader.chapter_tag(c)} &nbsp; {escape(labels[c])}</a></h2>{"".join(sections[c])}</section>' for c in labels)
    picks = [link for c in labels for link in tour[c]]
    if not picks:
        raise reader.RenderError("The results index needs a starting selection")
    template = (Path(__file__).parent / "results.html").read_text(encoding="utf-8")
    for key, value in {
        "katex-css": reader.embedded_katex_css(), "katex-js": reader.embedded_katex_js(),
        "open-css": reader.OPEN_QUESTION_STYLE,
        "tour": str(len(picks)), "picks": "".join(picks),
        "count": str(len(seen)), "featured": str(featured), "options": options, "sections": blocks,
    }.items():
        template = template.replace(f"<!-- {key} -->", value)
    output.write_text(template, encoding="utf-8")
    return {"entries": len(seen), "tour": len(picks), "highlights": featured, "proofs": dict(totals), "linked_lemmas": len(linked),
            "linked_definitions": len(definitions), "subsumed": sorted(covered), "expressions": expressions}
