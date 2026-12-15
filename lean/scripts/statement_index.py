"""Build the complete reference register from the guide, report and proof crosswalk."""
from __future__ import annotations

from collections import Counter
from html import escape
import json
from pathlib import Path
import re

import guide_statements
import report_statements
import source_index
import render_textbook as reader

PAGE = "statements.html"
BLOB = guide_statements.REPOSITORY
LABELS = {"lean": "Lean", "history": "Historical Lean", "partial": "[NoLean] · partial Lean",
          "written": "[NoLean]"}


def expand(spec, guide):
    """Expand report sections (3,5-7,A-C) or guide identifiers (S1-S5,F1)."""
    # A chapter can consist entirely of new research notes.
    if not spec:
        return
    for part in spec.split(","):
        first, dash, last = part.partition("-")
        if not dash:
            yield first
            continue
        if not guide and first.isalpha():
            yield from map(chr, range(ord(first), ord(last) + 1))
            continue
        prefix = first[0] if guide else ""
        if not last.startswith(prefix):
            raise reader.RenderError("Invalid mixed range " + part)
        for i in range(int(first[len(prefix):]), int(last[len(prefix):]) + 1):
            yield prefix + str(i)


def supplements(book):
    """Short statements drawn from notes and unnumbered discussions.

    Resolve a distinctive line of the cited source at build time. Moving a
    paragraph updates the link, and editing the anchor prompts another look.
    """
    root = book.parents[1]
    records = json.loads((book / "register/notes.json").read_text())
    for row in records:
        number = row["number"]
        path = (root / row["source"]).resolve()
        if not re.fullmatch(r"N[1-9]\d*", number) or not path.is_relative_to(root):
            raise reader.RenderError(f"Invalid note {number}")
        lines = path.read_text().splitlines()
        loc = [i for i, s in enumerate(lines, 1) if row["at"] in s]
        if len(loc) != 1:
            raise reader.RenderError(f"Check the citation for {number} in {row['source']}")
        row.update(id="note-" + number, line=loc[0])
    return records


def assignments(book, rows):
    topics = json.loads((book / "register/topics.json").read_text())
    seen = {}
    for t in topics:
        t["rows"] = []
        for corpus in ("guide", "report"):
            for n in expand(t[corpus], corpus == "guide"):
                if n in seen:
                    raise reader.RenderError(f"Duplicate topic for {n}")
                seen[n] = t
    by_id = {t["id"]: t for t in topics}
    for item in rows:
        if "topic" in item:
            by_id[item["topic"]]["rows"].append(item)
            continue
        label = item["number"].split(".")[0]
        if label not in seen:
            raise reader.RenderError(f"Missing topic for {label}")
        seen[label]["rows"].append(item)
    extra = seen.keys() - {r["number"].split(".")[0] for r in rows}
    if extra or any(not t["rows"] for t in topics):
        raise reader.RenderError(f"Unmatched topics or ranges {sorted(extra)}")
    return topics


def proof_map(book, rows):
    descriptions = json.loads((book / "register/proofs.json").read_text())
    out = {}
    for d in descriptions:
        for n in d["ids"].split():
            if n in out or len(set(d) & {"lean", "history", "partial"}) > 1:
                raise reader.RenderError(f"Conflicting proof classifications at {n}")
            out[n] = d
    ids = [r["number"] for r in rows]
    if len(set(ids)) != len(ids) or out.keys() - set(ids):
        raise reader.RenderError(f"Invalid or duplicate statement number {out.keys() - set(ids)}")
    return out


def formal_links(root, refs, proof):
    kind = next((k for k in LABELS if k in proof), "written")
    links = []
    for identifier in proof.get(kind, "").split():
        attrs = ""
        if kind == "history":
            module, name = identifier.split(".")
            cycle, filename = module.split("/")
            folder = "formal" if cycle == "1" else "formal_cycle" + cycle
            path = "collatz_ordinal/" + folder + "/" + filename + ".lean"
            lines = (root / path).read_text().splitlines()
            num, = [i for i, line in enumerate(lines, 1) if re.match(r"^theorem " + re.escape(name) + r"\b", line)]
            attrs = f' data-print-source="{BLOB}{path}#L{num}"'
            url = source_index.PAGE + "#" + source_index.declaration_id("CollatzOrdinal." + name)
        else:
            name = identifier
            full = name if name.startswith("CollatzAnalysis.") else "Collatz." + name
            url = refs.name_href(full, PAGE)
            if not url:
                raise reader.RenderError(f"Unknown Lean reference {name}")
        links.append(f'<a href="{escape(url)}"{attrs}>{escape(name)}</a>')
    note = ""
    if links:
        prompt = {"lean": "Lean", "partial": "Lean covers part", "history": "Historical source"}[kind]
        note = f'<div class="proof-links">{prompt} &nbsp;' + " · ".join(links) + '</div>'
    return kind, note


def write(book, refs, output):
    guide = guide_statements.collect(book)
    report = report_statements.collect(book)
    notes = supplements(book)
    rows = guide + report + notes
    topics = assignments(book, rows)
    proofs = proof_map(book, rows)
    results = {r["id"] for r in json.loads((book / "results.json").read_text())}
    counters = Counter()
    expressions = 0

    def render(raw, key):
        nonlocal expressions
        text, _, _, counts = reader.render_markdown(raw.strip(), key, references=refs, page=PAGE)
        expressions += counts["rendered_expression_count"]
        return text

    def item(row):
        key = row["id"]
        corpus = key.split("-")[0]
        proof = proofs.get(row["number"], {})
        kind, links = formal_links(book.parents[1], refs, proof)
        counters[kind] += 1
        label = f'{corpus.title()} {row["number"]} · {row["type"]}'
        title = render(row["title"], key + "-heading")
        if not re.fullmatch("<p>.*?</p>", title, re.S) or title.count("<p>") != 1:
            raise reader.RenderError("Unexpected formatting in " + key)
        title = title.removeprefix("<p>").removesuffix("</p>")
        mark = f'<span class="designation {kind}">{LABELS[kind]}</span>'
        where = source_index.github(row["source"]) + "#L"
        source = f'<a href="{where}{row["line"]}">Source</a>'
        if row.get("proof_line"):
            source += f' · <a href="{where}{row["proof_line"]}">Written proof</a>'
        if row.get("page"):
            source += f' · Report p. {row["page"]}'
        if "related" in proof:
            rel = proof["related"]
            source += f' · <a href="results.html#r-{rel}">See the main result</a>'
            if rel not in results:
                raise reader.RenderError(f"Unknown result {rel}")
        scope = ""
        if "detail" in proof:
            scope = '<div class="scope">' + render(proof["detail"], key + "-scope") + "</div>"
        question = ""
        if "open" in proof:
            question = render("**Open question** " + proof["open"], key + "-open")
        return (f'<details id="{key}" data-corpus="{corpus}" data-kind="{kind}">'
                f'<summary><span class="location">{label}</span> {mark} '
                f'<span class="statement-title">{title}</span></summary>'
                f'<div class="wording">{render(row["body"], key)}</div>{scope}{links}'
                f'<p class="source"><a href="#{key}">Permalink</a> · {source}</p>{question}</details>')

    parts, options, chapters = [], [], []
    for t in topics:
        chapter = t["chapter"]
        key = "topic-" + t["id"]
        title = escape(t["title"])
        anchor = ""
        if chapter not in chapters:
            anchor = f'<span class="waypoint" id="register-{chapter}"></span>'
            chapters.append(chapter)
        options.append(f'<option value="{key}">{chapter} · {title}</option>')
        heading = (f'<h2><a href="#{key}">{title}</a></h2>'
                   f'<p class="context"><a href="Chapter{reader.chapter_tag(chapter)}.html">Chapter {chapter}</a> · '
                   f'<a href="results.html#chapter-{chapter}">Main results</a></p>')
        for name in re.findall(r"`([^`]+)`", t["intro"]):
            if not refs.name_href(name, PAGE):
                raise reader.RenderError(f"Unknown topic definition {name}")
        intro = render(t["intro"], key)
        parts.append(f'<section id="{key}" data-chapter="{chapter}">{anchor}{heading}{intro}\n'
                     + "\n".join(item(r) for r in t["rows"]) + "</section>")
    if [f"Chapter{reader.chapter_tag(n)}.html" for n in chapters] != sorted(refs.pages):
        raise reader.RenderError("Expected a register entry for every chapter in order")
    fields = {"topics": "\n".join(parts), "options": "".join(options),
              "chapters": "".join(f'<option value="{n}">{n}</option>' for n in chapters),
              "katex-css": reader.embedded_katex_css(), "katex-js": reader.embedded_katex_js(),
              "open-css": reader.OPEN_QUESTION_STYLE, "guide": str(len(guide)), "report": str(len(report)),
              "notes": str(len(notes))}
    template = (Path(__file__).parent / PAGE).read_text()
    for name, value in fields.items():
        template = template.replace(f"<!-- {name} -->", value)
    output.write_text(template)
    return {"guide": len(guide), "report": len(report), "notes": len(notes), "topics": len(topics),
            "labels": dict(counters), "expressions": expressions}
