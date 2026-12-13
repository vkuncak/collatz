"""Translate the checked report catalogue into reader Markdown.

This is a small adapter for the report's TeX conventions. Fail on new
commands in the prose, missing equations, stale source or lost statement
boundaries. Rendering, math escaping and anchors use the chapter renderer.
"""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import re

import render_textbook as reader

TITLES = {"84.3": "Densities at the third record", "E.8": "No fixed valuation rank"}
MACROS = {"N": r"\mathbb{N}", "C": "{C}", "Pos": r"\mathbb{N}_{>0}", "vTwo": "{v_2}",
          **{key: r"\operatorname{" + key + "}" for key in ("Inv", "Cov", "bitlen")}}


def table(match):
    lines = re.sub(r"\\(?:toprule|midrule|bottomrule)", "", match[1]).strip().split(r"\\")
    rows = ["| " + r.strip().replace("&", "|") + " |" for r in lines if r.strip()]
    rows.insert(1, "|" + " --- |" * (rows[0].count("|") - 1))
    return "\n\n" + "\n".join(rows) + "\n\n"


def tex_math(s):
    s = re.sub(r"\\(?:nonumber|notag)\b", "", s)
    s = s.replace(r"\hbox", r"\text")
    # Preserve TeX control sequences with letters after the command name.
    s = re.sub(r"\\([A-Za-z]+)", lambda m: MACROS.get(m[1], m[0]), s)
    return s.strip()


def markdown(source, refs, targets):
    """Keep source math separate from TeX prose and Markdown syntax."""
    s = re.sub(r"\\label\{[^}]+\}", "", source)
    s = re.sub(r"\\begin\{center\}.*?\\begin\{tabular\}\{[clr]+\}(.*?)"
               r"\\end\{tabular\}\s*\\end\{center\}", table, s, flags=re.S)
    s = re.sub(r"\\begin\{(enumerate|itemize)\}(.*?)\\end\{\1\}",
               lambda m: "\n\n" + "\n".join(
                   (f"{i}. " if m[1] == "enumerate" else "* ") + t.strip()
                   for i, t in enumerate(re.split(r"\\item\b", m[2])[1:], 1)) + "\n\n", s, flags=re.S)
    for env, inner in (("equation", ""), ("align", "aligned"), ("align*", "aligned"), ("gather", "gathered")):
        s = s.replace(r"\begin{" + env + "}", r"\[" + (r"\begin{" + inner + "}" if inner else ""))
        s = s.replace(r"\end{" + env + "}", (r"\end{" + inner + "}" if inner else "") + r"\]")
    s = s.replace(r"\begin{split}", r"\begin{aligned}").replace(r"\end{split}", r"\end{aligned}")
    # TeX ignores leading spaces. In Markdown four would start a code block.
    math = reader.protect_markdown_math("\n".join(line.lstrip() for line in s.splitlines()))
    s = math.text

    def reference(m):
        key = m[2]
        num, page = refs[key]
        value = f"({num})" if m[1] == "eqref" else num
        if key in targets:
            value = f"[{value}](#report-{targets[key]})"
        else:
            value += f" (report p. {page})"
        return value

    s = re.sub(r"\\((?:eq|c)?ref)\{([^}]+)\}", reference, s)
    s = re.sub(r"\\href\{([^}]+)\}\{([^}]+)\}", r"[\2](\1)", s)
    s = s.replace(r"\citep{rhin1987}", "(1987)").replace(r"\S", "§").replace(r"\'e", "é").replace(r'\"o', "ö")
    s = s.replace(r"\_", "_").replace("~", " ").replace("---", "—").replace("--", "–")
    s = s.replace("``", "“").replace("''", "”")
    for command, tag in (("textbf", "strong"), ("textit", "em"), ("emph", "em"), ("texttt", "code")):
        s = re.sub(r"\\" + command + r"\{([^{}]*)\}", rf"<{tag}>\1</{tag}>", s)
    if "\\" in s or re.search(r"[{}]", s):
        raise reader.RenderError(f"Unknown TeX markup in {s[:500]}")
    for e in math.expressions:
        delim = "$$" if e.display else "$"
        if s.count(e.token) != 1:
            raise reader.RenderError("Expression dropped during report conversion")
        s = s.replace(delim + e.token + delim,
                      (r"\[" if e.display else r"\(") + tex_math(e.tex) + (r"\]" if e.display else r"\)"))
    return s.strip()


def collect(book: Path):
    root = book.parents[1]
    catalogue = json.loads((root / "guide/report_results.json").read_text())
    numbering = json.loads((book / "register/report-locations.json").read_text())
    report = root / "research_report/collatz_ordinal_report.pdf"
    if sha256(report.read_bytes()).hexdigest() != numbering["pdf_sha256"]:
        raise reader.RenderError("Refresh report-locations.json from the published report")
    entries = catalogue["statements"]
    locations = numbering["locations"]
    if not (catalogue["statement_count"] == len(entries) == len(locations)
            and set(locations) == {s["id"] for s in entries}):
        raise reader.RenderError("The report and location inventories disagree")
    targets = {label: locations[s["id"]][0] for s in entries for label in s["labels"]}
    sources = {key: (root / key).read_bytes() for key in {s["source"] for s in entries}}
    digests = {key: sha256(text).hexdigest() for key, text in sources.items()}
    proofs = {p["id"]: p for p in catalogue["proofs"]}
    rows = []
    for s in entries:
        number, page = locations[s["id"]]
        name = s["source"]
        if digests[name] != s["source_sha256"]:
            raise reader.RenderError(f"Rebuild the report catalogue for {name}")
        if not "\n".join(sources[name].decode().splitlines()[s["line"]-1:]).startswith(s["tex"]):
            raise reader.RenderError(f"Report statement has moved: {s['id']}")
        env, title, body = s["environment"], s["title_tex"], s["tex"]
        start = r"\begin{" + env + "}" + ("[" + title + "]" if title else "")
        end = r"\end{" + env + "}"
        if not body.startswith(start) or not body.endswith(end):
            raise reader.RenderError(f"Unexpected statement boundary at {s['id']}")
        proof = proofs.get(s.get("immediately_following_proof_id"))
        try:
            heading = markdown(title or TITLES[number], numbering["references"], targets)
            statement = markdown(body[len(start):-len(end)], numbering["references"], targets)
        except reader.RenderError as exc:
            raise reader.RenderError(f"{number} ({name}): {exc}") from exc
        rows.append({"id": "report-" + number, "number": number, "type": env.capitalize(),
                     "title": heading, "body": statement, "page": page, "source": name,
                     "line": s["line"], "proof_line": proof["line"] if proof else None})
    return sorted(rows, key=lambda r: (r["page"], int(r["number"].split(".")[0])
                                      if r["number"][0].isdigit() else ord(r["number"][0])+100,
                                      int(r["number"].split(".")[1])))
