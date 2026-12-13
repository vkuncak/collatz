"""Share source-accurate links and hover help across the offline reader."""
from __future__ import annotations

from collections import defaultdict
from functools import lru_cache
from html import escape, unescape
from pathlib import Path
import re
from urllib.parse import unquote

import lean_references as uses
import render_textbook as reader

SOURCE_PAGE = "sources.html"
SKIN = Path(__file__).parent / "textbook_assets"
THEOREMS = {"theorem", "lemma"}
ANCHOR = re.compile(r'<a\b[^>]*?\bhref="(?:[\w.-]+\.html)?#([^"]+)"[^>]*>')
HEADING = re.compile(r'(<details\b[^>]*\bid="([^"]+)"[^>]*><summary)(?: title="[^"]*")?>')


class Library:
    def __init__(self, pages):
        self.nodes = {}
        self.extra = list(uses.analysis_modules())
        modules = []
        for page, group in pages:
            modules.extend(group)
            for module in group:
                for d in module.declarations:
                    self.save(module, d, d.anchor, page)
        for module in self.extra:
            for d in module.declarations:
                if not d.is_private:
                    self.save(module, d, uses.anchor(module, d), SOURCE_PAGE)
        self.links = uses.read(modules + self.extra)
        self.counts = {}
        self.users = defaultdict(set)
        for owner, spans in self.links.items():
            module, declaration, _ = self.nodes[owner]
            bound = declaration.end - declaration.start
            prev = 0
            for a, b, target in spans:
                if target not in self.nodes or not prev <= a < b <= bound:
                    raise reader.RenderError(f"Bad reference in {module.path} at {a}")
                self.users[target].add(owner)
                prev = b

    def save(self, module, decl, anchor, page):
        if anchor in self.nodes:
            raise reader.RenderError(f"Ambiguous preview {anchor}")
        self.nodes[anchor] = module, decl, reader.ReferenceTarget(page, anchor)

    def spans(self, owner, page):
        return [(a, b, self.nodes[key][2].href(page)) for a, b, key in self.links.get(owner, [])]

    def used_by(self, key, page):
        count = len(self.users.get(key, ()))
        if not count:
            return ""
        href = reader.ReferenceTarget(SOURCE_PAGE, "uses-" + key).href(page)
        suffix = "declaration" if count == 1 else "declarations"
        return (f'<a class="used-by" href="{escape(href)}">'
                f'Used by {count} {suffix}</a>')

    def source_label(self, key, name):
        targets = {target for _, _, target in self.links.get(key, ())}
        uses = " ".join(sorted(targets))
        return (f'<code id="uses-{escape(key)}" data-refs="{escape(uses)}">'
                f'{escape(name)}</code>')

    def code(self, key, page):
        """Link offsets before escaping, so the browser still displays the original text."""
        module, decl, _ = self.nodes[key]
        text = module.source[decl.start:decl.end].rstrip()
        cursor = 0
        parts = []
        for a, b, href in self.spans(key, page):
            parts.append(escape(text[cursor:a]))
            parts.append(f'<a class="code-ref" href="{escape(href)}">{escape(text[a:b])}</a>')
            cursor = b
        parts.append(escape(text[cursor:]))
        return "".join(parts)

    @lru_cache(maxsize=None)
    def preview(self, anchor):
        module, d, target = self.nodes[anchor]
        fields = reader.declaration_metadata(module, d)
        english = next((line for field in ("definition", "natural-language definition",
                                          "statement", "natural-language statement")
                        for line in fields.get(field, []) if line.strip()), None)
        if d.kind in THEOREMS:
            lean = reader.lean_statement(module, d)
        else:
            lean = module.source[d.start:d.end].rstrip()
        excerpt = len(lean) > 1800 or lean.count("\n") > 28
        if excerpt:
            lean = "\n".join(lean.splitlines()[:28])[:1800].rstrip() + "\n…"
        entry = reader.LemmaEntry(d.qualified_name, target, english, lean)
        kind = ("private " if d.is_private else "") + d.kind
        if target.page == SOURCE_PAGE:
            kind = ("historical Lean" if anchor.startswith("lookup-CollatzOrdinal.") else "Mathlib") + " · " + kind
        return {"title": d.qualified_name, "kind": kind, "lean": lean,
                "statementHtml": entry.statement_html}

    def decorate(self, page, raw):
        """Cover ordinary anchors, links in code and one-click declaration summaries."""
        payload = {}
        total = 0

        def data(key):
            nonlocal total
            _, decl, _ = self.nodes[key]
            identifier = key if decl.is_private else decl.qualified_name
            payload[identifier] = self.preview(key)
            total += 1
            return f' data-lemma="{escape(identifier)}"'

        def link(m):
            key = unquote(unescape(m[1]))
            if key not in self.nodes:
                return m[0]
            tag = re.sub(r' data-lemma="[^"]*"', "", m[0])
            return tag[:-1] + data(key) + ">"

        def summary(m):
            key = unescape(m[2])
            if key.startswith("math-"):
                # A Mathlib disclosure in Results by question carries its full
                # target separately. Its public anchor includes the result ID.
                return m[0]
            return m[1] + data(key) + ">" if key in self.nodes else m[0]

        def math_summary(m):
            return m[0][:-1] + data("lookup-" + unescape(m[1])) + ">"

        visible, marker, scripts = raw.partition("<script")
        visible = ANCHOR.sub(link, visible)
        visible = HEADING.sub(summary, visible)
        visible = re.sub(r'<summary data-analysis="([^"]+)">', math_summary, visible)
        if not payload:
            return raw
        self.counts[page] = {"elements": total, "distinct": len(payload)}
        if page == SOURCE_PAGE:
            visible = visible.replace("</head>", "<style>" + reader.embedded_katex_css() + "</style></head>")
            scripts += "\n"  # Keep the source page's own search script unchanged.
            scripts = scripts.replace("</body>", "<script>" + reader.embedded_katex_js() + "</script></body>")
        visible = visible.replace("</head>", "<style>" + (SKIN / "previews.css").read_text() + "</style></head>")
        extra = ('<script type="application/json" id="lemma-previews">' + reader.safe_json(payload)
                 + '</script><script>' + (SKIN / "previews.js").read_text() + '</script>')
        return visible + marker + scripts.replace("</body>", extra + "</body>")
