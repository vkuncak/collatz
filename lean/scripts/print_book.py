#!/usr/bin/env python3
"""Produce the optional print edition from the generated HTML, without a PDF manuscript."""
from __future__ import annotations

import argparse
from hashlib import sha256
from html import escape
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.parse import quote, unquote, urlsplit

sys.dont_write_bytecode = True
import fitz
from lxml import html
from playwright.sync_api import sync_playwright

import render_textbook as reader

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BOOK = ROOT / "book"
DEFAULT = BOOK / "Collatz-in-Lean.pdf"
STYLE = HERE / "book_print.css"


def digest():
    h = sha256()
    for p in sorted(BOOK.glob("*.html")) + [STYLE, Path(__file__)]:
        h.update(p.name.encode() + b"\0" + p.read_bytes())
    return h.hexdigest()


def page(name):
    return html.parse(str(BOOK / name), html.HTMLParser(encoding="utf-8")).getroot()


def markup(node):
    return html.tostring(node, encoding="unicode", with_tail=False)


def one(node, xpath):
    child, = node.xpath(xpath)
    return child


def toc(rows):
    return '<div class="toc">' + "".join(
        f'<a href="#{key}"><span class="num">{n}</span>{escape(title)}'
        f'<span class="page" data-page="{key}">&nbsp;</span></a>'
        for key, n, title in rows) + "</div>"


class Edition:
    def __init__(self, ref):
        self.repo = "https://github.com/vkuncak/collatz/blob/" + quote(ref, safe="/") + "/"
        self.chapters = []
        self.destinations = {}
        self.bookmarks = []
        self.tour = []
        self.lean = {}
        self.book_title = reader.BOOK_TITLE
        self.sections = 0
        self.results = 0
        self.statements_count = 0

    def front(self):
        index = page("index.html")
        figure = markup(one(index, "//figure"))
        paths = one(index, "//aside[@class='routes']")
        # The numbered tour below presents these same entries with page numbers.
        one(paths, "./section[2]/ol").drop_tree()
        routes = markup(paths)
        question = "".join(markup(p) for p in index.xpath("//header/div/p"))
        # Follow the HTML part order and numbering, including the web-only tools.
        parts, online = [], []
        for node in one(index, "//main"):
            if node.tag == "h2":
                parts.append((node.text_content(), []))
            elif node.tag == "a" and node.get("class") == "chapter":
                link = urlsplit(node.get("href"))
                key = link.fragment or self.destinations.get(link.path)
                number = one(node, "./span[1]").text_content()
                label = one(node, ".//strong").text_content()
                if key:
                    parts[-1][1].append((key, number, label))
                else:
                    url = ((self.repo + "complex-explorer/README.md") if link.path.startswith("../")
                           else self.repo + "lean/book/" + link.path)
                    if link.path == "open-questions.html":
                        url = link.path
                    online.append(f'<a href="{url}">{number} · {escape(label)}</a>')
        contents = "".join(f"<h2>{escape(heading)}</h2>{toc(items)}" for heading, items in parts)
        tour = [(key, str(i), title) for i, (key, title) in enumerate(self.tour, 1)]
        return f"""
        <div class="title-page" id="cover">
          <div><h1>{escape(self.book_title)}</h1><div class="question">{question}</div></div>
          {figure}
          <div class="authority"><p><strong>The HTML book and Lean sources are authoritative.</strong></p>
          <p>This PDF is a conventional fallback for reading or printing. It is generated from the
          same material. The <a href="{self.repo}lean/book/README.md">HTML edition</a> has the searchable
          text and expandable Lean proofs. The Collatz conjecture remains open.</p>
          <p><a href="#contents">Contents</a> &nbsp; · &nbsp; <a href="#paths">Reading paths</a></p></div>
        </div>
        <div class="front" id="contents"><p class="kicker">Reading guide</p><h1>Contents</h1>
        {contents}
        <p class="web-only"><strong>In the HTML edition</strong><br>{" &nbsp; / &nbsp; ".join(online)}</p>
        <p>Select a title or page number to jump to it. Names in parentheses link to the Lean source.</p></div>
        <div class="front" id="paths"><p class="kicker">Reading guide</p><h1>Two ways into the book</h1>
        {routes}<h2>Short tour of the results</h2>
        {toc(tour)}
        <p><strong class="no-lean">[NoLean]</strong> means that the full statement needs a written argument.
        An implication proved in Lean can still have an explicit mathematical hypothesis.</p>
        </div>"""

    def read_chapter(self, path):
        root = page(path.name)
        num = path.stem.removeprefix("Chapter").lstrip("0")
        key = f"ch-{num}"
        self.destinations[path.name] = key
        title = one(root, "//h1[@class='book-title']")
        one(title, "./span").drop_tree()
        title = title.text_content().strip()
        self.bookmarks.append((1, f"{num}. {title}", key))
        subtitle = one(root, "//p[@class='book-subtitle']").text_content()
        overview = one(root, "//section[@id='overview']")
        overview.set("id", f"intro-{num}")
        overview.set("aria-labelledby", f"intro-title-{num}")
        one(overview, "./h2").set("id", f"intro-title-{num}")
        pieces = [f'<div class="print-chapter" id="{key}"><p class="kicker">Chapter {num}</p>'
                  f'<h1>{escape(title)}</h1><p class="subtitle">{escape(subtitle)}</p>',
                  markup(overview)]
        for j, section in enumerate(root.xpath("//section[@class='book-module']"), 1):
            sid = section.get("id")
            heading = one(section, "./header/h2").text_content().strip()
            self.bookmarks.append((2, f"{num}.{j}  {heading}", sid))
            for item in section.xpath(".//details[@id and contains(@class,'lean-code')]"):
                loc = one(item, ".//span[@class='code-locator']").text_content()
                file, lines = loc.rsplit(":", 1)
                self.lean[item.get("id")] = self.repo + "lean/" + file + "#L" + re.split(r"[-–]", lines)[0]
            pieces.append(f'<div class="lesson" id="{sid}"><h2><span class="section-no">'
                          f'<a href="#{sid}">{num}.{j}</a></span>{escape(heading)}</h2>')
            for p in section.xpath("./div[@class='narrative']"):
                for node in p.xpath(".//details"):
                    node.tag = "div"
                    one(node, "./summary").tag = "h4"
                pieces.append(markup(p))
            pieces.append("</div>")
            self.sections += 1
        pieces.append("</div>")
        self.chapters.append((key, reader.chapter_tag(num), title, "".join(pieces)))

    def questions(self):
        self.bookmarks.append((1, "Results by question", "questions"))
        root = page("results.html")
        self.destinations["results.html"] = "questions"
        pieces = ['<div class="results" id="questions"><p class="kicker">Index C</p>'
                  '<h1>Results by question</h1>',
                  markup(one(root, "//main/header/p[last()]"))]
        for s in root.xpath("//main/section"):
            # PDFDocEncoding reads byte 0xA0 as a euro sign. Give the
            # nonbreaking separator in an HTML heading a printable label.
            heading = one(s, "./h2").text_content().strip().replace("\xa0", "·")
            self.bookmarks.append((2, heading, s.get("id")))
            pieces.append(f'<div class="results-section" id="{s.get("id")}">{markup(one(s, "./h2"))}')
            for item in s.xpath("./article"):
                key = item.get("id")
                title = one(item, "./h3").text_content()
                if item.get("data-tour"):
                    self.tour.append((key, title))
                pieces.append(f'<div class="result" id="{key}">')
                for p in item.xpath("./div[contains(@class,'type ')] | ./h3 | ./div[@class='body']"):
                    pieces.append(markup(p))
                links = [markup(a) for a in item.xpath("./div[@class='theorems']/a")]
                for d in item.xpath("./details[@class='analysis-code']"):
                    loc = one(d, "./p[@class='scope']").text_content()
                    name = one(d, "./summary").text_content()
                    declaration = one(d, "./pre/code").text_content()
                    source = (ROOT.parent / loc).read_text()
                    if source.count(declaration) != 1:
                        raise ValueError(f"Cannot locate {name} in {loc}")
                    line = source.count("\n", 0, source.index(declaration)) + 1
                    links.append(f'<a href="{self.repo}{escape(loc)}#L{line}">{escape(name)}</a>')
                if links:
                    pieces.append('<div class="proof-links">' + " · ".join(links) + '</div>')
                for p in item.xpath("./p[@class='scope']/code"):
                    loc = p.text_content()
                    pieces.append(f'<p class="source"><a href="{self.repo}{escape(loc)}">{escape(loc)}</a></p>')
                for prompt in item.xpath("./p[@class='open-question']"):
                    pieces.append(markup(prompt))
                pieces.append("</div>")
                self.results += 1
            pieces.append("</div>")
        pieces.append("</div>")
        return "".join(pieces)

    def literature(self, sources):
        root = page("related-work.html")
        self.destinations["related-work.html"] = "related-work"
        self.bookmarks.append((1, "Related work", "related-work"))
        pieces = ['<div class="register literature" id="related-work"><p class="kicker">Appendix A</p>',
                  markup(one(root, "//main/header"))]
        for item in root.xpath("//section[@class='topic']"):
            self.bookmarks.append((2, one(item, "./h2").text_content(), item.get("id")))
            pieces.append(markup(item))
        # The interactive source index is omitted from print. Keep the
        # attribution cited by the review and link the two verbatim texts
        # to the same revision as the Lean files they accompany.
        credit = one(sources, "//details[@id='gelfond-credit']")
        credit.tag = "section"
        heading = one(credit, "./summary")
        heading.tag = "h2"
        self.bookmarks.append((2, heading.text_content(), credit.get("id")))
        port = "lean-mathlib/CollatzAnalysis/Gelfond/"
        for block, name in zip(credit.xpath("./pre"), ("NOTICE", "LICENSE"), strict=True):
            if block.text_content() != (ROOT.parent / port / name).read_text(encoding="utf-8"):
                raise ValueError(f"Stale text for {port}{name}")
            block.drop_tree()
        links = " · ".join(f'<a href="{self.repo}{port}{name}">{label}</a>'
                           for name, label in (("NOTICE", "Upstream notice"),
                                               ("LICENSE", "Apache License 2.0")))
        credit.append(html.fragment_fromstring(f"<p>{links}</p>"))
        pieces.append(markup(credit))
        self.bookmarks.append((1, "Bibliography", "bibliography"))
        citations = one(root, "//section[@id='bibliography']")
        one(citations, ".//div[@class='filter']").drop_tree()
        pieces.append('</div><div class="register citations"><p class="kicker">Appendix B</p>')
        pieces.append(markup(citations))
        pieces.append("</div>")
        return "".join(pieces)

    def statements(self):
        root = page("statements.html")
        self.destinations["statements.html"] = "statements"
        self.bookmarks.append((1, "Statement register", "statements"))
        entries, contents = [], []
        for section in root.xpath("//main/section"):
            key = section.get("id")
            title = one(section, "./h2").text_content().strip()
            self.bookmarks.append((2, title, key))
            contents.append((key, section.get("data-chapter"), title))
            for item in section.xpath("./details"):
                self.statements_count += 1
                item.tag = "article"
                title = one(item, "./summary")
                title.tag = "h3"
                link = one(item, "./p[@class='source']/a[1]")
                corpus, number = item.get("id").split("-", 1)
                link.text = corpus.title() + " " + number
            entries.append(markup(section))
        return ('<div class="register statements" id="statements"><p class="kicker">Index D</p>'
                + markup(one(root, "//main/header")) + '<p class="context">By chapter and topic</p>'
                + toc(contents) + "".join(entries) + '</div>')

    def document(self):
        self.bookmarks = [(1, self.book_title, "cover"), (1, "Contents", "contents"),
                          (1, "Reading paths", "paths")]
        for manifest in reader.chapter_manifests(BOOK):
            self.read_chapter(BOOK / reader.chapter_page(manifest))
        sources = page("sources.html")
        references = self.literature(sources)
        results = self.questions()
        register = self.statements()
        raw = self.front() + "".join(c[3] for c in self.chapters) + references + results + register
        root = html.fragment_fromstring(raw, create_parent="main")
        rows = root.xpath(".//span[@data-page]")
        self.page_labels = {row.get("data-page"): row.getprevious().text for row in rows}
        if not rows or len(self.page_labels) != len(rows):
            raise ValueError("Missing or duplicate contents targets")
        ids = set()
        for n in root.xpath(".//*[@id]"):
            key = n.get("id")
            if key in ids:
                raise ValueError("Duplicate print anchor " + key)
            ids.add(key)
        # A chapter may cite the standalone analysis project directly in prose.
        for item in sources.xpath("//details[starts-with(@id,'lookup-CollatzAnalysis.')]"):
            link = one(item, "./p[@class='locator']/a[contains(@href,'/lean-mathlib/')]")
            loc = link.get("href").split("/blob/main/", 1)[1]
            self.lean[item.get("id")] = self.repo + loc
        for node in root.xpath(".//a[@href]"):
            if node.get("data-print-source"):
                node.set("href", node.attrib.pop("data-print-source"))
            link = urlsplit(node.get("href"))
            if link.path == "open-questions.html":
                node.set("href", "https://vkuncak.github.io/collatz/open-questions.html" +
                         ("#" + link.fragment if link.fragment else ""))
                continue
            if link.path == "results.html" and link.fragment in {"highlights", "everything"}:
                node.set("href", "#questions")
                continue
            if link.path == "../../complex-explorer/index.html":
                node.set("href", self.repo + "complex-explorer/index.html")
                continue
            if link.scheme:
                prefix = "https://github.com/vkuncak/collatz/blob/main/"
                if node.get("href").startswith(prefix):
                    node.set("href", self.repo + node.get("href").removeprefix(prefix))
                continue
            key = unquote(link.fragment) or self.destinations.get(link.path)
            if key in self.lean:
                node.set("href", self.lean[key])
            elif key in ids:
                node.set("href", "#" + key)
            else:
                raise ValueError(f"Missing print destination {node.get('href')}")
        return (f'<!doctype html><html lang="en"><head><meta charset="utf-8">'
                f'<title>{escape(self.book_title)}</title><style>{reader.embedded_katex_css()}</style>'
                f'<style>{STYLE.read_text()}</style></head><body>{markup(root)}'
                f'<script>{reader.embedded_katex_js()}</script></body></html>')

# Constrain each single unbreakable formula to its own column. A display
# can be shorter than the text measure when it sits in a list or a table.
PREPARE = r"""async () => {
  for (const m of document.querySelectorAll("[data-tex]")) {
    katex.render(m.dataset.tex, m, {output:"html",strict:"ignore",throwOnError:true,trust:false,
      displayMode:m.classList.contains("math-display")});
  }
  for (const f of document.fonts) if(f.status==="loading")await f.loaded;
  await document.fonts.ready;
  const small=[];
  for(const formula of document.querySelectorAll(".katex")){
    const block = formula.closest("p,td,th,li,pre,div,h1,h2,h3,summary") || document.body;
    const available = block.clientWidth - 3;
    const width = Math.max(...Array.from(formula.querySelectorAll(".katex-html>.base"), b=>b.offsetWidth),0);
    const zone = formula.closest("[data-tex]");
    if(!zone)continue;
    const display = zone.classList.contains("math-display");
    const total = display ? zone.scrollWidth : width;
    if(total > available+4) {
      const factor = (available-1)/total;
      if (factor < .998) {
        formula.style.fontSize = (parseFloat(getComputedStyle(formula).fontSize)*factor)+"px";
        if(factor < .77)small.push([factor.toFixed(2),zone.dataset.tex.slice(0,100)]);
      }
    }
  }
  return {count:document.querySelectorAll("[data-tex]").length,small};
}"""


def print_bytes(edition, chromium):
    document = edition.document()
    with sync_playwright() as engine:
        b = engine.chromium.launch(executable_path=chromium, headless=True)
        try:
            p = b.new_page(viewport={"width": 1024, "height": 1440})
            p.set_default_timeout(120000)
            p.emulate_media(media="print")
            p.route("**/*", lambda route: route.abort())
            p.set_content(document)
            diagnostics = p.evaluate(PREPARE)
            print(f"{edition.sections} lessons, {edition.results} results, "
                  f"{edition.statements_count} entries, {diagnostics['count']} expressions",
                  flush=True)
            for factor, tex in diagnostics["small"][:12]:
                print(f"Review scale {factor} for {tex}")
            return p.pdf(print_background=True, prefer_css_page_size=True)
        finally:
            b.close()


def contents_rows(doc, labels):
    """Find the reserved number column in the contents, tour and register.

    The left label and link destination distinguish a row from an ordinary
    text link to the same chapter. Use the label's baseline even when the
    title wraps. A change of layout must not silently lose a row.
    """
    pending = dict(labels)
    for page in doc:
        links = [link for link in page.get_links() if link.get("nameddest") in pending]
        if not links:
            continue
        spans = [s for b in page.get_text("dict")["blocks"]
                 for line in b.get("lines", []) for s in line["spans"] if s["text"].strip()]
        for link in links:
            key, area = link["nameddest"], link["from"]
            row = [s for s in spans if area.contains(s["origin"])]
            left = [s for s in row if abs(s["origin"][0] - area.x0) < 1
                    and s["text"] == pending.get(key)]
            if not left:
                continue
            # Match the 10mm column reserved by book_print.css.
            edge = area.x1 - 10 * 72 / 25.4
            if any(s["origin"][0] < edge < s["bbox"][2] for s in row):
                raise ValueError(f"No room for a page number at {key}")
            printed = [s["text"] for s in row if s["origin"][0] >= edge]
            yield page, area.x1, left[0]["origin"][1], str(link["page"] + 1), printed
            del pending[key]
        if not pending:
            break
    if pending:
        raise ValueError(f"Missing contents rows: {sorted(pending)}")


def number_contents(doc, labels):
    # A second Chromium pass can move the very targets it is numbering.
    # Add only the digits to the final layout, inside the existing links.
    font, size = "hebo", 9.2
    for page, right, baseline, label, printed in contents_rows(doc, labels):
        if printed:
            raise ValueError(f"Occupied page number column on page {page.number + 1}")
        x = right - fitz.get_text_length(label, fontname=font, fontsize=size)
        page.insert_text((x, baseline), label, fontname=font, fontsize=size,
                         color=(0.125, 0.36, 0.28))


def publish(edition, pdf, path):
    with fitz.open(stream=pdf, filetype="pdf") as doc:
        number_contents(doc, edition.page_labels)
        names = doc.resolve_names()
        toc_rows = []
        for level, title, anchor in edition.bookmarks:
            if anchor == "cover":
                toc_rows.append([level, title, 1])
                continue
            if anchor not in names:
                raise ValueError("Missing bookmark target " + anchor)
            loc = names[anchor]
            height = doc[loc["page"]].rect.height
            toc_rows.append([level, title, loc["page"]+1, max(0, height-loc["to"][1]-10)])
        doc.set_toc(toc_rows, collapse=1)
        doc.set_metadata({"title": edition.book_title, "subject": "Print fallback for the HTML book",
                          "producer": "Chromium and PyMuPDF", "keywords": f"reader-sha256={digest()}"})
        doc.save(path, garbage=3, deflate=True, no_new_id=True)


def check(path, edition):
    with fitz.open(path) as doc:
        if doc.metadata.get("keywords") != "reader-sha256=" + digest():
            raise ValueError("Stale PDF. Regenerate it after the HTML or print code changes.")
        if not all(t in doc[0].get_text() for t in ("authoritative", "conventional fallback")):
            raise ValueError("The print edition must state its scope on page one")
        expected = [(level, title) for level, title, _ in edition.bookmarks]
        if [(level, title) for level, title, _ in doc.get_toc()] != expected:
            raise ValueError("PDF bookmark titles or nesting differ from the book")
        for page, _, _, desired, printed in contents_rows(doc, edition.page_labels):
            if printed != [desired]:
                raise ValueError(f"Page {page.number + 1} shows {printed} for a link to {desired}")
        print(f"Verified {len(edition.page_labels)} printed page numbers against their destinations")
        internal = external = 0
        for i, pg in enumerate(doc):
            for link in pg.get_links():
                if link.get("uri", "").startswith(("https://", "http://")):
                    external += 1
                elif 0 <= link.get("page", -1) < len(doc):
                    internal += 1
                else:
                    raise ValueError(f"Unresolved PDF link on page {i+1}: {link}")
        print(f"Checked {len(doc)} pages, {len(doc.get_toc())} bookmarks, "
              f"{internal} internal and {external} source links")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT)
    parser.add_argument("--check", action="store_true", help="Check the published edition against its inputs")
    parser.add_argument("--ref", default="main", help="Git revision for source links")
    parser.add_argument("--chromium", default=shutil.which("chromium") or shutil.which("google-chrome"))
    args = parser.parse_args()
    subprocess.run([sys.executable, "-I", "-S", str(HERE / "render_chapters.py"), "--check"], check=True)
    edition = Edition(args.ref)
    if args.check:
        edition.document()
        check(args.output, edition)
        return
    args.output.parent.mkdir(parents=True, exist_ok=True)
    data = print_bytes(edition, args.chromium)
    with TemporaryDirectory(dir=args.output.parent) as temp:
        fresh = Path(temp) / args.output.name
        publish(edition, data, fresh)
        check(fresh, edition)
        fresh.replace(args.output)
    print(args.output)


if __name__ == "__main__":
    main()
