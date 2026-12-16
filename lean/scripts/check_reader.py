#!/usr/bin/env python3
"""Check the offline reader or staged GitHub Pages site using the Python standard library."""
import argparse
from collections import Counter
from html.parser import HTMLParser
import json
import re
import sys
from pathlib import Path
from urllib.parse import unquote, urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parent))
from open_questions import QUESTION

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / "book"


class Page(HTMLParser):
    def __init__(self, path: Path, explorer: str):
        super().__init__()
        self.name = path.name
        self.ids = set()
        self.links = set()
        self.files = []
        self.article = None
        self.result_lemmas = {}
        self.in_disclosure = False
        self.reading_data = False
        self.reading_previews = False
        self.references = Counter()
        self.previews = {}
        self.code_links = 0
        self.owner = None
        self.edges = set()
        self.lookup = set()
        self.code_key = None
        self.in_code = False
        self.blocks = {}
        raw = path.read_text(encoding="utf-8")
        self.questions = {anchor for anchor, _ in QUESTION.findall(raw.partition("<script")[0])}
        self.question_links = re.findall(r'<a class="origin" href="([^"#]+)#([^"]+)">', raw)
        self.question_cards = re.findall(r'<article id="q-open-[^"]+" data-lean="(true|false)"', raw)
        if self.name == "index.html":
            route = re.search(r'<h2>Explore the main results</h2>(.*?)</section>', raw, re.S)
            if not route or 'href="results.html#highlights"' not in route[1]:
                raise ValueError("The main results need a link to the longer selection")
            self.home_tour = re.findall(r'<a href="results\.html#r-([^"]+)">', route[1])
            navs = re.findall(r"<nav\b[^>]*>(.*?)</nav>", raw, re.S)
            if len(navs) != 2 or navs[0] != navs[1] or "related-work.html" in navs[0]:
                raise ValueError("Keep the contents page navigation identical at both ends")
            main = re.search(r"<main>(.*)</main>", raw, re.S)[1]
            expected = ["related-work.html", "related-work.html#bibliography", "results.html",
                        "statements.html", "lemma-index.html", "sources.html", "open-questions.html", explorer]
            if re.findall(r'<a class="chapter" href="([^"]+)">', main)[-len(expected):] != expected:
                raise ValueError("Missing literature, index or explorer entry in the contents")
        if self.name.startswith("Chapter"):
            overview = re.findall(r'<section class="chapter-overview narrative".*?</section>', raw, re.S)
            if len(overview) != 1 or raw.index(overview[0]) > raw.index('<section class="book-module"'):
                raise ValueError(f"{self.name}: expected one opening explanation before the first lesson")
            if len(re.findall(r'<code><a href="[^"]*#decl-', overview[0])) < 2:
                raise ValueError(f"{self.name}: introduce the key definitions in the opening prose")
        if self.name == "results.html":
            tour = re.search(r'<aside class="picks"[^>]*>(.*?)</aside>', raw, re.S)
            if not tour:
                raise ValueError("Missing short tour of the results")
            self.shortcuts = re.findall(r'<a href="#r-([^"]+)">', tour[1])
            self.tour = re.findall(r'<article id="r-([^"]+)"[^>]* data-tour="true"', raw)
            self.highlights = re.findall(r'<article id="r-([^"]+)"[^>]* data-featured="true"', raw)
            self.open_questions = {key for key, body in re.findall(
                r'<article id="r-([^"]+)"[^>]*>(.*?)</article>', raw, re.S)
                if QUESTION.search(body)}
            self.unformalized = {key for key, heading in re.findall(
                r'<article id="r-([^"]+)"[^>]*>.*?<h3>(.*?)</h3>', raw, re.S)
                if "[NoLean]" in heading}
        if self.name == "statements.html":
            register = BOOK / "register"
            guide = json.loads((register / "guide-ranges.json").read_text())
            printed = json.loads((register / "report-locations.json").read_text())["locations"]
            expected = {"guide-" + key for key in guide} | {"report-" + num for num, _ in printed.values()}
            expected |= {"note-" + r["number"] for r in json.loads((register / "notes.json").read_text())}
            mapped = {label: item for item in json.loads((register / "proofs.json").read_text())
                      for label in item["ids"].split()}
            entries = re.findall(r'<details id="([^"]+)"[^>]* data-kind="(\w+)">'
                                 r'<summary>(.*?)</summary>(.*?)</details>', raw, re.S)
            if len(entries) != len(expected) or {key for key, *_ in entries} != expected:
                raise ValueError("The statement register must include each numbered entry and note once")
            for key, status, heading, body in entries:
                labels = mapped.get(key.split("-", 1)[1], {})
                exact = "lean" in labels or "history" in labels
                if (("[NoLean]" in heading) == exact or not '<div class="wording">' in body
                        or status != next((k for k in ("lean", "history", "partial") if k in labels), "written")
                        or ('class="proof-links"' in body) != (status != "written")
                        or bool(QUESTION.search(body))
                        != ("open" in labels)):
                    raise ValueError(f"Check the statement and proof label at {key}")
            self.statements = len(entries)
        self.counts = {unquote(target): int(count)
                       for target, count in re.findall(r'<a class="used-by" href="[^"]*#uses-([^"]+)">'
                                                       r'Used by (\d+) declarations?</a>', raw)}
        self.feed(raw)
        self.close()
        if self.previews.keys() != self.references.keys():
            diff = self.previews.keys() ^ self.references.keys()
            raise ValueError(f"{self.name}: unmatched preview keys {sorted(diff)[:5]}")
        for key, item in self.previews.items():
            if not (item.get("kind") and item.get("title") and item.get("lean")):
                raise ValueError(f"{self.name}: incomplete preview of {key}")

    def handle_starttag(self, tag, attrs):
        attr = dict(attrs)
        if tag == "details":
            if self.in_disclosure:
                raise ValueError(f"{self.name}: nested disclosure {attr}")
            self.in_disclosure = True
            self.owner = attr.get("id")
        if tag == "article" and self.name == "results.html":
            self.article = attr["id"]
            self.result_lemmas[self.article] = set()
        if "id" in attr:
            anchor = attr["id"]
            if anchor in self.ids:
                raise ValueError(f"{self.name}: duplicate anchor {anchor}")
            self.ids.add(anchor)
        if "data-refs" in attr:
            key = attr["id"].removeprefix("uses-")
            self.lookup.update((key, ref) for ref in attr["data-refs"].split())
        if "data-lemma" in attr:
            self.references[attr["data-lemma"]] += 1
        if tag == "a" and attr.get("class") == "code-ref":
            self.code_links += 1
            if "data-lemma" not in attr:
                raise ValueError(f"{self.name}: unresolved reference inside a code block {attr}")
        if tag == "button" and "data-copy" in attr:
            self.code_key = attr["data-copy"]
        if tag == "code" and self.code_key and attr.get("class") == "language-lean":
            self.in_code = True
            self.blocks[self.code_key] = []
        if tag == "a" and "href" in attr:
            link = urlsplit(attr["href"])
            if not link.scheme:
                anchor = unquote(link.fragment)
                self.links.add((link.path or self.name, anchor))
                if attr.get("class") == "code-ref" and self.name != "results.html":
                    self.edges.add((self.owner, anchor))
                if anchor.startswith(("decl-Collatz.", "lookup-CollatzAnalysis.", "lookup-CollatzOrdinal.")):
                    if "data-lemma" not in attr:
                        raise ValueError(f"{self.name}: no preview of {anchor}")
                if (self.article and not self.in_disclosure
                        and anchor.startswith(("decl-", "lookup-CollatzAnalysis."))):
                    # Core links drop the root Collatz namespace. Leave the
                    # full name on links to the separate Mathlib project.
                    lemma = anchor.split("-", 1)[1].removeprefix("Collatz.")
                    self.result_lemmas[self.article].add(lemma)
        if ((tag in {"script", "img", "iframe"} and "src" in attr)
                or (tag == "link" and "href" in attr)):
            raise ValueError(f"{self.name}: unexpected dependency {attr}")
        if tag == "script":
            self.reading_data = attr.get("id") == "reader-data"
            self.reading_previews = attr.get("id") == "lemma-previews"

    def handle_endtag(self, tag):
        if tag == "article":
            self.article = None
        if tag == "details":
            self.in_disclosure = False
            self.owner = None
        if tag == "script":
            self.reading_data = self.reading_previews = False
        if tag == "code" and self.in_code:
            self.in_code = False
            self.code_key = None

    def handle_data(self, text):
        if self.in_code:
            self.blocks[self.code_key].append(text)
        if self.reading_previews:
            self.previews = json.loads(text)
        if self.reading_data:
            data = json.loads(text)
            if data["code"].keys() != self.blocks.keys():
                raise ValueError(f"{self.name}: mismatch between displayed and copyable Lean")
            for key, code in data["code"].items():
                if "".join(self.blocks[key]).rstrip("\n") != code.rstrip("\n"):
                    raise ValueError(f"{self.name}: linked code differs at {key}")
            for record in data["files"].values():
                name = record["path"]
                if (ROOT / name).read_bytes() != record["source"].encode("utf-8"):
                    raise ValueError(f"{self.name}: stale file {name}")
                self.files.append(name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pages", metavar="DIR", type=Path, help="Check a staged project site")
    args = parser.parse_args()
    root = args.pages or BOOK
    app = "complex-explorer/index.html"
    explorer = app if args.pages else "../../" + app
    if args.pages:
        pdf = "Collatz-in-Lean.pdf"
        expected = {p.name for p in BOOK.glob("*.html")} | {app, pdf}
        actual = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
        if actual != expected:
            raise ValueError(f"Unexpected Pages contents. Missing {expected-actual}, extra {actual-expected}")
        for name, src in [(app, ROOT.parent / app), (pdf, BOOK / pdf)]:
            if (root / name).read_bytes() != src.read_bytes():
                raise ValueError(f"Stale copy of {name}")
    pages = {p.name: Page(p, explorer) for p in root.glob("*.html")}
    for page in pages.values():
        for dest, anchor in page.links:
            if dest == explorer and not anchor:
                if not (root / dest).is_file():
                    raise ValueError("The complex explorer is missing")
                continue
            if dest not in pages or (anchor and anchor not in pages[dest].ids):
                raise ValueError(f"{page.name}: broken link {dest}#{anchor}")
    edges = {edge for p in pages.values() for edge in p.edges}
    if edges != pages["sources.html"].lookup:
        raise ValueError("Direct uses disagree with the linked code")
    counts = Counter(dest for _, dest in edges)
    if counts != {target: n for p in pages.values() for target, n in p.counts.items()}:
        raise ValueError("Check the counts in the Used by links")
    report = json.loads((ROOT / "book/chapters.render-report.json").read_text())
    question_sources = {(p.name, anchor) for p in pages.values()
                        if p.name.startswith("Chapter") or p.name in {"results.html", "statements.html"}
                        for anchor in p.questions}
    question_page = pages["open-questions.html"]
    if (len(question_page.question_links) != len(question_sources)
            or set(question_page.question_links) != question_sources
            or len(question_page.question_cards) != report["open_questions"]["questions"]
            or question_page.question_cards.count("true") != report["open_questions"]["lean_statements"]):
        raise ValueError("The open question index must cover every marked question in the book")
    if report["previews"] != {
            p.name: {"elements": sum(p.references.values()), "distinct": len(p.references)}
            for p in pages.values() if p.references}:
        raise ValueError("Preview coverage differs from the reader report")
    # The results page repeats selected Mathlib statements from sources.html.
    if sum(p.code_links for p in pages.values() if p.name != "results.html") != report["code_references"]:
        raise ValueError("Missing or duplicate links resolved by Lean")
    results = json.loads((ROOT / "book/results.json").read_text(encoding="utf-8"))
    anchors = {"r-" + row["id"] for row in results}
    actual = {x for x in pages["results.html"].ids if x.startswith("r-")}
    if len(anchors) != len(results) or anchors != actual:
        raise ValueError(f"Results index mismatch. Missing {anchors-actual}, extra {actual-anchors}")
    index = pages["results.html"]
    tour = {row["id"] for row in results if row.get("start")}
    featured = {row["id"] for row in results if row.get("featured")}
    if (not tour or index.shortcuts != index.tour or set(index.tour) != tour
            or pages["index.html"].home_tour != index.tour):
        raise ValueError("The short tour and its links must present the same results in order")
    if not tour <= featured or set(index.highlights) != featured:
        raise ValueError("The short tour must be a subset of the highlights")
    if pages["results.html"].open_questions != {row["id"] for row in results if row.get("open")}:
        raise ValueError("Open questions must be separate from the proof statements")
    unformalized = {row["id"] for row in results if row.get("source")}
    if pages["results.html"].unformalized != unformalized:
        raise ValueError("Results without a complete Lean proof need [NoLean] in the title")
    for row in results:
        for name in row.get("analysis", []):
            if f"math-{row['id']}-{name}" not in pages["results.html"].ids:
                raise ValueError(f"Missing Mathlib disclosure for {name}")
        expected = set(row.get("lean", [])) | set(row.get("subsumes", []))
        expected.update(row.get("definitions", []))
        actual = pages["results.html"].result_lemmas["r-" + row["id"]]
        if expected != actual:
            raise ValueError(f"{row['id']}: missing links {expected-actual}, extra {actual-expected}")
    expected = Counter(p.relative_to(ROOT).as_posix() for p in (ROOT / "Collatz").rglob("*.lean"))
    # Standalone precompiled libraries in lakefile.toml.
    expected.update(["PrefixScan.lean", "WrapScan.lean", "DigitScan.lean", "ResidueScan.lean",
                     "BandScan.lean", "BandExactScan.lean"])
    seen = Counter(name for page in pages.values() for name in page.files)
    if expected != seen:
        raise ValueError(f"Missing {expected-seen}, extra {seen-expected}")
    print(f"Checked {sum(sum(p.references.values()) for p in pages.values())} preview targets, "
          f"{sum(len(p.blocks) for p in pages.values())} code blocks.")
    print(f"Checked {len(pages)} pages, {sum(len(p.links) for p in pages.values())} "
          f"local link targets, {len(anchors)} results, {pages['statements.html'].statements} register entries "
          f"and {len(seen)} byte-exact Lean sources.")


if __name__ == "__main__":
    main()
