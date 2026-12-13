#!/usr/bin/env python3
"""Check the generated offline pages using the Python standard library."""
from collections import Counter
from html.parser import HTMLParser
import json
import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]


class Page(HTMLParser):
    def __init__(self, path: Path):
        super().__init__()
        self.name = path.name
        self.ids = set()
        self.links = set()
        self.files = []
        self.article = None
        self.result_lemmas = {}
        self.in_disclosure = False
        self.reading_data = False
        raw = path.read_text(encoding="utf-8")
        if self.name.startswith("Chapter"):
            overview = re.findall(r'<section class="chapter-overview narrative".*?</section>', raw, re.S)
            if len(overview) != 1 or raw.index(overview[0]) > raw.index('<section class="book-module"'):
                raise ValueError(f"{self.name}: expected one opening explanation before the first lesson")
            if len(re.findall(r'<code><a href="[^"]*#decl-', overview[0])) < 2:
                raise ValueError(f"{self.name}: introduce the key definitions in the opening prose")
        if self.name == "results.html":
            self.open_questions = {key for key, body in re.findall(
                r'<article id="r-([^"]+)"[^>]*>(.*?)</article>', raw, re.S)
                if '<p class="open-question"><strong>Open question</strong>' in body}
            self.unformalized = {key for key, heading in re.findall(
                r'<article id="r-([^"]+)"[^>]*>.*?<h3>(.*?)</h3>', raw, re.S)
                if "[NoLean]" in heading}
        if self.name == "statements.html":
            register = path.parent / "register"
            guide = json.loads((register / "guide-ranges.json").read_text())
            printed = json.loads((register / "report-locations.json").read_text())["locations"]
            expected = {"guide-" + key for key in guide} | {"report-" + num for num, _ in printed.values()}
            mapped = {label: item for item in json.loads((register / "proofs.json").read_text())
                      for label in item["ids"].split()}
            entries = re.findall(r'<details id="([^"]+)"[^>]* data-kind="(\w+)">'
                                 r'<summary>(.*?)</summary>(.*?)</details>', raw, re.S)
            if len(entries) != len(expected) or {key for key, *_ in entries} != expected:
                raise ValueError("The statement register must include every report and guide entry once")
            for key, status, heading, body in entries:
                labels = mapped.get(key.split("-", 1)[1], {})
                exact = "lean" in labels or "history" in labels
                if (("[NoLean]" in heading) == exact or not '<div class="wording">' in body
                        or status != next((k for k in ("lean", "history", "partial") if k in labels), "written")
                        or ('class="proof-links"' in body) != (status != "written")
                        or ('<p class="open-question"><strong>Open question</strong>' in body)
                        != ("open" in labels)):
                    raise ValueError(f"Check the statement and proof label at {key}")
            self.statements = len(entries)
        self.feed(raw)
        self.close()

    def handle_starttag(self, tag, attrs):
        attr = dict(attrs)
        if tag == "details":
            if self.in_disclosure:
                raise ValueError(f"{self.name}: nested disclosure {attr}")
            self.in_disclosure = True
        if tag == "article" and self.name == "results.html":
            self.article = attr["id"]
            self.result_lemmas[self.article] = set()
        if "id" in attr:
            anchor = attr["id"]
            if anchor in self.ids:
                raise ValueError(f"{self.name}: duplicate anchor {anchor}")
            self.ids.add(anchor)
        if tag == "a" and "href" in attr:
            link = urlsplit(attr["href"])
            if not link.scheme:
                anchor = unquote(link.fragment)
                self.links.add((link.path or self.name, anchor))
                if self.article and anchor.startswith("decl-"):
                    # The renderer shortens only the root Collatz namespace.
                    lemma = anchor.removeprefix("decl-").removeprefix("Collatz.")
                    self.result_lemmas[self.article].add(lemma)
        if ((tag in {"script", "img", "iframe"} and "src" in attr)
                or (tag == "link" and "href" in attr)):
            raise ValueError(f"{self.name}: unexpected dependency {attr}")
        if tag == "script":
            self.reading_data = attr.get("id") == "reader-data"

    def handle_endtag(self, tag):
        if tag == "article":
            self.article = None
        if tag == "details":
            self.in_disclosure = False
        if tag == "script":
            self.reading_data = False

    def handle_data(self, text):
        if self.reading_data:
            for record in json.loads(text)["files"].values():
                name = record["path"]
                if (ROOT / name).read_bytes() != record["source"].encode("utf-8"):
                    raise ValueError(f"{self.name}: stale file {name}")
                self.files.append(name)


def main():
    pages = {p.name: Page(p) for p in (ROOT / "book").glob("*.html")}
    for page in pages.values():
        for dest, anchor in page.links:
            if dest == "../../complex-explorer/index.html" and not anchor:
                if not (ROOT / "book" / dest).is_file():
                    raise ValueError("The complex explorer is missing")
                continue
            if dest not in pages or (anchor and anchor not in pages[dest].ids):
                raise ValueError(f"{page.name}: broken link {dest}#{anchor}")
    results = json.loads((ROOT / "book/results.json").read_text(encoding="utf-8"))
    anchors = {"r-" + row["id"] for row in results}
    actual = {x for x in pages["results.html"].ids if x.startswith("r-")}
    if len(anchors) != len(results) or anchors != actual:
        raise ValueError(f"Results index mismatch. Missing {anchors-actual}, extra {actual-anchors}")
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
    seen = Counter(name for page in pages.values() for name in page.files)
    if expected != seen:
        raise ValueError(f"Missing {expected-seen}, extra {seen-expected}")
    print(f"Checked {len(pages)} pages, {sum(len(p.links) for p in pages.values())} "
          f"local link targets, {len(anchors)} results, {pages['statements.html'].statements} register entries "
          f"and {len(seen)} byte-exact Lean sources.")


if __name__ == "__main__":
    main()
