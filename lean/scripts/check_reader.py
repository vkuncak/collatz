#!/usr/bin/env python3
"""Check the generated offline pages using the Python standard library."""
from collections import Counter
from html.parser import HTMLParser
import json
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
        self.in_disclosure = False
        self.reading_data = False
        self.feed(path.read_text(encoding="utf-8"))
        self.close()

    def handle_starttag(self, tag, attrs):
        attr = dict(attrs)
        if tag == "details":
            if self.in_disclosure:
                raise ValueError(f"{self.name}: nested disclosure {attr}")
            self.in_disclosure = True
        if "id" in attr:
            anchor = attr["id"]
            if anchor in self.ids:
                raise ValueError(f"{self.name}: duplicate anchor {anchor}")
            self.ids.add(anchor)
        if tag == "a" and "href" in attr:
            link = urlsplit(attr["href"])
            if not link.scheme:
                self.links.add((link.path or self.name, unquote(link.fragment)))
        if ((tag in {"script", "img", "iframe"} and "src" in attr)
                or (tag == "link" and "href" in attr)):
            raise ValueError(f"{self.name}: unexpected dependency {attr}")
        if tag == "script":
            self.reading_data = attr.get("id") == "reader-data"

    def handle_endtag(self, tag):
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
            if dest not in pages or (anchor and anchor not in pages[dest].ids):
                raise ValueError(f"{page.name}: broken link {dest}#{anchor}")
    results = json.loads((ROOT / "book/results.json").read_text(encoding="utf-8"))
    anchors = {"r-" + row["id"] for row in results}
    actual = {x for x in pages["results.html"].ids if x.startswith("r-")}
    if len(anchors) != len(results) or anchors != actual:
        raise ValueError(f"Results index mismatch. Missing {anchors-actual}, extra {actual-anchors}")
    for row in results:
        for name in row.get("analysis", []):
            if f"math-{row['id']}-{name}" not in pages["results.html"].ids:
                raise ValueError(f"Missing Mathlib disclosure for {name}")
        for name in row.get("lean", []) + row.get("subsumes", []):
            if not any(a == "decl-Collatz." + name for _, a in pages["results.html"].links):
                raise ValueError(f"Missing results link for {name}")
    expected = Counter(p.relative_to(ROOT).as_posix() for p in (ROOT / "Collatz").rglob("*.lean"))
    seen = Counter(name for page in pages.values() for name in page.files)
    if expected != seen:
        raise ValueError(f"Missing {expected-seen}, extra {seen-expected}")
    print(f"Checked {len(pages)} pages, {sum(len(p.links) for p in pages.values())} "
          f"local link targets, {len(anchors)} results and {len(seen)} byte-exact Lean sources.")


if __name__ == "__main__":
    main()
