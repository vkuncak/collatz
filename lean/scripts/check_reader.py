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
    expected = Counter(p.relative_to(ROOT).as_posix() for p in (ROOT / "Collatz").rglob("*.lean"))
    seen = Counter(name for page in pages.values() for name in page.files)
    if expected != seen:
        raise ValueError(f"Missing {expected-seen}, extra {seen-expected}")
    print(f"Checked {len(pages)} pages, {sum(len(p.links) for p in pages.values())} "
          f"local link targets and {len(seen)} byte-exact Lean sources.")


if __name__ == "__main__":
    main()
