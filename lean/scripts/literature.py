"""Render the reading guide and its linked bibliography from the project catalogue."""
from __future__ import annotations

from html import escape
import json
from pathlib import Path
import re
import unicodedata
from urllib.parse import urlsplit

import render_textbook as reader

PAGE = "related-work.html"
NOTES = "research_directions/related-work-notes-2026-12-12/"
BLOB = "https://github.com/vkuncak/collatz/blob/main/"


def plain_title(title):
    """The guide's CSL titles contain four short formula fragments."""
    for old, new in [(r"\leq", "≤"), (r"\times", "×"), (r"\in ", "∈ "),
                     (r"2^{\lceil\log_2(L)\rceil}", "2^⌈log₂(L)⌉")]:
        title = title.replace(old, new)
    if "\\" in title or "$" in title:
        raise reader.RenderError(f"Check the formula in the title {title}")
    return " ".join(title.split())


def author(a):
    if "literal" in a:
        return a["literal"]
    return " ".join(a[k] for k in ("given", "dropping-particle", "non-dropping-particle",
                                     "family", "suffix") if k in a)


def guide_entry(entry, edits):
    year = entry["issued"]["date-parts"]
    authors = entry["author"]
    first = authors[0]
    return dict({"id": entry["id"], "authors": ", ".join(map(author, authors)),
                 "sort": first.get("family") or first.get("literal"),
                 "title": entry["title"], "year": year[0][0] if year else "",
                 "url": entry.get("URL"), "doi": entry.get("DOI"),
                 "venue": entry.get("container-title", "")}, **edits)


def links(row):
    url, doi = row.get("url") or "", row.get("doi") or ""
    items = []
    arxiv = re.fullmatch(r"https://arxiv.org/(?:html|abs|pdf)/((?:math/)?[\d.]+(?:v\d+)?)", url)
    if arxiv:
        items.append(("arXiv " + arxiv[1], "https://arxiv.org/abs/" + arxiv[1]))
    if doi:
        items.append(("DOI", "https://doi.org/" + doi))
    if row.get("publisher"):
        items.append(("Journal", row["publisher"]))
    if url and not arxiv and "doi.org/" not in url:
        host = urlsplit(url).netloc
        label = row.get("label") or ("rStation" if host == "rstation.ai" else
                "GitHub" if host == "github.com" else "PDF" if url.endswith(".pdf") else "Source")
        items.append((label, url))
    if not items or any(not url.startswith("https://") for _, url in items):
        raise reader.RenderError(f"Missing or invalid publication link for {row['id']}")
    return items


def catalogue(book):
    source = json.loads((book.parents[1] / "guide/bibliography_catalogue.json").read_text())
    local = json.loads((book / "register/reference-additions.json").read_text())
    updates = local["updates"]
    rows = [guide_entry(e, updates.get(e["id"], {})) for e in source["canonical"]]
    if updates.keys() - {row["id"] for row in rows}:
        raise reader.RenderError("Unknown guide citation in the link updates")
    rows.extend(local["additional"])

    def sort_key(r):
        key = r.get("sort", r["authors"].split(",")[0]).casefold()
        return unicodedata.normalize("NFKD", key), str(r["year"]), r["title"]

    records = {}
    for i, r in enumerate(sorted(rows, key=sort_key), 1):
        key = r["id"]
        if key in records or not re.fullmatch(r"[\w.-]+", key):
            raise reader.RenderError(f"Duplicate or invalid bibliography key {key}")
        r["links"] = links(r)
        r["title"] = plain_title(r["title"])
        r["number"] = i
        if not r.get("kind"):
            if (r.get("url") or "").startswith("https://rstation.ai/"):
                r["kind"] = "Agent manuscript"
            elif (r.get("doi") or "").startswith("10.5281/zenodo."):
                r["kind"] = "Zenodo manuscript"
            elif r["links"][0][0].startswith("arXiv") and not r.get("doi") and not r.get("venue"):
                r["kind"] = "Preprint"
        records[key] = r
    return records


def citation(row):
    key = row["id"]
    number = row["number"]
    venues = [str(r) for r in (row.get("venue"), row["year"]) if r]
    venue = " · ".join(venues)
    status = row.get("kind")
    mark = f'<span class="status">{escape(status)}</span>' if status else ""
    sources = " ".join(f'<a href="{escape(url)}">{escape(label)}</a>' for label, url in row["links"])
    return (f'<li id="ref-{key}" data-key="{key}"><a class="number" href="#ref-{key}">[{number}]</a>'
            f'<div><div class="by">{escape(row["authors"])} {mark}</div>'
            f'<cite>{escape(row["title"])}</cite>'
            f'<div class="where">{escape(venue)} <span class="urls">{sources}</span></div></div></li>')


def write(book, refs, output):
    records = catalogue(book)
    cited = set()
    notes = set()

    def link(m):
        text, scheme, key = m.groups()
        if scheme == "note":
            filename = NOTES + key + ".md"
            if not (book.parents[1] / filename).is_file():
                raise reader.RenderError(f"Unknown reading note {key}")
            notes.add(key)
            return f"[{text}]({BLOB}{filename})"
        if key not in records:
            raise reader.RenderError(f"Missing bibliography entry {key}")
        cited.add(key)
        row = records[key]
        href = escape(row["links"][0][1])
        return (f'<a href="{href}">{escape(" ".join(text.split()))}</a>'
                f'<sup><a href="#ref-{key}" title="{escape(row["title"])}">{row["number"]}</a></sup>')

    source = (book / "related-work.md").read_text()
    source = re.sub(r"\[([^\[\]]+)\]\((cite|note):([\w.-]+)\)", link, source)
    if "(cite:" in source or "(note:" in source:
        raise reader.RenderError("Unresolved reference in the related-work chapter")
    title, rest = source.split("\n", 1)
    if title != "# Related work":
        raise reader.RenderError("Missing literature heading")
    intro, *parts = re.split(r"^## (.+?) \{#([a-z-]+)\}$", rest, flags=re.M)
    sections, nav = [], []
    count = 0

    def render(s, key):
        nonlocal count
        body, _, _, meta = reader.render_markdown(s.strip(), "lit-" + key, references=refs, page=PAGE)
        count += meta["rendered_expression_count"]
        return body

    for heading, key, text in zip(parts[::3], parts[1::3], parts[2::3], strict=True):
        kind = f"lit-{key}"
        nav.append(f'<li><a href="#{kind}">{escape(heading)}</a></li>')
        sections.append(f'<section class="topic" id="{kind}"><h2><a href="#{kind}">'
                        f'{escape(heading)}</a></h2>{render(text, key)}</section>')
    template = (Path(__file__).parent / PAGE).read_text()
    fields = {"intro": render(intro, "intro"), "topics": "\n".join(sections),
              "map": "".join(nav), "katex-css": reader.embedded_katex_css(),
              "katex-js": reader.embedded_katex_js(), "open-css": reader.OPEN_QUESTION_STYLE,
              "bibliography": "\n".join(citation(r) for r in records.values()), "total": str(len(records))}
    for key, value in fields.items():
        template = template.replace(f"<!-- {key} -->", value)
    output.write_text(template)
    return {"topics": len(sections), "bibliography_entries": len(records), "cited": len(cited),
            "notes": sorted(notes), "expressions": count}
