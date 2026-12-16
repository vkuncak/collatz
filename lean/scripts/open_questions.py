"""Build a searchable index from the book's marked question paragraphs."""
from collections import defaultdict
from html import escape, unescape
from pathlib import Path
import re
from urllib.parse import unquote

PAGE = "open-questions.html"
# The label and ID are emitted by render_markdown. Ignore the copies in scripts.
QUESTION = re.compile(
    r'<p class="open-question" id="(open-[^"]+)"><strong>Open question</strong>(.*?)</p>',
    re.S,
)
STATEMENT = re.compile(r'The Lean statement is\s*\(<code><a href="[^"]*#([^"]+)"[^>]*>(.*?)</a></code>\)')


def collect(page, raw):
    """Return the stable anchor, rendered question, and optional statement label."""
    for anchor, prompt in QUESTION.findall(raw.partition("<script")[0]):
        lean = STATEMENT.search(prompt)
        if "The Lean statement is" in prompt and not lean:
            raise ValueError(f"Missing Lean statement link at {page}#{anchor}")
        yield anchor, prompt.strip(), lean


def write(output, chapters, refs):
    import render_textbook as reader

    pages = {f"Chapter{reader.chapter_tag(c['chapter'])}.html":
             f"Chapter {c['chapter']} · {c['title']}" for c in chapters}
    pages.update({"results.html": "Results by question", "statements.html": "Statement register"})
    items = {}
    origins = 0
    for page, label in pages.items():
        scope = "Chapter" if page.startswith("Chapter") else "Result" if page == "results.html" else "Register"
        for anchor, prompt, lean in collect(page, (output.parent / page).read_text()):
            if lean:
                definition = refs.library.nodes.get(unquote(unescape(lean[1])))
                if not definition or definition[1].is_private or definition[1].kind not in {"def", "abbrev"}:
                    raise reader.RenderError(f"Expected a public definition for {page}#{anchor}")
            # Normalize per-render attributes while retaining equations and links.
            prompt = re.sub(r'\b(href)="#', rf'\1="{page}#', prompt)
            prompt = re.sub(r' (?:id|data-lemma)="[^"]+"', '', prompt)
            key = " ".join(prompt.split())
            row = items.setdefault(key, {"anchor": anchor, "prompt": prompt, "lean": bool(lean),
                                         "sources": defaultdict(list)})
            row["sources"][scope].append((page, anchor, label))
            origins += 1
    rows = []
    for row in items.values():
        anchor, prompt, lean = row["anchor"], row["prompt"], row["lean"]
        sources = [f'<a class="origin" href="{page}#{origin}">{escape(label)}</a>'
                   for group in row["sources"].values() for page, origin, label in group]
        status = "Stated in Lean" if lean else "Written question"
        rows.append(
            f'<article id="q-{anchor}" data-lean="{str(lean).lower()}" '
            f'data-scope="{escape(" ".join(row["sources"]))}">'
            f'<div class="meta"><span>{status}</span><a href="#q-{anchor}">Permalink</a></div>'
            f'<div class="prompt">{prompt}</div><div class="origins">{" · ".join(sources)}</div></article>'
        )
    template = Path(__file__).with_suffix(".html").read_text()
    for name, value in {"cards": "\n".join(rows), "count": str(len(rows)),
                        "css": reader.embedded_katex_css(), "js": reader.embedded_katex_js()}.items():
        template = template.replace(f"<!-- {name} -->", value)
    output.write_text(template, encoding="utf-8")
    return {"questions": len(rows), "occurrences": origins, "lean_statements": sum(r["lean"] for r in items.values())}
