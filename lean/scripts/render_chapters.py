#!/usr/bin/env python3
"""Build the offline Collatz reader, adapted from vkuncak/jech-formal."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import html
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import render_textbook as reader
import results_index
import literature
import statement_index
import source_index
import lean_previews

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / "book"
ARCHIVE = ROOT / ".lake" / "Collatz-in-Lean.zip"


def write_lemma_index(progress: dict, references: reader.ReferenceIndex, output: Path) -> None:
    esc = html.escape
    chapters = {f"Chapter{row['chapter']:02d}.html": f"{row['chapter']}. {row['title']}"
                for row in progress["chapters"] if row["status"] != "pending"}
    by_chapter: dict[str, list[reader.LemmaEntry]] = {}
    for entry in sorted(references.lemmas.values(), key=lambda item: item.name.casefold()):
        by_chapter.setdefault(entry.target.page, []).append(entry)
    options = ['<option value="">All chapters</option>']
    sections = []
    for page, entries in sorted(by_chapter.items()):
        options.append(f'<option value="{esc(page)}">{esc(chapters[page])}</option>')
        articles = []
        for entry in entries:
            statement = (f'<div class="english-statement">{entry.statement_html}</div>' if entry.statement_html
                         else "")
            lean = (f'<pre><code>{esc(entry.lean)}</code></pre>' if entry.lean else
                    '<p class="missing">The Lean statement is available in its chapter.</p>')
            articles.append(f'<article id="{esc(entry.target.anchor)}" class="lemma-entry">'
                            f'<h3><a class="lemma-name" href="{esc(entry.target.href(""))}">{esc(entry.name)}</a></h3>'
                            f'{statement}{lean}</article>')
        sections.append(f'<details class="lemma-chapter" data-chapter="{esc(page)}">'
                        f'<summary>{esc(chapters[page])} <span>({len(entries)})</span></summary>'
                        + "\n".join(articles) + '</details>')
    index_js = r'''
(() => {
  const search = document.getElementById("lemma-filter");
  const chapter = document.getElementById("lemma-chapter");
  const status = document.getElementById("lemma-count");
  const groups = Array.from(document.querySelectorAll(".lemma-chapter"), group => ({
    group,
    entries: Array.from(group.querySelectorAll(".lemma-entry"), entry => ({
      entry,
      name: entry.querySelector(".lemma-name").textContent.toLowerCase()
    }))
  }));
  const typeset = group => {
    for (const node of group.querySelectorAll("[data-tex]:not([data-index-typeset])")) {
      if (!window.katex) break;
      if (node.closest("[hidden]")) continue;
      window.katex.render(node.dataset.tex, node, {displayMode: node.classList.contains("math-display"),
        throwOnError: false, trust: false, output: "htmlAndMathml"});
      node.dataset.indexTypeset = "";
    }
  };
  const filter = () => {
    const query = search.value.toLowerCase().trim();
    let count = 0;
    for (const {group, entries} of groups) {
      const inChapter = !chapter.value || chapter.value === group.dataset.chapter;
      let matches = 0;
      for (const {entry, name} of entries) {
        const visible = inChapter && name.includes(query);
        entry.hidden = !visible;
        if (visible) matches++;
      }
      group.hidden = !matches;
      if (matches && (query || chapter.value)) group.open = true;
      if (matches && group.open) typeset(group);
      count += matches;
    }
    status.textContent = count + (count === 1 ? " statement" : " statements");
  };
  for (const {group} of groups) group.addEventListener("toggle", () => {
    if (group.open) typeset(group);
  });
  const showTarget = () => {
    if (!location.hash) return;
    let id;
    try { id = decodeURIComponent(location.hash.slice(1)); } catch { return; }
    const entry = document.getElementById(id);
    if (!entry?.classList.contains("lemma-entry")) return;
    search.value = chapter.value = "";
    filter();
    entry.closest("details").open = true;
    typeset(entry);
    entry.scrollIntoView();
  };
  search.addEventListener("input", filter);
  chapter.addEventListener("change", filter);
  window.addEventListener("hashchange", showTarget);
  showTarget();
})();
'''
    css = '''
:root{color-scheme:light}*{box-sizing:border-box}body{max-width:1050px;margin:0 auto;padding:32px 24px 70px;background:#fcfbf8;color:#26332c;font:18px/1.6 Georgia,serif}a{color:#275f4b;text-underline-offset:.2em}h1{margin-bottom:.3rem}h3{margin:0;font-size:1.05rem;overflow-wrap:anywhere;font-family:monospace}.filters{display:flex;flex-wrap:wrap;align-items:end;gap:1rem;margin:1.25rem 0}.filters label{display:grid;font:600 .9rem/1.5 system-ui,sans-serif}.filters input,.filters select{font:inherit;padding:.45rem;border:1px solid #aab8af;border-radius:.25rem;max-width:100%}.filters input{width:min(28rem,80vw)}.lemma-chapter{border-top:1px solid #d9dfd8;padding:.7rem 0}.lemma-chapter summary{cursor:pointer;font-weight:700}.lemma-chapter summary span,#lemma-count,.missing{color:#526056}.lemma-entry{padding:1rem 0;border-bottom:1px solid #e7e9e3;scroll-margin-top:1rem}.lemma-entry:target{outline:2px solid #69917e;outline-offset:4px}.lemma-entry pre{font-size:.83rem;line-height:1.5;overflow:auto;padding:.6rem .8rem;background:#f0f1ec;border-radius:.25rem;margin:.5rem 0 0;tab-size:2}.english-statement p,.missing{margin:.45rem 0}.math-display{overflow:auto}[hidden]{display:none!important}@media(max-width:600px){body{padding:20px 18px}}
'''
    count = len(references.lemmas)
    document = f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; font-src data:; img-src data:; connect-src 'none'; base-uri 'none'; form-action 'none'">
<title>Lemma index · {reader.BOOK_TITLE}</title>
<style>{reader.embedded_katex_css()}</style><style>{css}</style></head>
<body><nav aria-label="Book navigation"><a href="index.html">{reader.BOOK_TITLE} contents</a> · <a href="results.html">Results by question</a> · <a href="statements.html">Statement register</a> · <a href="sources.html">All declarations and files</a></nav>
<main><h1>Lemma index</h1><p>Browse theorems by chapter. Documentation appears alongside the Lean statements when available. Select a Lean name to open the checked declaration.</p>
<div class="filters"><label>Filter by Lean name <input id="lemma-filter" type="search" autocomplete="off"></label>
<label>Chapter <select id="lemma-chapter">{"".join(options)}</select></label></div>
<p id="lemma-count" role="status">{count} statements</p>{"".join(sections)}</main>
<script>{reader.embedded_katex_js()}</script><script>{index_js}</script></body></html>
'''
    output.write_text(document, encoding="utf-8")


def contents(chapters: list[dict]) -> str:
    parts = {1: "First steps", 5: "Returns and residues", 8: "Research topics"}
    rows = []
    for manifest in chapters:
        n = manifest["chapter"]
        if n in parts:
            rows.append(f'<h2>{parts[n]}</h2>')
        rows.append(f'<a class="chapter" href="Chapter{n:02d}.html">'
                    f'<span>{n:02d}</span><div><strong>{html.escape(manifest["title"])}</strong>'
                    f'<p>{html.escape(manifest["subtitle"])}</p></div><span aria-hidden="true">→</span></a>')
    template = (Path(__file__).parent / "contents.html").read_text(encoding="utf-8")
    template = template.replace("<!-- open-css -->", reader.OPEN_QUESTION_STYLE)
    return template.replace("<!-- chapters -->", "\n".join(rows))


def render(dest: Path) -> None:
    paths = sorted(BOOK.glob("chapter[0-9][0-9].json"))
    loaded = [reader.load_manifest(path, ROOT) for path in paths]
    chapters = [manifest for manifest, _ in loaded]
    for i, (path, manifest) in enumerate(zip(paths, chapters), 1):
        if path.name != f"chapter{i:02d}.json" or manifest["chapter"] != i:
            raise reader.RenderError(f"Expected consecutive chapter {i} at {path}")
    modules = [module for _, group in loaded for module in group]
    expected = Counter(p.relative_to(ROOT).as_posix() for p in (ROOT / "Collatz").rglob("*.lean"))
    actual = Counter(m.path for m in modules)
    if not chapters or expected != actual:
        raise reader.RenderError(f"Module coverage mismatch. Missing {expected-actual}, excess {actual-expected}")
    names = Counter(d.qualified_name for m in modules for d in m.declarations if not d.is_private)
    if names and max(names.values()) > 1:
        raise reader.RenderError(f"Duplicate public names {sorted(k for k,v in names.items() if v > 1)}")
    pages = [(reader.chapter_page(path), group) for path, (_, group) in zip(paths, loaded)]
    refs = reader.ReferenceIndex(pages)
    refs.library = lean_previews.Library(pages)
    summary = []
    for path, chapter in zip(paths, loaded):
        page = reader.chapter_page(path)
        result = reader.build(path, dest / page, loaded=chapter, references=refs)
        if not result["source_coverage_exact"] or not result["math_coverage"]["all_source_math_accounted"]:
            raise reader.RenderError(f"Source or equation coverage failure in {page}")
        coverage = result["exercise_coverage"]
        if coverage["status"] != "passed":
            raise reader.RenderError(f"Check exercises in {page}: {coverage}")
        row = {k: result[k] for k in ("module_count", "public_declaration_count", "source_coverage_exact",
                                     "narrative_word_count", "proof_disclosure_count", "solution_disclosure_count",
                                     "manifest_sha256", "html_sha256")}
        row.update(page=page, expressions=result["math_coverage"]["rendered_expression_count"],
                   exercises=coverage["observed"])
        summary.append(row)
        print(f"{page}  {row['module_count']} modules, {row['narrative_word_count']} words")
    write_lemma_index({"chapters": [dict(c, status="completed") for c in chapters]},
                      refs, dest / reader.LEMMA_INDEX_PAGE)
    (dest / "index.html").write_text(contents(chapters), encoding="utf-8")
    results = results_index.write(BOOK, chapters, refs, dest / results_index.PAGE)
    print(f"{results['entries']} results by question, {results['linked_lemmas']} distinct Lean links")
    related = literature.write(BOOK, refs, dest / literature.PAGE)
    print(f"{related['topics']} literature topics, {related['bibliography_entries']} references")
    register = statement_index.write(BOOK, refs, dest / statement_index.PAGE)
    print(f"{register['guide']} guide entries, {register['report']} report entries, {register['notes']} notes")
    sources = source_index.write(BOOK, modules, refs, dest / source_index.PAGE)
    print(f"{sum(sources.values())} declaration and source lookups")
    for filename in (reader.LEMMA_INDEX_PAGE, results_index.PAGE, literature.PAGE, statement_index.PAGE,
                     source_index.PAGE):
        output = dest / filename
        output.write_text(refs.library.decorate(filename, output.read_text()))
    usages = sum(map(len, refs.library.links.values()))
    print(f"{usages} uses resolved by Lean, {sum(r['elements'] for r in refs.library.counts.values())} previews")
    report = {"code_references": usages, "previews": refs.library.counts, "results": results, "register": register, "sources": sources, "related_work": related, "scope": "Source and rendering checks only. Compile the Lean modules separately.",
              "modules": len(modules), "public_declarations": len(names), "chapters": summary,
              "index_sha256": {n: hashlib.sha256((dest / n).read_bytes()).hexdigest()
                               for n in ("index.html", reader.LEMMA_INDEX_PAGE, results_index.PAGE, literature.PAGE, statement_index.PAGE, source_index.PAGE)}}
    (dest / "chapters.render-report.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")


def package(dest: Path) -> None:
    """Create a portable, local copy only when explicitly requested."""
    ARCHIVE.parent.mkdir(exist_ok=True)
    with ZipFile(ARCHIVE, "w") as z:
        app = ROOT.parent / "complex-explorer/index.html"
        files = [("lean/book/" + path.name, path) for path in sorted(dest.glob("*.html"))]
        files.append(("complex-explorer/index.html", app))
        for relative, path in files:
            info = ZipInfo(relative)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, path.read_bytes(), compress_type=ZIP_DEFLATED)
    print(ARCHIVE)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare a fresh render with the committed reader")
    parser.add_argument("--zip", action="store_true", help="Also export a portable ZIP under .lake/")
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        dest = Path(temp)
        render(dest)
        files = sorted(dest.iterdir())
        if args.check:
            stale = [p.name for p in files if not (BOOK / p.name).exists()
                     or p.read_bytes() != (BOOK / p.name).read_bytes()]
            stale.extend(sorted(p.name for p in BOOK.glob("Chapter*.html") if not (dest / p.name).exists()))
            if stale:
                raise reader.RenderError(f"Stale output: {stale}")
        else:
            for path in files:
                (BOOK / path.name).write_bytes(path.read_bytes())
        if args.zip:
            package(dest)


if __name__ == "__main__":
    main()
