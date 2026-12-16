#!/usr/bin/env python3
"""Build the offline Collatz reader, adapted from vkuncak/jech-formal."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import html
import json
import shutil
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import render_textbook as reader
import open_questions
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
    chapters = {f"Chapter{reader.chapter_tag(row['chapter'])}.html": f"{row['chapter']}. {row['title']}"
                for row in progress["chapters"] if row["status"] != "pending"}
    # Keep the old file name and all theorem anchors stable for external links.
    # The same data supply the hover help and the searchable statements.
    chapters[lean_previews.SOURCE_PAGE] = "Mathlib development"
    by_chapter = {}
    for key, (_, decl, target) in references.library.nodes.items():
        if decl.is_private or decl.kind in {"instance", "example"}:
            continue
        by_chapter.setdefault(target.page, []).append((target, references.library.preview(key)))
    options = ['<option value="">All sections</option>']
    sections = []
    for page, entries in sorted(by_chapter.items()):
        options.append(f'<option value="{esc(page)}">{esc(chapters[page])}</option>')
        articles = []
        for target, entry in sorted(entries, key=lambda pair: pair[1]["title"].casefold()):
            prose = entry["statementHtml"]
            statement = f'<div class="english-statement">{prose}</div>' if prose else ""
            lean = f'<pre><code>{esc(entry["lean"])}</code></pre>'
            kind = "result" if entry["kind"].split()[-1] in lean_previews.THEOREMS else "definition"
            articles.append(f'<article id="{esc(target.anchor)}" class="lemma-entry" data-kind="{kind}">'
                            f'<h3><a class="lemma-name" href="{esc(target.href(""))}">{esc(entry["title"])}</a></h3>'
                            f'{statement}{lean}</article>')
        sections.append(f'<details class="lemma-chapter" data-chapter="{esc(page)}">'
                        f'<summary>{esc(chapters[page])} <span>({len(entries)})</span></summary>'
                        + "\n".join(articles) + '</details>')
    index_js = r'''
(() => {
  const search = document.getElementById("lemma-filter");
  const chapter = document.getElementById("lemma-chapter");
  const status = document.getElementById("lemma-count");
  const kind = document.getElementById("lemma-kind");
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
        const visible = inChapter && (!kind.value || kind.value === entry.dataset.kind)
          && name.includes(query);
        entry.hidden = !visible;
        if (visible) matches++;
      }
      group.hidden = !matches;
      group.querySelector("summary span").textContent = "(" + matches + ")";
      if (matches && (query || chapter.value)) group.open = true;
      if (matches && group.open) typeset(group);
      count += matches;
    }
    status.textContent = count + (count === 1 ? " declaration" : " declarations");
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
    search.value = chapter.value = kind.value = "";
    filter();
    entry.closest("details").open = true;
    typeset(entry);
    entry.scrollIntoView();
  };
  search.addEventListener("input", filter);
  chapter.addEventListener("change", filter);
  kind.addEventListener("change", filter);
  window.addEventListener("hashchange", showTarget);
  showTarget();
})();
'''
    css = '''
:root{color-scheme:light}*{box-sizing:border-box}nav{display:flex;flex-wrap:wrap;gap:.65rem 1rem;justify-content:space-between;padding:1.25rem 0;border-bottom:1px solid #b4c6bc;font:600 .86rem/1.4 system-ui,sans-serif}
body{max-width:1050px;margin:0 auto;padding:0 24px 70px;background:#fcfbf8;color:#26332c;font:18px/1.6 Georgia,serif}a{color:#275f4b;text-underline-offset:.2em}h1{font-size:clamp(2rem,5vw,3.4rem);line-height:1.12;letter-spacing:-.04em;font-weight:400;margin:1.5rem 0 .6rem}
main>p{max-width:78ch}h3{margin:0;font-size:1.05rem;overflow-wrap:anywhere;font-family:monospace}.filters{display:flex;flex-wrap:wrap;align-items:end;gap:.75rem;padding:.85rem;margin:1.25rem 0;background:#eaf1eb;border-top:2px solid #41775e}.filters label{display:grid;gap:.15rem;flex:1 1 11rem;min-width:0;max-width:100%;font:600 .9rem/1.5 system-ui,sans-serif}.filters input,.filters select{font:inherit;padding:.45rem;border:1px solid #aab8af;border-radius:.25rem;max-width:100%}.filters label:first-child{flex-grow:1.5}.filters label:nth-child(2){flex-grow:2.3}.filters input{width:100%;min-width:0}.filters select{min-width:0;width:100%}.lemma-chapter{border-top:1px solid #d9dfd8;padding:.7rem 0}.lemma-chapter summary{cursor:pointer;font-weight:700}.lemma-chapter summary span,#lemma-count,.missing{color:#526056}.lemma-entry{overflow-wrap:anywhere;padding:1rem 0;border-bottom:1px solid #e7e9e3;scroll-margin-top:1rem}.lemma-entry:target{outline:2px solid #69917e;outline-offset:4px}.lemma-entry pre{font-size:.83rem;line-height:1.5;overflow:auto;padding:.6rem .8rem;background:#f0f1ec;border-radius:.25rem;margin:.5rem 0 0;tab-size:2}.english-statement p,.missing{margin:.45rem 0}.math-display{overflow:auto}[hidden]{display:none!important}@media(max-width:600px){body{padding:0 16px 4rem}.filters{gap:.38rem;padding:.65rem}}
'''
    count = sum(map(len, by_chapter.values()))
    document = f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; font-src data:; img-src data:; connect-src 'none'; base-uri 'none'; form-action 'none'">
<title>Search Lean · {reader.BOOK_TITLE}</title>
<style>{reader.embedded_katex_css()}</style><style>{css}</style></head>
<body><nav aria-label="Book navigation"><a href="index.html">{reader.BOOK_TITLE}</a><a href="results.html">Results</a><a href="statements.html">Statement register</a><a href="sources.html">Source index</a></nav>
<main><h1>Search Lean</h1><p>Find a definition or theorem by name. Try <code>landing</code> or <code>mersenne_rises</code>. Select a name to read it in context. For private names or earlier projects, <a href="sources.html#tools">search all sources</a>.</p>
<div class="filters"><label>Filter by Lean name <input id="lemma-filter" type="search" autocomplete="off"></label>
<label>Section <select id="lemma-chapter">{"".join(options)}</select></label>
<label>Kind <select id="lemma-kind"><option value="">All kinds</option><option value="definition">Definitions</option><option value="result">Theorems and lemmas</option></select></label></div>
<p id="lemma-count" role="status">{count} declarations</p>{"".join(sections)}</main>
<script>{reader.embedded_katex_js()}</script><script>{index_js}</script></body></html>
'''
    output.write_text(document, encoding="utf-8")


def contents(chapters: list[dict]) -> str:
    parts = {
        1: "First steps",
        5: "Returns and residues",
        8: "Research topics",
        13: "Heights and first visits",
        19: "Competing starts",
        24: "Finding the least start",
        27: "How far can the inverse estimate be off?",
        32: "Comparing clocks and sources",
        36: "Convergence and boundedness",
        40: "Records and table size",
        44: "First drops and exact peaks",
        48: "Computing first drops",
        52: "Binary digits and exact growth",
        57: "Unsigned termination and height",
        60: "Missing bits and machine cycles",
        64: "Binary transducers and circuits",
        72: "Escape, contraction and peaks",
        75: "Counting, memory and rank",
        78: "Backward reachability and regular languages",
        84: "Decision diagrams and surviving starts",
        88: "Smaller visitors and inverse records",
    }
    rows = []
    for manifest in chapters:
        n = manifest["chapter"]
        if n in parts:
            rows.append(f'<h2>{parts[n]}</h2>')
        rows.append(f'<a class="chapter" href="Chapter{reader.chapter_tag(n)}.html">'
                    f'<span>{reader.chapter_tag(n)}</span><div><strong>{html.escape(manifest["title"])}</strong>'
                    f'<p>{html.escape(manifest["subtitle"])}</p></div><span aria-hidden="true">→</span></a>')
    template = (Path(__file__).parent / "contents.html").read_text(encoding="utf-8")
    quick_links = [("results.html", "Results"), ("lemma-index.html", "Search Lean"),
                   ("statements.html", "Statement register"), (open_questions.PAGE, "Open questions"),
                   ("../../complex-explorer/index.html", "Complex explorer")]
    links = "".join(f'<a href="{url}">{label}</a>' for url, label in quick_links)
    template = template.replace("<!-- quick-links -->", links)
    results = json.loads((BOOK / "results.json").read_text(encoding="utf-8"))
    stops = "".join(f'<li><a href="results.html#r-{row["id"]}">{html.escape(row["start"])}</a></li>'
                    for row in results if row.get("start"))
    template = template.replace("<!-- main-results -->", stops)
    template = template.replace("<!-- open-css -->", reader.OPEN_QUESTION_STYLE)
    return template.replace("<!-- chapters -->", "\n".join(rows))


def render(dest: Path) -> None:
    paths = reader.chapter_manifests(BOOK)
    loaded = [reader.load_manifest(path, ROOT) for path in paths]
    chapters = [manifest for manifest, _ in loaded]
    for path, manifest in zip(paths, chapters):
        if path.name != f"chapter{reader.chapter_tag(manifest['chapter'])}.json":
            raise reader.RenderError(f"Chapter number does not match {path}")
    modules = [module for _, group in loaded for module in group]
    expected = Counter(p.relative_to(ROOT).as_posix() for p in (ROOT / "Collatz").rglob("*.lean"))
    # Standalone precompiled libraries in lakefile.toml.
    expected.update(["PrefixScan.lean", "WrapScan.lean", "DigitScan.lean", "ResidueScan.lean",
                     "BandScan.lean", "BandExactScan.lean"])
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
    questions = open_questions.write(dest / open_questions.PAGE, chapters, refs)
    print(f"{questions['questions']} open questions, {questions['lean_statements']} stated in Lean")
    sources = source_index.write(BOOK, modules, refs, dest / source_index.PAGE)
    print(f"{sum(sources.values())} declaration and source lookups")
    for filename in (reader.LEMMA_INDEX_PAGE, results_index.PAGE, literature.PAGE, statement_index.PAGE,
                     source_index.PAGE, open_questions.PAGE):
        output = dest / filename
        output.write_text(refs.library.decorate(filename, output.read_text()))
    usages = sum(map(len, refs.library.links.values()))
    print(f"{usages} uses resolved by Lean, {sum(r['elements'] for r in refs.library.counts.values())} previews")
    report = {"code_references": usages, "previews": refs.library.counts, "results": results, "register": register, "sources": sources, "related_work": related, "open_questions": questions, "scope": "Source and rendering checks only. Compile the Lean modules separately.",
              "modules": len(modules), "public_declarations": len(names), "chapters": summary,
              "index_sha256": {n: hashlib.sha256((dest / n).read_bytes()).hexdigest()
                               for n in ("index.html", reader.LEMMA_INDEX_PAGE, results_index.PAGE, literature.PAGE, statement_index.PAGE, source_index.PAGE, open_questions.PAGE)}}
    (dest / "chapters.render-report.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")


def stage_pages(rendered: Path, site: Path) -> None:
    """Put just the reader, its print fallback and the explorer at a project-site root."""
    site.mkdir(parents=True, exist_ok=False)
    app = "complex-explorer/index.html"
    for page in rendered.glob("*.html"):
        # The offline book lives two levels below the repository root.
        # On Pages these links must also work under a prefix such as /collatz/.
        html = page.read_text(encoding="utf-8")
        (site / page.name).write_text(
            html.replace(f'href="../../{app}"', f'href="{app}"'), encoding="utf-8")
    (site / app).parent.mkdir()
    shutil.copyfile(ROOT.parent / app, site / app)
    shutil.copyfile(BOOK / "Collatz-in-Lean.pdf", site / "Collatz-in-Lean.pdf")
    print(f"Staged GitHub Pages in {site}")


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
    parser.add_argument("--pages", metavar="DIR", type=Path, help="Stage GitHub Pages in a new directory")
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
        if args.pages:
            stage_pages(dest, args.pages)


if __name__ == "__main__":
    main()
