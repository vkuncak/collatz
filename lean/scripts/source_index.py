"""Deep lookup for the book, including older records and optional Lean libraries."""
from __future__ import annotations

from collections import Counter
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import re
from urllib.parse import quote

import render_textbook as reader

PAGE = "sources.html"
BLOB = "https://github.com/vkuncak/collatz/blob/main/"
OLD = "collatz_ordinal"
# The first four reports of this branch are already on the PR when
# the book is prepared. Their commit remains a permanent source link.
INITIAL = "https://github.com/vkuncak/collatz/blob/0762882a7e3e5a6ae3cc26a69578196c03208d7c/"


def github(path):
    base = INITIAL if path.startswith("research_directions/spaced-inverses-2026-12-13/") else BLOB
    return base + quote(path)


def declaration_id(name):
    return "lookup-" + name


def optional_library(root, files, historical, library):
    """Publish declaration slices verbatim. Keep file context and its assumptions visible."""
    entries = []
    receipts = {}
    counts = Counter()
    for path in sorted(files):
        relative = path.relative_to(root).as_posix()
        data = path.read_bytes()
        cycle = ""
        receipt = ""
        if historical:
            record = path.parent / "verification_receipt.json"
            if record not in receipts:
                receipts[record] = json.loads(record.read_text())
            log = receipts[record]
            if log["status"] != "passed" or sha256(data).hexdigest() != log["sha256"].get(path.name):
                raise reader.RenderError(f"Historical source disagrees with its receipt: {relative}")
            revision = path.parent.name.removeprefix("formal").removeprefix("_cycle") or "1"
            cycle = f"Cycle {revision} · "
            receipt = f' · <a href="{github(record.relative_to(root).as_posix())}">Original check</a>'
        module = reader.parse_module(relative, path.stem, data.decode("utf-8"))
        for d in module.declarations:
            if d.is_private:
                continue
            name = d.qualified_name
            if historical:
                counts[record] += 1
            line = reader.line_number(module.source, d.start)
            caption = f"{cycle}{path.stem} · {d.kind}"
            body = escape(module.source[d.start:d.end].rstrip())
            if historical:
                library.save(module, d, declaration_id(name), PAGE)
            else:
                body = library.code(declaration_id(name), PAGE)
            if d.kind in {"lemma", "theorem"} and not reader.lean_statement(module, d):
                raise reader.RenderError(f"Check the declaration boundary of {name}")
            link = f'<a href="{github(relative)}#L{line}">File and context</a>'
            identifier = escape(declaration_id(name))
            label = (f'<code>{escape(name)}</code>' if historical
                     else library.source_label(declaration_id(name), name))
            users = library.used_by(declaration_id(name), PAGE)
            more = " · " + users if users else ""
            if relative.startswith("lean-mathlib/CollatzAnalysis/Gelfond/"):
                more += ' · <a href="#gelfond-credit">Alick and Marshall · Apache 2.0</a>'
            text = (f'<details class="entry" id="{identifier}"><summary>'
                    f'{label} <span>{escape(caption)}</span></summary>'
                    f'<p class="locator"><a href="#{identifier}">Permalink</a> · {link}{receipt}{more}</p>'
                    f'<pre><code>{body}</code></pre></details>')
            entries.append((name, text))
    for record, log in receipts.items():
        if counts[record] != log["public_declarations_audited"]:
            raise reader.RenderError(f"Historical public declaration count mismatch at {record}")
    return [v for _, v in sorted(entries)]


def core(modules, refs, *, private=False):
    entries = []
    for module in modules:
        for decl in module.declarations:
            if decl.is_private != private:
                continue
            target = refs.library.nodes[decl.anchor][2].href(PAGE)
            caption = Path(module.path).stem + " · " + decl.kind
            name = decl.qualified_name
            label = refs.library.source_label(decl.anchor, name)
            entries.append((name, f'<a class="entry" href="{escape(target)}">{label}'
                                  f' <span>{escape(caption)}</span></a>'))
    return [v for _, v in sorted(entries)]


def source_title(path):
    text = path.read_text()
    for line in text.splitlines():
        if line.startswith("# "):
            return re.sub(r"[*`$]", "", line[2:]).strip()
    return path.stem.replace("_", " ").capitalize()


def note_link(root, path):
    name = path.relative_to(root).as_posix()
    title = source_title(path)
    return (f'<a href="{github(name)}" class="entry"><strong>{escape(title)}</strong> '
            f'<span>{escape(name)}</span></a>')


def report_files(root):
    catalogue = json.loads((root / "guide/report_results.json").read_text())
    by_source = Counter(r["source"] for r in catalogue["statements"])
    links = []
    for name in catalogue["input_order"]:
        if not (root / name).is_file():
            raise reader.RenderError(f"Missing report file: {name}")
        n = by_source.get(name, 0)
        description = f'{n} numbered ' + ("entry" if n == 1 else "entries") if n else "Other material"
        links.append(f'<a href="{github(name)}" class="entry"><code>{escape(name)}</code> '
                     f'<span>{description}</span></a>')
    return links


def write(book, modules, refs, output):
    root = book.parents[1]
    collections = [("core", "Lean in the chapters", core(modules, refs)),
                   ("mathlib", "Lean with Mathlib",
                    optional_library(root, (root / "lean-mathlib/CollatzAnalysis").rglob("*.lean"), False, refs.library)),
                   ("private", "Private helpers in the chapters", core(modules, refs, private=True)),
                   ("earlier", "Historical Lean",
                    optional_library(root, (root / OLD).glob("formal*/Collatz*.lean"), True, refs.library))]
    for key, folder, title in (("research", "research_directions", "Research directions"),
                               ("original", OLD, "Earlier projects"),
                               ("history", "historical", "Historical records")):
        files = sorted(p for p in (root / folder).rglob("*.md")
                       if not any(s.startswith(".") for s in p.relative_to(root).parts))
        collections.append((key, title, [note_link(root, p) for p in files]))
    supplements = [root / folder / name for folder in ("guide", "research_report")
                   for name in ("landing_predecessors.md", "coordinated_climbs.md", "cycle_bound.md",
                                "binary_transducers.md")]
    supplements.append(root / "research_report/landing_transducers.md")
    supplements.append(root / "research_report/regular_invariants.md")
    supplements.append(root / "research_report/paired_transducers.md")
    supplements.append(root / "research_report/sequential_circuits.md")
    supplements.append(root / "research_report/carry_abstractions.md")
    supplements.append(root / "research_report/height_automata.md")
    supplements.append(root / "research_report/squaring_circuits.md")
    supplements.append(root / "research_report/regular_escape.md")
    supplements.append(root / "research_report/grammar_escape.md")
    supplements.append(root / "research_report/recursive_peaks.md")
    supplements.append(root / "research_report/continuation_counts.md")
    supplements.append(root / "research_report/survival_machines.md")
    supplements.append(root / "research_report/time_rank.md")
    supplements.append(root / "research_report/backward_languages.md")
    supplements.append(root / "research_report/backward_states.md")
    supplements.append(root / "research_report/regular_limit.md")
    supplements.append(root / "research_report/fixed_cut.md")
    supplements.append(root / "research_report/arrival_phase.md")
    supplements.append(root / "research_report/first_dates.md")
    supplements.append(root / "research_report/decision_diagrams.md")
    supplements.append(root / "research_report/parity_diagrams.md")
    supplements.append(root / "research_report/isolated_starts.md")
    supplements.append(root / "research_report/window_diagrams.md")
    supplements.append(root / "research_report/credit_programs.md")
    supplements.append(root / "research_report/credit_density.md")
    supplements.append(root / "research_report/record_tree.md")
    supplements.append(root / "research_report/binary_review.md")
    supplements.extend((root / "guide/formalizations.md", root / "research_report/rational_digits.md"))
    collections.append(("supplements", "Guide and report supplements", [note_link(root, p) for p in supplements]))
    collections.append(("report", "Report sources in reading order", report_files(root)))
    summary = {k: len(v) for k, _, v in collections}
    options, sections = [], []
    for key, title, rows in collections:
        options.append(f'<option value="{key}">{title} ({len(rows)})</option>')
        sections.append(f'<section id="group-{key}" data-kind="{key}"><h2>{title} '
                        f'<span>{len(rows)}</span></h2>\n' + "\n".join(rows) + '</section>')
    template = (Path(__file__).parent / PAGE).read_text()
    # Distribute the attribution and terms with the offline declaration excerpts.
    port = root / "lean-mathlib/CollatzAnalysis/Gelfond"
    for name in ("NOTICE", "LICENSE"):
        template = template.replace(f"<!-- gelfond-{name} -->",
                                    escape((port / name).read_text(encoding="utf-8")))
    template = template.replace("<!-- groups -->", "\n".join(sections))
    template = template.replace("<!-- options -->", "".join(options))
    output.write_text(template)
    return summary
