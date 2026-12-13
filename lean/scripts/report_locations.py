#!/usr/bin/env python3
"""Refresh the printed report's numbering after a report publication.

This optional step needs PyMuPDF and the .aux file of the published PDF.
The ordinary reader build uses the small checked-in location table.
"""
from hashlib import sha256
import json
from pathlib import Path
import re

import fitz

ROOT = Path(__file__).resolve().parents[2]
REPORT = ROOT / "research_report"
OUTPUT = ROOT / "lean/book/register/report-locations.json"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    pdf = REPORT / "collatz_ordinal_report.pdf"
    if digest(pdf) != digest(REPORT / "build/main.pdf"):
        raise ValueError("Use the auxiliary files of the same PDF")
    statements = json.loads((ROOT / "guide/report_results.json").read_text())["statements"]
    with fitz.open(pdf) as doc:
        names = doc.resolve_names()
        pages = [p.get_text() for p in doc]
        # All the statement environments share a LaTeX counter. Sort the
        # printed destinations from the top to the bottom of each page.
        order = sorted((p["page"] + 1, -p["to"][1], name.removeprefix("theorem."))
                       for name, p in names.items() if name.startswith("theorem."))
    aux = (REPORT / "build/main.aux").read_text()
    labels = {key: [num, int(page)] for key, num, page in re.findall(
        r"\\newlabel\{([^{}]+)\}\{\{([^{}]*)\}\{(\d+)\}", aux)}
    crossrefs = {key for row in statements for key in re.findall(r"\\(?:eq|c)?ref\{([^}]+)\}", row["tex"])}
    # Several files are included *inside* another section. A file-by-file
    # zip with the PDF would give the wrong number to the later statements.
    named = {s["id"]: labels[s["labels"][0]][0] for s in statements if s["labels"]}
    taken = set(named.values())
    by_number = {num: page for page, _, num in order}
    if (len(order) != len(statements) or len(named) != len(taken)
            or len(by_number) != len(order) or taken - by_number.keys()):
        raise ValueError("The statement list and PDF destinations differ")
    by_id = {}
    for row, (_, _, position) in zip(statements, order, strict=True):
        if row["id"] not in named and position in taken:
            raise ValueError(f"Unlabeled statement needs identification at {row['id']}")
        n = named.get(row["id"], position)
        # TeX sometimes emits the anchor at the end of the previous
        # page. Use the printed heading, which the reader will look for.
        heading = row["environment"].capitalize() + " " + n
        suffix = r"\s*\(" if row["title_tex"] else r"\."
        pattern = re.compile(r"^\s*" + re.escape(heading) + suffix, re.M)
        anchor = by_number[n]
        matches = [p for p in (anchor, anchor + 1)
                   if p <= len(pages) and pattern.search(pages[p-1])]
        if len(matches) != 1:
            raise ValueError(f"Check printed heading {heading} at page {anchor}: {matches}")
        by_id[row["id"]] = [n, matches[0]]
    fields = [f'  "pdf_sha256": "{digest(pdf)}"']
    for section, table in (("locations", by_id), ("references", {k: labels[k] for k in sorted(crossrefs)})):
        body = ",\n".join(f'    {json.dumps(k)}: {json.dumps(v)}' for k, v in table.items())
        fields.append(f'  "{section}": {{\n{body}\n  }}')
    OUTPUT.write_text("{\n" + ",\n".join(fields) + "\n}\n")
    print(f"{len(by_id)} locations and {len(crossrefs)} cross references in {OUTPUT.name}")


if __name__ == "__main__":
    main()
