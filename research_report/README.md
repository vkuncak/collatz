# Collatz research report

Current version: **8 December 2026 — integrated literature and critical reassessment**, 321 pages.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Start or resume research](../CONTINUATION.md).
- [Review method, complete assessments, and comparison](../research_directions/report-reassessment-2026-12-08/README.md).
- [Build and verification record](report_validation.json).

The report separates proved mathematical statements, conditional
implications, finite evidence, and open obligations. Universal reduction
coverage and the Collatz conjecture remain open.

## What this version adds

Three chapters integrate work previously recorded separately:

| Location in this edition | Chapter source | Content |
|---|---|---|
| Section 32, p. 182 | [classical_connections.tex](sections/classical_connections.tex) | Bernstein 1994; Bernstein–Lagarias 1996; Lagarias 1985 and 1990; clock and rationality conventions; rational cycles; exact source-cylinder and least-representative connections. |
| Section 33, p. 187 | [complex_extensions.tex](sections/complex_extensions.tex) | Cosine and critical-integer entire extensions, exact complex examples, published dynamical scope, extension dependence, and the local explorer with reproducible figures. |
| Section 35, p. 203 | [critical_reassessment.tex](sections/critical_reassessment.tex) | Fresh assessment before reading the designated plan, explicit later comparison, revised priorities, an unproved aggregate-loss contract, and a proved restricted switch decoder with its limitations. |

The existing introduction and background point to these chapters.
The earlier plan is retained as an earlier program; the final
reassessment governs current priorities. Unrecovered late progress
announcements are recorded as leads, not imported as theorems.

The assessment favors actual-source arithmetic and a coefficient crossing
inside the established safe offset budget as the strategic objective.
The fixed linear carry problem remains a concrete test. The old plan
already included the broader criterion; this revision changes its
priority and sharpens the required endpoint consequence of a new estimate.
No uniform crossing or carry-exclusion theorem is claimed.

## Build

From the repository root:

    bash research_report/build.sh
    python research_report/check_sources.py

The build uses Tectonic when available, otherwise a complete TeX Live or
MiKTeX installation with `latexmk`. The compiled PDF is copied to this
directory; intermediates remain in the ignored `build/` directory.

The report's source links are pinned to the research snapshot printed on
its cover and recorded in [source_manifest.json](source_manifest.json).
That source checkpoint precedes the final report-packaging commit.
The manifest preserves the historical frozen research hashes and formal
receipts, while adding the integrated review, recovery, explorer, and
reassessment sources. Integrity checks do not imply a new replay of the
historical Python research suites or Lean proofs.

The figure generator uses Node.js and Python with Pillow:

    python research_directions/report-reassessment-2026-12-08/render_complex.py

The [HTML explorer](../complex-explorer/index.html) opens locally without
a server or dependency installation. Its finite plotted classifications
are numerical observations, not proofs of escape or integer convergence.

## Provenance and previous edition

The preceding report had 305 pages and was dated 7 December 2026.
Its SHA-256 is

    02dc65885b11466ec18a8e46771af01d3be00ef41188c16e2be6e5d7b6f604db

The exact previous PDF remains available at
[the pre-integration baseline](https://github.com/vkuncak/collatz/blob/889c305c6e374eb08fbaaa14d634e47f39a1301b/research_report/collatz_ordinal_report.pdf).
Its [README](history/README-2026-12-07.md) and
[validation record](history/report_validation-2026-12-07.json)
are archived byte-for-byte. Relative links inside that archived README
retain their original historical context.

[REVIEW.md](REVIEW.md) and [dependency_review.md](dependency_review.md)
record the current review followed by prior rounds. The
[related-work integration note](RELATED_WORK_NOTES.md) maps the paper
reviews to their report locations. Read
[AGENTS.md](../AGENTS.md) before extending a claim.
