# Guarded Collatz Descent, Recursive Certificates, and Ordinal Calibration

A research report consolidating completed cycles 1–12 at research snapshot
[`265104e635a9526bdb7bc78ba36749856b317b02`](https://github.com/vkuncak/collatz/commit/265104e635a9526bdb7bc78ba36749856b317b02),
dated 6 December 2026.

**Read the report:** [collatz_ordinal_report.pdf](collatz_ordinal_report.pdf).
The main LaTeX source is [main.tex](main.tex), with modular proofs in
[sections/](sections/) and the bibliography in [references.bib](references.bib).
For a shorter introduction, see the existing [one-page overview](../ONE_PAGE_OVERVIEW.md).

## Contents and scientific scope

The report develops exact guarded affine descent, original-target composition
and symbolic guard pullback; calibration of the stopped Collatz basin and
artificial copying models; the frozen certificate hierarchy and its strict
finite tiers; exact ordinal and natural ranks for the call abstractions;
actual maximal phases and retained-target clipping; complete finite parsers
for specified families; exact density series and controlled tails; and
mixed-base rewriting and finite-feature ranking obstructions.

The final section explains the precise counterexample consequence and the
remaining research obligations. A first-descent class excludes a **least**
counterexample. A single descent certificate does not alone prove convergence
of every member of its class. The local recorded complete interval remains
2 through 100,000; this work has not established a new numerical verification
record or universal Collatz coverage. "New acceptance" is relative to a
specified preceding selector; literature novelty is unestablished.

The report distinguishes ordinary mathematical proofs, finite executable
evidence, and the internal Lean interface. The 464 audited Lean declarations
and 246 Python test groups are **recorded cumulative research counts**.
Compiling this report does not replay those research checks. Cycle 12 adds no
Lean declarations. The proposed repeated-connector budget remains a paper
result; a corresponding cycle-13 parser is not reported as implemented.

## Build

From the repository root:

```sh
python3 research_report/check_sources.py
bash research_report/build.sh
```

The build prefers **Tectonic** (validated with 0.17.0). On its first run,
Tectonic may download its standard TeX bundle. Alternatively, it uses
`latexmk -pdf` with a complete TeX Live or MiKTeX distribution. The required
packages are listed in `main.tex`; there are no external fonts, figures,
shell-escape steps, or bibliography services. BibTeX runs as part of the
build. Python 3.9 or later suffices for the source-integrity checker.
The build keeps Tectonic's cache inside ignored `build/tectonic-cache/`
unless `TECTONIC_CACHE_DIR` is already set.

The compiled deliverable is `collatz_ordinal_report.pdf`. Intermediate TeX
files and logs go into ignored `build/`. The PDF is intentionally tracked so
the pull request can be reviewed without a local TeX installation.

## Provenance and validation

Every `\source{...}` link in the manuscript points to the fixed research
snapshot, so later edits to the research branch cannot silently change the
supporting text. [source_manifest.json](source_manifest.json) records the
SHA-256 hashes of cited files and the formal verification receipts.
[check_sources.py](check_sources.py) also validates the 188 artifact hashes
recorded across formal cycles 1–11. Hash validation establishes integrity,
not theorem correctness or implementation refinement.

[REVIEW.md](REVIEW.md) records the independent source and scope review.
[report_validation.json](report_validation.json) records the report build,
reference checks, integrity check, and PDF inspection. These files describe
the checks performed for this report and keep them separate from the earlier
research replays.

Formal replay remains a separate operation using Lean 4.36.0 and the pinned
`jech-formal` revision `d1e620e5f5ba43c73579f1689542a2fde6886944`.
See [the cycle-11 formal instructions](../collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md).
The explicit ambient `SetTheory V`, upstream bootstrap assumptions, audit
root sets, and the remaining Python/internal refinement gap are stated in
the report's evidence appendix.

## Review workflow

All deliverables for this report are confined to `research_report/`.
The research implementation and its frozen receipts are unchanged.
The report branch is `docs/latex-research-report`; its PR targets
`research/ordinal-collatz` and is intended for the repository owner's review
and merge.
