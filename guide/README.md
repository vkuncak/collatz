# Collatz research guide

A self-contained tutorial and research handoff, dated **9 December 2026**.

- [Read the complete guide](collatz_research_guide.md).
- [Read the typeset PDF](collatz_research_guide.pdf).
- [Resume the live project](../CONTINUATION.md).

The guide introduces the conjecture and its iteration conventions, develops the exact certificate and source machinery, surveys relevant primary literature, and states the main conditional results as theorems with their open premises visible. It then preserves the older research families, experiments, formal scope and current next tasks. It includes the later results that are outside the frozen 484-page report.

## Contents

1. The problem, proof routes and reading plan.
2. Shared language: clocks, affine words, parity cylinders, inverse guards, descent and mergers.
3. Literature organized by the proof obligation each technique can address.
4. Smaller-source mergers on the sufficient set 20 modulo 27, including recursive coverage, explicit remaining classes and the complete fixed-pair compiler.
5. The Mersenne and endpoint program, first-crossing budgets, all distinct charge ledgers, source constraints and approximation interfaces.
6. Density, source conditioning, long initial ascents and the relative tail criterion.
7. Symbolic realization, rational generation, ordinal and feature barriers, and the complete-resolver theorem.
8. Older families, grammar bounds, recorded computations, formal verification and complex dynamics.
9. Concrete continuation targets, reproduction and branch continuity.
10. Complete component register.
11. Inherited report result register.
12. Bibliography and provenance.

The guide distinguishes full elementary proofs, inherited proof outlines with exact source links, conditional implications, open targets, finite experiments and formal results under their documented assumptions. It does not claim a proof of Collatz or a fresh audit of every inherited proof.

## Complete companion catalogues

The frozen baseline is main after PR 45 was merged.[^readme-baseline] The catalogue covers all **2,024 tracked files** in **124 components**. The compiled report input graph has **157 TeX files**, **444 statement environments** and **423 proof environments**. Statement counts include definitions and examples; they are not counts of independent theorems.

[^readme-baseline]: Exact baseline commit: `59b2ffe9185bb72d2fff44e9c85cc4d72f9f7ee2`.

- [Every baseline file](source_index.md) and [exact file manifest](source_manifest.json).
- [Report result index](report_results.md) and [complete original statement/proof TeX](report_results.json).
- [Consolidated bibliography](references.bib) and [all inherited bibliography variants](bibliography_catalogue.json): 66 inherited keys plus 11 added entries.
- [Guide theorem index](guide_theorems.json).
- [Verification scope](VERIFICATION.md), [machine-readable validation](guide_validation.json), and [publication record](PUBLICATION.md).

These are deterministic catalogues of the named baseline. They preserve historical files and provenance without treating every artifact as a separate mathematical result. The original report PDF and all mathematical components remain unchanged.

## Edit and rebuild

Edit the chapter files in [parts/](parts/), then run from the repository root:

    python guide/build.py
    python guide/validate.py

Prerequisites:

- a Git checkout containing the pinned baseline;
- Python 3;
- **Pandoc** (required; the reviewed build used Pandoc 3.1.11.1);
- PyMuPDF for validation; and
- either Tectonic or a complete LaTeX installation with `latexmk` and the packages listed in [header.tex](header.tex).

The bibliography conversion also uses Pandoc. Intermediate files stay in the ignored build directory. To assemble Markdown and catalogues alone:

    python guide/build.py --markdown-only

All chapter-fragment links are relative to the final guide directory. The PDF rewrites research links to the pinned baseline, current navigation to main, and new guide links to its publication branch, so references remain useful outside a local checkout. Read the source Markdown for local links.
