# Collatz Descent Certificates and Rational Coverage

The report is organized around established results and their dependencies,
including the structured counterexample search and rational reformulation.
The current supporting research snapshot is
[6531cdd72e126a87a701e21d67a2466fd5abde71](https://github.com/vkuncak/collatz/commit/6531cdd72e126a87a701e21d67a2466fd5abde71),
dated 6 December 2026.

**Read the report:** [collatz_ordinal_report.pdf](collatz_ordinal_report.pdf).
The main LaTeX source is [main.tex](main.tex), with proofs in [sections/](sections/)
and bibliography in [references.bib](references.bib).

## Main argument

1. The problem, proof status, and dependency structure.
2. Exact affine descent certificates and compositional guards.
3. The total rational generator, exact basin coverage, denominator clearing,
   the classical denominator-three criterion, and exact index-search bounds.
4. Independent totality and relative completeness of the frozen selector hierarchy.
5. Actual maximal phases, retained-target clipping, and the natural rank
   needed for their recursive calls, with a complete finite-budget phase verifier.
6. Rational-center transfer, uniformly certified digit families, and the
   infinite maximal-phase obstruction to the old grammar and complete-tail classifications.
7. Rational target coordinates, the distinct-odd-state inequality, finite multiplier-band exit, and
   the obstruction to finite rational-function ranking formulas.
8. Exact remaining proof obligations and the resulting research direction.

The appendices preserve the detailed family/parser catalogue, subset
density proofs, intrinsic call ranks, abstract ordinal calibration,
mixed-base rewriting and older feature barriers, targeted search evidence,
and formalization/reproducibility records. Their placement reflects their
role in the current proof strategy, not a withdrawal of their results.

## Scientific scope

A checked first descent excludes a least counterexample in its class. It
does not alone establish convergence of every member. The rational
generator is total and its positive integer image is exactly the
terminating basin; universal coverage of the positive integers remains
unproved. The proposed repeated-tail grammar is explicitly limited by an
infinite family requiring a maximal 1100 phase before its next tail.

Selected inputs with millions of digits were proved convergent by exact
computation. The complete recorded local interval remains 2 through
100,000; these selected computations do not enlarge a contiguous
verification bound. No literature-priority claim is made.

Ordinary proofs, finite exact checks, and the existing internal Lean
development are distinguished. The 464 audited Lean declarations and
246 Python test groups are historical cumulative counts through cycle 12.
The rational and structured-search work adds no Lean declaration.
Compiling this report does not replay all historical research tests.

## Build

From the repository root:

    python3 research_report/check_sources.py
    bash research_report/build.sh

The build prefers Tectonic and otherwise uses latexmk with a complete
TeX Live or MiKTeX installation. Packages are listed in main.tex.
There are no external fonts, figures, shell-escape steps, or bibliography
services. Python 3.9 or later suffices for the source-integrity checker.
Intermediate TeX files, logs, and Tectonic cache are kept in ignored build/.
The compiled PDF is tracked for direct review.

## Provenance and validation

Every source link is pinned to the stated research snapshot.
[source_manifest.json](source_manifest.json) records source and formal
receipt hashes. [check_sources.py](check_sources.py) also validates the
188 artifact hashes recorded across formal cycles 1–11. Hash validation
establishes integrity, not theorem correctness or program refinement.

[REVIEW.md](REVIEW.md) preserves the original manuscript review and records
the established-results reorganization review.
[dependency_review.md](dependency_review.md) explains the allocation.
[report_validation.json](report_validation.json) records the actual build,
reference checks, source integrity, and PDF inspection.

Formal replay is a separate operation using Lean 4.36.0 and the pinned
jech-formal revision d1e620e5f5ba43c73579f1689542a2fde6886944.
See [the formal instructions](../collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md).
The ambient set-theory assumptions and remaining implementation-refinement
gap are stated in the evidence appendix.

The report is maintained on research/structured-counterexample-search.
Its source reorganization does not alter the frozen research receipts.
