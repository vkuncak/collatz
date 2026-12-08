# Collatz research report

Current edition: **8 December 2026 — smaller mergers on a sufficient set**, **479 pages**.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Resume from the current checkpoint](../CONTINUATION.md).
- [Read the frozen sufficient-set component](../research_directions/sufficient-set-mergers-2026-12-08/README.md).
- [Read the preserved endpoint component](../research_directions/endpoint-height-selection-2026-12-08/README.md).
- [Inspect build, preservation and verification](report_validation.json).

The main research direction is now smaller-source mergers inside
S={x>0:x=20 modulo 27}. The primary Monks theorem places every divergent
positive orbit and every nontrivial positive cycle in this set. A merger
with a strictly smaller member of the same set would give the required
induction. **Universal smaller-S merger coverage remains unproved.**

## New results and their limits

| Result | Proved conclusion | Remaining scope |
|---|---|---|
| Global sufficient-set bridge | Exact strong induction on S, with the base 20; the known hitting theorem is reconstructed by a complete 19-edge potential. | The universal merger premise is not supplied by the literature theorem. |
| Dyadic normalization | The smallest S-member on a dyadic ray gives the exact size test. The automatic outside-S predecessor fails even after this normalization. | Other inverse branches remain available. |
| Unbounded one-run family | Actual smaller ancestors with word 1^(v−2)01; disjoint classes have relative natural density exactly 1/6 in S and in every fixed repeated-return cylinder. | This is a reduction-family density, not full coverage or a counterexample-density estimate. |
| Expanding first returns | Complete 111100 repetition cylinders, all next lifts, and five whole-family merger certificates with coefficientwise guards. | A common remaining progression survives every displayed rule at every repetition depth. |
| Two-arm merger | The class x=128+1296t merges with y=20+216t through different actual paths. | A literal smaller forward return is unnecessary; this one class does not close the induction. |
| Long-ascent analysis | Exact time-b threshold, reproduced finite counts, and a uniform-growth exceptional-exponent obstruction to one direct ambient-count transfer. | Relative descent by time 2b, progression-specific estimates, and deadline-only methods remain open. |
| Preserved full-endpoint continuation | Conditional full-exposure charge criteria, more terminal precision, exact height limitations and incoming-state correction. | Actual-source charge bounds and the charge-to-small-pair implication remain unproved. |

## Reading route

| Topic | Compiled location | Source |
|---|---|---|
| Current direction and preserved endpoint work | Sections 1.1–1.2, pp. 11–12 | [introduction.tex](sections/introduction.tex) |
| Primary coverage and exact S-induction | Section 2, p. 22 | [sufficient_global.tex](sections/sufficient_global.tex) |
| Dyadic projection and one-run family | Sections 2.1–2.3, pp. 23–25 | [sufficient_arithmetic.tex](sections/sufficient_arithmetic.tex) |
| Expanding cylinders and merger certificates | Section 2.4, pp. 25–26 | [sufficient_expanding.tex](sections/sufficient_expanding.tex) |
| Long-ascent target and transfer obstruction | Section 2.5, pp. 26–28 | [sufficient_ascent.tex](sections/sufficient_ascent.tex) |
| Explicit remaining classes | Section 2.6, p. 28 | [sufficient_progress.tex](sections/sufficient_progress.tex) |
| Full-endpoint continuation | Section 15, pp. 146–154 | [endpoint_progress.tex](sections/endpoint_progress.tex) |
| Current reassessment | Section 49, pp. 349–350 | [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Verification scope | Appendix G.2, p. 393 | [evidence.tex](sections/evidence.tex) |

## Proof and verification

The sufficient-set component has **8,960 primary exact controls** and
**972 separate independent review controls**, with **35 bindings**.
The preserved endpoint component has **8,648 primary controls** and
**500 separate review controls**, with **47 bindings**. Their combined
counts are **17,608 primary** and **1,472 independent review controls**.
Ordinary proofs establish uniform statements; repetitions of a checker
are not additional samples or proofs.

The source manifest preserves all **1,010** preceding source hashes and
adds the two components, giving **1,079 frozen sources**, pinned to
**dcfa08af6feeb24627ecd65fe17a7b12a8785b8a**. Each source is compared
with its committed blob and each compiled source URL is checked in the
PDF. All **1,426 prior labels**, **424 statement environments**, and
**403 proof environments** are preserved. Nine frozen fragments are
copied byte for byte.

The primary Monks definitions and theorem were checked on the actual
PDF pages 16, 22 and 23. The stated Inselmann transfer lemma and density
definition were read for their exact quantifiers; the full preprint
was not audited. No historical research-suite or Lean replay is claimed.
The historical 188 formal-artifact hashes, 11 receipts and 464 recorded
declarations retain their original scope.

Direct visual review covers all new chapter pages, **22–28 and 146–154**,
and selected changed/context pages. The exact viewed-page record is in
the report receipt. The full 479-page document is not claimed to have
been visually reinspected. Only the two inherited underfull paragraphs
remain as build warnings; there are no overfull boxes or unresolved
references.

## Build and source checks

Run from the repository root:

    bash research_report/build.sh
    python research_report/check_sources.py
    python tools/check_historical.py

The component checkers are separately reproducible:

    python research_directions/sufficient-set-mergers-2026-12-08/validate.py
    python research_directions/endpoint-height-selection-2026-12-08/validate.py

## Archived prior edition

The 461-page precision edition's records are preserved byte for byte:
[README](history/README-2026-12-08-precision.md),
[source manifest](history/source_manifest-2026-12-08-precision.json), and
[report validation](history/report_validation-2026-12-08-precision.json).
Earlier reports and all historical workflow records retain their dates
and original scope.
