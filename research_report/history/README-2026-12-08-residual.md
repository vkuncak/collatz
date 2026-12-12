# Collatz research report

Current edition: **8 December 2026 — uniform reductions inside the sufficient-set remainder**, **484 pages**.

## New comprehensive research guide

The [research guide](../guide/README.md) now supplies a self-contained
tutorial, literature survey, theorem-based synthesis and complete handoff,
including the results outside this PDF. Read its
[Markdown edition](../guide/collatz_research_guide.md) or
[typeset PDF](../guide/collatz_research_guide.pdf). Its catalogues preserve
the full source tree and original statement/proof text. The 484-page
report below remains unchanged.

## Consolidated sources after this PDF edition

PRs #42, #43, #44 and #45 are merged into main. The consolidated baseline is
`59b2ffe9185bb72d2fff44e9c85cc4d72f9f7ee2`, including all later recursive,
annulus-forward and sequence-existence work described below. See the
[branch map](../research_directions/BRANCHES.md).

The new [9 December comparative assessment](../research_directions/strategy-assessment-2026-12-09/README.md)
distinguishes what the report proves from the subsequent results and
ranks the continuation directions. Its detailed notes cover
[older endpoint routes](../research_directions/strategy-assessment-2026-12-09/REPORT_ROUTES.md),
[post-report coverage and center criteria](../research_directions/strategy-assessment-2026-12-09/POST_REPORT.md),
and [global induction and relative-density targets](../research_directions/strategy-assessment-2026-12-09/GLOBAL_AND_DENSITY.md).
It includes bounded early-clock nonfindings and conditional criteria,
not a new uniform merger theorem. The assessment is a separate
supplement; the PDF and its mathematical sources remain unchanged.

The PDF below remains the verified #42 edition. The later
[recursive construction and exact source-coverage theorem](../research_directions/recursive-sufficient-set-2026-12-08/README.md)
and [six forward-return progression calibrations](../research_directions/annulus-forward-mergers-2026-12-08/README.md)
are available in this same repository but are not yet incorporated into
the compiled document. The earlier provisional recursive note mentioned
in the PDF was subsequently developed into the separate full proof.
This reading-guide update does not claim a new PDF build or page review.

The subsequent [sequence-existence supplement](../research_directions/sequence-existence-literature-2026-12-08/README.md)
adds a primary-source literature review, complete fixed-word-pair arithmetic,
and normalized repeated-block/exit coordinates. It identifies ancestor
regular languages, exhaustive residue covers and guarded termination
certificates as concrete next methods. It is also outside this compiled
edition; its uniform coverage obligation remains open.

## Compiled edition

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Resume from the current checkpoint](../CONTINUATION.md).
- [Read the frozen residual component](../research_directions/sufficient-set-residuals-2026-12-08/README.md).
- [Read the preceding sufficient-set component](../research_directions/sufficient-set-mergers-2026-12-08/README.md).
- [Inspect build, preservation and verification](report_validation.json).

The main search is smaller-source mergers inside S={x>0:x=20 modulo 27}.
The inherited Monks theorem proves that every divergent positive orbit and
nontrivial positive cycle visits this set. A merger with a strictly smaller
member of the same set gives an induction step. **Universal smaller-S
merger coverage remains unproved.**

## New results and their limits

| Result | Proved conclusion | Remaining scope |
|---|---|---|
| Direct-ancestor depth barrier | For x=20 modulo 3^N, a direct smaller-S ancestor requires more than N−3 odd inversions, regardless of the even inversions. No fixed finite list of direct words covers S. | General two-arm mergers and growing word families remain possible. |
| Residual inverse family | A fixed 19-step inverse prefix followed by r>=9 odd inversions gives actual smaller-S ancestors under explicit valuation and unit tests. Each r-class meets every expanding depth h. | The sources are selected subclasses of 20 modulo 3^12. In particular, 20 modulo 3^13 fails this rule. |
| Descending exit refinements | Each of the 63 exits after h repetitions of 111100 has a descending same-set return after an imposed even run. | Exactly one binary refinement per exit is selected; the fraction tends to zero with h. No whole-exit cover is proved. |
| Remaining merger lengths | If the common checkpoint is at or after time 6h, the remaining two arm lengths have sum at least floor(h/3)+1. | Earlier mergers and variable-length rules are outside this obstruction. |
| Explicit common remainder | Sources 20 modulo 3^13 with prefix (111100)^h0000011 avoid the displayed rules and, for h>=15, remain above their original start through time 6h+7. | This is a finite-prefix statement, not nonconvergence or absence of a later merger. |

The earlier one-sixth family, endpoint mergers, relative long-ascent
analysis and conditional endpoint criteria retain their original scopes.
Generic endpoint-lattice optimization remains paused. In this compiled
edition, the late recursive-prefix idea is preserved only as a candidate
and is unused by its proofs. The later full proof is linked above and
keeps its own verification record.

## Reading route

| Topic | Compiled location | Source |
|---|---|---|
| Priority, new residual work, preserved endpoint criteria | Sections 1.1–1.3, pp. 11–12 | [introduction.tex](sections/introduction.tex) |
| Sufficient-set induction and preceding families | Section 2, pp. 22–28 | [sufficient_progress.tex](sections/sufficient_progress.tex) |
| Direct-depth barrier and inverse family | Section 3.1, pp. 29–30 | [residual_inverse.tex](sections/residual_inverse.tex) |
| Exit refinements and necessary arm lengths | Section 3.2, pp. 30–31 | [residual_exits.tex](sections/residual_exits.tex) |
| Common remainder and next obligation | Section 3.3, p. 32 | [sufficient_residual_progress.tex](sections/sufficient_residual_progress.tex) |
| Preserved endpoint continuation | Section 16, pp. 150–158 | [endpoint_progress.tex](sections/endpoint_progress.tex) |
| Current reassessment | Section 50, pp. 353–354 | [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Current verification scope | Appendix G.2, p. 397 | [evidence.tex](sections/evidence.tex) |

## Proof and verification

The 28-file residual component has **19,454 primary exact controls** and
**814 separate independent review controls**, with **31 review bindings**.
Ordinary proofs establish uniform claims. Checker reruns are not new
samples or additional proofs; reviews are internal assistant reviews.

The manifest preserves all **1,079** parent source hashes and adds 28 files,
giving **1,107 frozen sources** pinned to
**5cca3fd8ec9ff6c33f8fc05e6f0092652e52c146**. Each source is compared
with its committed blob; all **411 compiled source URLs** are checked in
the PDF. All **1,467 prior labels**, **439 statement environments** and
**418 proof environments** are preserved. Two fragment copies are
byte-identical; the inverse fragment moves its unchanged fixed word
into a display to remove an overfull line.

The Monks and Inselmann primary-source checks are inherited from the
preceding edition; this checkpoint claims no new external-paper audit.
No historical research-suite or Lean replay is asserted. The historical
188 formal-artifact hashes, 11 receipts and 464 recorded declarations
retain their original scope.

Direct image review covers all four new chapter pages, **29–32**, and
selected changed/context pages: **19 distinct pages** in total. The
exact page, image and PDF hash record is in the report receipt. The full
484-page report was not visually reinspected. Only two inherited
underfull paragraphs remain as build warnings; there are no overfull
boxes or unresolved references.

## Build and source checks

Run from the repository root:

    bash research_report/build.sh
    python research_report/check_sources.py
    python tools/check_historical.py
    python research_directions/sufficient-set-residuals-2026-12-08/validate.py

## Archived prior edition

The 479-page sufficient-set edition's records are preserved byte for byte:
[README](history/README-2026-12-08-sufficient-set.md),
[source manifest](history/source_manifest-2026-12-08-sufficient-set.json), and
[report validation](history/report_validation-2026-12-08-sufficient-set.json).
Earlier reports and historical workflow records retain their dates
and original scope.
