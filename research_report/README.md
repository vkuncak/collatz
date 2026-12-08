# Collatz research report

Current edition: **8 December 2026 — carry after the adaptive stop**, **406 pages**.

A newer [terminal-depth research checkpoint](../research_directions/renewal-depth-budget-2026-12-08/README.md)
is recorded separately with complete proofs and exact controls. It gives
six weighted terminal prices and a more permissive sufficient `m/29`
count for the retained nonbase contradiction; that count is unproved.
The PDF and its frozen manifest below still represent PR #33. The next
stacked report checkpoint will integrate the new work.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Resume from the exact checkpoint](../CONTINUATION.md).
- [Read the frozen post-stopping component](../research_directions/post-stopping-carry-2026-12-08/README.md).
- [Inspect build, preservation, and verification](report_validation.json).

This edition proves an actual residence bound that excludes the entire
previous delayed bounded ramp, extends the small-carry source certificate
past its original precision budget, and gives an explicit sufficient
bound on short renewal blocks. **The uniform upper bound through the
exposed cut, at most m/60, remains unproved.** The remaining obstruction
can change slack levels; excluding one long constant-slack tail does not
control all later carry.

## What changed

The prescribed source, original target N=2^L-1, actual sixteen-valuation
prefix, shortcut clock, horizon, guards, feasibility, critical total, and
no-suffix central band retain their meanings. Every carry estimate uses
the original coefficient and incoming carry. Full endpoint hypotheses
are used only where stated.

| Result | Proved conclusion | Limit |
|---|---|---|
| Actual constant-slack residence | A guarded interval at integer slack sigma has at most 2k+1 visits, where k=ceil(12(L+sigma)/19). Disjoint intervals at one level share a stronger aggregate dictionary bound. | The number of returns to each level is not bounded. |
| Full delayed-ramp exclusion | The earlier ramp's slack-one tail is longer than actual residence permits throughout its stated L>=3500 range. | The formal construction remains valid; changing-slack paths are not excluded. |
| Original-scale renewal ledger | Sharp block budgets telescope across all visits p,...,q, including the last truncated block. | Later source entries must still be controlled. |
| Short-block certificate | If B_4 counts blocks of at most four visits, 40B_4<=m implies the desired carry bound, with a strict margin for m>=24. A smaller count B_* discounts large undershoots. | Neither count bound is proved for the prescribed source. |
| Enlarged source precision | For 0<=h<=ell, R=floor(31h/53)+1 additional bits preserve total carry below (8/9)2^(-h), and all completed guards follow. | A new checkpoint is completed only if the crossing overshoot is at most R. Bits are not steps. |
| Exact-credit refinement | An exact remaining-carry budget determines a safe next precision. At the base source, the maximal-budget policy adds 66 checkpoints while keeping carry below 2^(-37). | The finite certificate then halts. Uniform success through the cut is unproved. |
| Later scalar source inequalities | After the first adaptive stop, the inherited scalar Yu bound and parity-run bounds beginning after that stop are automatic under the retained guards. | This does not rule out stronger joint source arithmetic or runs crossing the stop. |

The existing necessary carry lower bound has leading coefficient
0.01927944...m; the sufficient upper target is 0.01666666...m.
The new short-block certificate would cross that gap if its source-count
premise were proved. The level-one residence carry bound alone has
leading coefficient about 0.072007m and is still insufficient.

## Reading route

| Topic | Compiled location | Source |
|---|---|---|
| Current summary | Section 1.1, p. 9 | [introduction.tex](sections/introduction.tex) |
| Original early and adaptive bounds | Section 6, pp. 65–75 | [source_upper_progress.tex](sections/source_upper_progress.tex) |
| Retained contract and target | Section 7.1, pp. 75–76 | [post_stopping_progress.tex](sections/post_stopping_progress.tex) |
| Actual residence and full-ramp exclusion | Sections 7.2–7.3, pp. 76–79; Theorem 7.1 and Corollary 7.4 | [post_stopping_arithmetic.tex](sections/post_stopping_arithmetic.tex) |
| Renewal ledger and short-block certificate | Section 7.4, pp. 79–81; Theorems 7.6–7.8 | [post_stopping_renewal.tex](sections/post_stopping_renewal.tex) |
| Later scalar inequalities | Section 7.5, pp. 81–82; Proposition 7.9 | [post_stopping_renewal.tex](sections/post_stopping_renewal.tex) |
| Enlarged precision and exact-credit algorithm | Sections 7.6–7.7, pp. 82–86; Lemma 7.10 and Theorem 7.11 | [post_stopping_precision.tex](sections/post_stopping_precision.tex) |
| Next source upper-bound task | Section 7.8, p. 86 | [post_stopping_progress.tex](sections/post_stopping_progress.tex) |
| Strategic reassessment | Section 41, beginning p. 281; updated discussion p. 282 | [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Current evidence | Appendix G.2, pp. 323–324 | [evidence.tex](sections/evidence.tex) |

Earlier endpoint exclusions and actual survivor constraints remain in
Sections 2–6. A complete central-band contradiction would still leave
other bands and totals, the broader crossing problem, and universal
certificate coverage.

## Proof, review, and verification

The three new suites pass **275,437 exact finite assertions**: **182,784**
renewal controls, **1,432** precision controls, and **91,221** residence
controls. Repeated executions are not counted again. Ordinary proofs
establish uniform statements; finite controls test formulas, algorithms,
and examples. Internal readers other than each contribution's author
reviewed all three main proofs, including the last truncated block,
terminal oddness, zero initial-window length, and strict index boundaries.

The report preserves all **821** parent research-source hashes and adds
**23** component files, for **844** frozen sources and **334** cited paths.
All source links are pinned to research milestone
**8826071c3d17f71c6be43c95e93ef6149323ce03** and checked in the actual PDF.
All **1,229** earlier labels, **344** statement blocks, and **323** proof
environments are preserved. The **188** historical formal-artifact hashes
and **464** recorded declarations retain their previous scope.

All 12 new chapter pages, 75–86, and selected surrounding pages were
directly inspected as images: **26 pages in total**. After a one-word
navigation correction, all 26 pages were rendered again; 25 images were
byte-identical to the reviewed versions, and the changed page 82 was
reopened by the lead and two reviewers. The two inherited underfull
paragraphs, on pp. 29 and 71, are readable within margins. There are no
overfull boxes or unresolved references. The complete 406-page report
was not visually reinspected.

No historical research suite, new Lean proof, external peer review, or
nonbase full trajectory is claimed. Nonbase controls use fixed finite
modular budgets; the enormous moving source residue was not evaluated.
The inherited Rhin source-access limitation is unchanged. The report's
renewal transcription omits the directional word "below" because the
residence result now precedes it; frozen research and receipts are unchanged.

## Build and check

From the repository root:

    bash research_report/build.sh
    python research_report/check_sources.py
    python tools/check_historical.py
    python research_directions/post-stopping-carry-2026-12-08/validate.py

The current PDF stays here; build intermediates stay in the ignored build
directory. Its SHA-256 is

    0a3f94c35ab6a7d30b536de4be51eec23d8f6c4204810419b669faf6aa3f4817

## Preserved previous edition and repository cleanup

The preceding **394-page** report remains at
[the merged parent commit](https://github.com/vkuncak/collatz/blob/4a8096f4d986e6d04879616b3adec24a1005d384/research_report/collatz_ordinal_report.pdf),
with SHA-256

    cfe48108a7a747ead2b0b1bb9695626020680d41f09dd9b995a806f99d09b2f6

Its [README](history/README-2026-12-08-source-upper.md),
[source manifest](history/source_manifest-2026-12-08-source-upper.json),
and [validation record](history/report_validation-2026-12-08-source-upper.json)
are archived byte for byte. Earlier editions remain in Git history and
the history directory; archived README links retain their original context.

The earlier cleanup remains intact: [historical/](../historical/README.md)
preserves 150 relocated files, 1,058,211 bytes, and their original receipts.
The retired root research_overview/ and output/ directories have no current
report dependency. No historical receipt was overwritten.

[REVIEW.md](REVIEW.md) and [dependency_review.md](dependency_review.md)
record this integration before preserved earlier entries.
