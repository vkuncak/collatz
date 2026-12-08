# Collatz research report

Current edition: **8 December 2026 — bounded-entry carry and the remaining source budget**, **430 pages**.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Resume from the exact checkpoint](../CONTINUATION.md).
- [Read the frozen bounded-entry component](../research_directions/bounded-entry-carry-2026-12-08/README.md).
- [Inspect build, preservation and verification](report_validation.json).

The new upper ledger prices deep renewal entries by downward slack
variation and retains their exact incoming carry. It leaves a fixed-depth
source obligation: **a weighted bound W_(<=7)<=512m would contradict the
retained nonbase strict-loss condition**. The sufficient unweighted count
is `196 B_(<=7)<=m`. **Neither source bound is proved.**

The accompanying formal family demonstrates why the current residence,
local-vocabulary and long-word-injectivity tests alone do not give that
count. The next positive task is to use the moving inverse-source
constraint, with complete word and terminal-oddness information retained.
Other endpoint bands, totals, source classes, actual crossing and universal
certificate coverage remain separate obligations.

## What changed

The prescribed source, original target N=2^L-1, shortcut clock, guards,
horizon, original coefficients, critical total and no-suffix central band
retain their meanings. Guards through q do not assert a guard at q+1 or
a future critical central endpoint.

| Result | Proved conclusion | Limit |
|---|---|---|
| Fixed-weight deep-entry bound | For D>=5, deep terminal weight is at most 79648 V/D, where V=U_q-S_p-d. At D=r, it is less than 2^(-38)m for nonbase parameters. | The shallow remainder is still source-dependent. |
| Exact-entry carry price | For D>=7, a sharper price per internal drop bounds actual carry excess. | This price is not a bound on the old fixed weights; D=5,6 fail for this formula. |
| Fixed-depth sufficient target | At D=7, W_(<=7)<=512m contradicts retained strict-loss failure for m>=2048785; every nonbase parameter exceeds that threshold. | The target is a sufficient source hypothesis, not an established count. |
| Local vocabulary and moving precision | Bounded entries have 64 internal words and, with the following guard, at most 448 complete words. They require inverse precision proportional to L. | Finite local vocabularies and zero high inverse bits do not by themselves bound occurrences. |
| Short-cluster grammar | After a complete guarded short block, later entries have slack at most six; the exact free-phase word envelope contains 297 words. | It is an envelope, not a source-realization theorem. The first block and unguarded last crossing have explicit exceptions. |
| Capacity scale | The specified full-strip ceiling-capacity calculation needs windows of order L to reach the m/29 target. | This is a restriction on that upper-bound expression, not a lower bound on actual occupancy or a barrier to finer arithmetic. |
| Marked formal family | Exponentially many formal completions preserve the real band, short residence and large charge. An exponential subfamily also has globally distinct specified long past words. | No actual source, integer endpoint or complete CRT/location realization is asserted. |
| Next bit-forcing target | A precise first-overweight implication would yield the 512m budget, reserving 100304 for the final block. | The implication is explicitly unproved and may be stronger than necessary. The two-entry refinement calculation gives no new charge bound. |

## Reading route

| Topic | Compiled location | Source |
|---|---|---|
| Current summary | Section 1.1, p. 10 | [introduction.tex](sections/introduction.tex) |
| Retained contract | Section 9.1, p. 99; chapter begins p. 98 | [bounded_entry_progress.tex](sections/bounded_entry_progress.tex) |
| Deep weights and exact-entry ledger | Sections 9.2–9.3, pp. 99–102; results 9.1–9.6 | [bounded_entry_arithmetic.tex](sections/bounded_entry_arithmetic.tex) |
| Local vocabulary and moving precision | Section 9.4, pp. 102–103; results 9.7–9.8 | [bounded_entry_arithmetic.tex](sections/bounded_entry_arithmetic.tex) |
| Short-cluster grammar | Section 9.5, p. 103; results 9.9–9.10 | [bounded_entry_dynamics.tex](sections/bounded_entry_dynamics.tex) |
| Full-strip capacity scale | Section 9.6, p. 104; Proposition 9.11 | [bounded_entry_dynamics.tex](sections/bounded_entry_dynamics.tex) |
| Full marked formal family | Section 9.7, pp. 104–106; results 9.12–9.13 | [bounded_entry_formal.tex](sections/bounded_entry_formal.tex) |
| Overlapping-window injectivity | Section 9.8, pp. 106–107; results 9.14–9.16 | [bounded_entry_formal.tex](sections/bounded_entry_formal.tex) |
| Next positive source implication | Section 9.9, pp. 107–108 | [bounded_entry_progress.tex](sections/bounded_entry_progress.tex) |
| Strategic reassessment | Section 43, beginning p. 303; retained contract p. 310 | [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Current evidence | Appendix G.2, p. 346 | [evidence.tex](sections/evidence.tex) |

The preceding changing-slack, terminal-depth and closure results remain
in Section 8. All earlier research stays in its original mathematical
scope and is preserved in the report and frozen component sources.

## Proof, review and verification

The new component passes **228,481 fresh exact assertions**: 140,273
arithmetic, 41,676 dynamics and 46,532 strategy. Complete ordinary proofs
establish uniform claims. Independent internal readers checked every
proof, checker, receipt and transcription; the three review receipts
contain 22 hash bindings. The next-source sufficient reduction has its
own internal mathematical review. Repeated runs are not counted again.

The component is freshly reconstructed from arguments preserved during
the outage. Missing unpublished file bytes and old receipt counts are not
reused. The earlier changing-slack reconstruction remains frozen with its
147,643 fresh assertions; the published terminal-depth receipt retains
its 23,028 assertions. Those older suites were not rerun for this report
integration. Only the actual base r=4 is materialized, over 200 guarded
cuts; no nonbase full trajectory or moving-height residue is evaluated.

All **876** parent report source hashes are preserved. The new 24-file
component gives **900** frozen sources and **356** cited paths, pinned to
**ce24e17e00c842717728ec060a246727d5655d84**. Each cited source is checked
against the committed snapshot and its actual PDF URL. All **1,321**
earlier labels, **376** statement blocks and **355** proof environments
are preserved byte for byte in their mathematical environments. The
**188** formal-artifact hashes and **464** recorded declarations retain
their historical scope.

All three new mathematical fragments are byte-identical to their frozen
sources. The complete new chapter, pp. 98–108, and selected surrounding
pages were directly inspected as final rendered images: **24 distinct
pages**. The two inherited underfull paragraphs on pp. 31 and 73 remain
readable within margins. There are no overfull boxes or unresolved
references. The complete 430-page PDF was not visually reinspected.
No historical suite, Lean replay or external peer review is claimed; the
inherited Rhin source-access limitation is unchanged.

## Build and check

From the repository root:

    bash research_report/build.sh
    python research_report/check_sources.py
    python tools/check_historical.py
    python research_directions/bounded-entry-carry-2026-12-08/validate.py

The PDF SHA-256 is

    d523b5aa6da9a2694d3765aea4df6c9f8f05c2e8e3790992368fb7954681218c

Build intermediates remain in the ignored build directory. The validation
record separates mathematical checks, preservation, source URLs and
actual rendered-page inspection.

## Preserved edition and repository consolidation

The preceding **418-page** report remains at
[its integration commit](https://github.com/vkuncak/collatz/blob/e5fdc6e6b1719fa95c56d07cd08390aa83325a0d/research_report/collatz_ordinal_report.pdf),
SHA-256

    a47238ca4e4a4bd75c8f3495ad0e400eb9d7721d0013f54d25d15cdd914ade55

Its [README](history/README-2026-12-08-changing-slack.md),
[source manifest](history/source_manifest-2026-12-08-changing-slack.json)
and [validation record](history/report_validation-2026-12-08-changing-slack.json)
are archived byte for byte. Earlier editions remain in Git history and
the history directory; archived links retain their original context.

Main is canonical. Both new research checkpoints and both report editions
are on the same PR #35 branch targeting main. The [branch registry](../research_directions/BRANCHES.md)
records ownership and historical tip disposition. Four unique branch-only
planning notes are [archived with original commit references](../historical/branch-plans-2026-12-08/README.md).
The earlier 150-file relocation ledger and receipt bindings remain intact;
root research_overview/ and output/ stay retired with no report dependency.

[REVIEW.md](REVIEW.md) and [dependency_review.md](dependency_review.md)
record this integration before preserved earlier entries.
