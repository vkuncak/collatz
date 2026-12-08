# Collatz research report

Current edition: **8 December 2026 — changing-slack renewals and complete-proof obligations**, **418 pages**.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Resume from the exact checkpoint](../CONTINUATION.md).
- [Read the frozen changing-slack component](../research_directions/changing-slack-renewals-2026-12-08/README.md).
- [Inspect build, preservation, and verification](report_validation.json).

This edition integrates the published terminal-depth ledger and freshly
reconstructed changing-slack proofs. Actual mechanical tails with adjacent
slack levels have a residence bound that excludes a full formal family.
The exact source prehistory gives an injective dictionary even at early
selected endpoints, and a two-sided congruence formula supplies a precise
capacity target. **The prescribed-source count of expensive renewals
remains unproved.** A complete proof also needs the remaining endpoint,
crossing and universal-coverage implications.

## What changed

The source, original target N=2^L-1, shortcut clock, horizon, guards,
critical total and no-suffix central band retain their exact meanings.
Every carry estimate uses the original coefficient and incoming carry.
A guarded prefix does not itself assert a future central endpoint.

| Result | Proved conclusion | Limit |
|---|---|---|
| Terminal-depth ledger | Six terminal levels carry explicit unequal excess prices; all deeper levels are cheap. | Its prescribed-source weighted budget is not established. |
| Direct contradiction target | At most m/29 expensive blocks would contradict the necessary strict-loss carry bound throughout the nonbase progression. | The count is a sufficient hypothesis, not a proved source property. |
| Changing-slack residence | An actual mechanical valuation word confined to adjacent levels sigma and sigma+1 has at most 2k+1 visits, k=ceil(12(L+sigma+1)/19). | Arbitrary two-level words need not be mechanical. |
| Full switching-family exclusion | The full formal switching tail is longer than actual residence permits throughout L>=900. | The formal positive-barrier, real-band construction remains valid; source congruence is additional. |
| Deep-entry variation budget | Entries above a chosen depth consume a finite positive-variation budget. | Its stronger weighted refinement belongs to the subsequent component. |
| Exact prehistory and dictionary | The actual prehistory from N supplies sufficiently long past words at every selected endpoint; equal words cannot repeat in their combined strip. | Injectivity does not bound the size of the dictionary. |
| Two-sided word capacity | Past and future words impose exact ternary and dyadic residues, including terminal oddness. | A useful source-dependent cover and its weighted capacity remain to be proved. |
| Complete-proof contract | Exhaustive smaller-source certificates imply convergence by strong induction. A formal small-carry control shows that carry alone need not force coefficient crossing. | Universal certificate coverage and actual crossing remain open. |

The separate bounded-entry continuation is being developed in
`research_directions/bounded-entry-carry-2026-12-08/` on the same temporary
integration branch. It is not an input to this frozen PDF. Main is the
canonical home of completed work; the [branch registry](../research_directions/BRANCHES.md)
records ownership and the disposition of older tips.

## Reading route

| Topic | Compiled location | Source |
|---|---|---|
| Current summary | Section 1.1, p. 10 | [introduction.tex](sections/introduction.tex) |
| Retained contract | Section 8.1, p. 88 | [changing_slack_progress.tex](sections/changing_slack_progress.tex) |
| Terminal prices and direct contradiction | Sections 8.2–8.4, pp. 89–91; Theorems 8.1–8.3 and Corollaries 8.4–8.5 | [renewal_depth_budget.tex](sections/renewal_depth_budget.tex) |
| Mechanical residence and full formal family | Sections 8.5–8.6, pp. 91–93; Theorems 8.6–8.11 | [changing_slack_renewal.tex](sections/changing_slack_renewal.tex) |
| Deep-entry count | Section 8.7, pp. 93–94; Theorem 8.12 | [changing_slack_renewal.tex](sections/changing_slack_renewal.tex) |
| Actual prehistory and dictionary | Section 8.8, pp. 94–95; Theorems 8.13–8.16 | [changing_slack_arithmetic.tex](sections/changing_slack_arithmetic.tex) |
| Two-sided CRT and nested cylinders | Section 8.9, pp. 95–97; Theorems 8.17–8.19 | [changing_slack_arithmetic.tex](sections/changing_slack_arithmetic.tex) |
| Closure and small-carry control | Sections 8.10–8.11, pp. 97–98; Theorem 8.20 and Proposition 8.21 | [proof_completion_contract.tex](sections/proof_completion_contract.tex) |
| Next source and global obligations | Section 8.12, p. 98 | [changing_slack_progress.tex](sections/changing_slack_progress.tex) |
| Strategic reassessment | Section 42, beginning p. 293; retained contract p. 299 | [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Current evidence | Appendix G.2, p. 335 | [evidence.tex](sections/evidence.tex) |

## Reconstruction, proof and verification

The execution outage left an older workspace snapshot. Published work
through PR #34 was recovered from GitHub. The unpublished local commit
and its report were unavailable; the current component was reconstructed
and checked afresh. Lost receipts and failed earlier image reads are not
current verification. The [recovery record](../research_directions/changing-slack-renewals-2026-12-08/RECOVERY.md)
states the exact provenance.

The three reconstructed suites pass **147,643 exact finite assertions**:
51,811 renewal, 91,440 arithmetic, and 4,392 strategy controls. Ordinary
proofs establish uniform statements; finite checks test formulas and
examples. Internal readers other than each contribution's author reviewed
the proofs, checkers, receipts and report fragments. The already published
terminal-depth suite retains its 23,028-assertion receipt and was not
replayed in this reconstruction. Repeated runs are not counted again.

The report preserves **844** parent source hashes and adds 7 published
terminal-depth files and 25 reconstructed files, giving **876** frozen
sources and **346** cited paths. Every source link is pinned to research
commit **29954f07112df5041d64955940ec773968b32b8e** and checked in the actual
PDF. All **1,280** earlier labels, **355** statement blocks and **334** proof
environments are preserved. The **188** historical formal-artifact hashes
and **464** recorded declarations retain their previous scope.

All 11 new chapter pages, 88–98, and selected surrounding pages were
directly inspected as images: **24 pages in total**. All images come from
the final PDF below; no outage-era visual checks are carried forward.
The two inherited underfull paragraphs on pp. 31 and 73 are readable
within margins. There are no overfull boxes or unresolved references.
The complete 418-page report was not visually reinspected.

Three new mathematical transcriptions are byte-identical to their frozen
fragments. The terminal-depth transcription has two recorded typography
adjustments that put long fractions on display lines; the audit verifies
those exact replacements and every other byte. Frozen proofs and receipts
are unchanged. No historical suite, new Lean replay, external peer review
or nonbase full trajectory is claimed. The inherited Rhin source-access
limitation remains unchanged.

## Build and check

From the repository root:

    bash research_report/build.sh
    python research_report/check_sources.py
    python tools/check_historical.py
    python research_directions/changing-slack-renewals-2026-12-08/validate.py

The PDF SHA-256 is

    a47238ca4e4a4bd75c8f3495ad0e400eb9d7721d0013f54d25d15cdd914ade55

Build intermediates stay in the ignored build directory. The current
validation record separates fresh mathematical checks, preservation,
source-link checks and actual rendered-page inspection.

## Preserved previous edition and repository consolidation

The preceding **406-page** report remains at
[merged PR #34's main commit](https://github.com/vkuncak/collatz/blob/e731a87a42f0c29361c10958a13299b836807c8e/research_report/collatz_ordinal_report.pdf),
with SHA-256

    0a3f94c35ab6a7d30b536de4be51eec23d8f6c4204810419b669faf6aa3f4817

Its [README](history/README-2026-12-08-post-stopping.md),
[source manifest](history/source_manifest-2026-12-08-post-stopping.json)
and [validation record](history/report_validation-2026-12-08-post-stopping.json)
are archived byte for byte. Earlier editions remain in Git history and
the history directory; archived README links keep their original context.

The original [historical archive](../historical/README.md) still preserves
150 relocated files, 1,058,211 bytes and their receipt bindings. The retired
root research_overview/ and output/ directories have no current report
dependency. Separately, four planning notes found only on older branches
are [preserved with their original commit references](../historical/branch-plans-2026-12-08/README.md).
Their import manifest is separate from the original relocation ledger.

[REVIEW.md](REVIEW.md) and [dependency_review.md](dependency_review.md)
record this integration before preserved earlier entries.
