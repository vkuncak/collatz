# Collatz research report

Current edition: **8 December 2026 — actual carry upper bounds**, **394 pages**.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Resume from the exact checkpoint](../CONTINUATION.md).
- [Read the frozen upper-bound component](../research_directions/source-carry-upper-bound-2026-12-08/README.md).
- [Inspect build, preservation, and verification](report_validation.json).

This edition proves exponentially small **total carry** over the actual
source's growing initial window and a separate small budget through an
adaptive stopping prefix. It makes the remaining full-window gap explicit
and gives a conditional upper certificate from adjacent source cofactors.
**The uniform upper bound through the exposed cut, at most m/60, remains
unproved.** No unrestricted central-band exclusion or new actual nonbase
descent is claimed.

## What changed

The source progression, original target N=2^L-1, actual sixteen-valuation
prefix, shortcut clock, horizon, guards, feasibility, critical total, and
no-suffix central band retain their previous meanings. Full endpoint
hypotheses are used only where stated.

| Result | Proved conclusion | Limit |
|---|---|---|
| Actual early carry | For every certified J, the whole carry is at most \(2^{L+A_r-J}3^{-(L+19)}(1-(2/3)^J)\), exponentially small in L. | The window has size Theta(r/log r)=o(m). |
| Integer certificate | At the first nonbase parameter, 259,555,656,054,285 further odd steps are certified without constructing the source. | The enormous absolute count remains a vanishing fraction of the horizon. |
| Adaptive stopped carry | Before the cumulative valuation first exceeds U_p, all guards follow and the entire carry is less than \(2^{-H}\). | The stopping prefix ends before the exposed cut. |
| Exact source decoder | A finite residue determines the completed budget-limited prefix, terminal oddness, and its carry; the next exact valuation may remain unknown. | Fixed residue counts are not moving-horizon bounds for one parameter. |
| Full-cut transfer | The initial estimate plus remaining guards gives leading upper coefficient 0.181705m. | This exceeds the sufficient target m/60. |
| Full endpoint upper bound | A full actual central-band survivor satisfies \(\Delta e<(36341/225000)(m-1)-7183/540\). | Its leading coefficient 0.16151555... also exceeds the target; full endpoint hypotheses are essential. |
| Adjacent-cofactor certificate | A unit-equation count gives an explicit full-cut upper bound from group/coset coverage of two neighboring cofactors. | The required prescribed-source coverage is unproved. |

The existing loss-failure lower bound has leading coefficient
0.01927944...m. The sufficient upper target is 0.01666666...m.
The report compares these constants without treating any partial bound
as a completed contradiction.

## Reading route

| Topic | Compiled location | Source |
|---|---|---|
| Current summary | Section 1.1, p. 9 | [introduction.tex](sections/introduction.tex) |
| Contract and actual early carry | Sections 6.1–6.2, pp. 65–68; Theorem 6.2, p. 66 | [source_upper_dynamics.tex](sections/source_upper_dynamics.tex) |
| Adaptive stop and exact precision | Sections 6.3–6.4, pp. 68–71 | [source_upper_precision.tex](sections/source_upper_precision.tex) |
| Full-cut and full-endpoint bounds | Section 6.5, pp. 71–72; Proposition 6.9, p. 71 | [source_upper_transfer.tex](sections/source_upper_transfer.tex) |
| Adjacent-cofactor upper certificate | Section 6.6, pp. 72–75; Theorems 6.10–6.11 and Corollary 6.12 | [source_upper_arithmetic.tex](sections/source_upper_arithmetic.tex) |
| Remaining upper-bound task | Section 6.7, p. 75 | [source_upper_progress.tex](sections/source_upper_progress.tex) |
| Strategic reassessment | Section 40, beginning p. 270; updated discussion p. 271 | [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Current evidence | Appendix G.2, p. 312 | [evidence.tex](sections/evidence.tex) |

Earlier endpoint exclusions, actual survivor constraints, and source-carry
limitations remain in Sections 2–5. A complete central-band contradiction
would still leave other bands and totals, the broader crossing problem,
and universal certificate coverage.

## Proof, review, and verification

The four new suites pass **274,985 exact assertions**: 83,780 dynamics,
840 precision, 189,901 cofactor-arithmetic, and 464 transfer controls.
A separate independent decoder review records **1,143 assertions**; those
are not added to the four-suite total. Repeated executions are not counted
again. The ordinary proofs establish the uniform claims. Finite controls
exercise formulas, algorithms, and examples; they do not prove the inherited
Yu, rotation, or Beukers–Schlickewei estimates.

The report preserves all **796** parent research-source hashes and adds
**25** component files, for **821** frozen sources and **321** cited paths.
All links are pinned to research milestone
**6b38fefe879e7e1cb4dbc23ab01ac1c27df682e8** and checked in the actual PDF.
All **1,174** earlier labels, **331** statement blocks, and **310** proof
environments are preserved. The **188** historical formal-artifact hashes
and **464** recorded declarations retain their previous scope.

Every new chapter page, 65–75, was directly inspected as an image, together
with selected changed surrounding pages: **24 pages in total**. The two
underfull paragraphs, on pp. 29 and 71, are readable within margins.
There are no overfull boxes or unresolved references. The complete
394-page report was not visually reinspected. Internal assistant reviews,
source integrity, typesetting, and finite controls have separate records.

No historical research suite, new Lean proof, external peer review, or
nonbase full trajectory is claimed. Finite nonbase modular prefixes were
tested. The inherited Rhin source-access limitation is unchanged.

## Build and check

From the repository root:

    bash research_report/build.sh
    python research_report/check_sources.py
    python tools/check_historical.py
    python research_directions/source-carry-upper-bound-2026-12-08/validate.py

The current PDF stays here; build intermediates stay in the ignored build
directory. Its SHA-256 is

    cfe48108a7a747ead2b0b1bb9695626020680d41f09dd9b995a806f99d09b2f6

## Preserved previous edition and repository cleanup

The preceding **380-page** report remains at
[the merged parent commit](https://github.com/vkuncak/collatz/blob/d0f5c28f4d1c4d38492347faa4603fc5eb983255/research_report/collatz_ordinal_report.pdf),
with SHA-256

    2f0c316fa6c2759ae43d71b50dd4a9fb4ac0c2858df93e3c565f4abe89e91818

Its [README](history/README-2026-12-08-source-occupation.md),
[source manifest](history/source_manifest-2026-12-08-source-occupation.json),
and [validation record](history/report_validation-2026-12-08-source-occupation.json)
are archived byte for byte. Earlier editions remain in Git history and
the history directory; archived README links retain their original context.

The earlier cleanup remains intact: [historical/](../historical/README.md)
preserves 150 relocated files, 1,058,211 bytes, and their original receipts.
The retired root research_overview/ and output/ directories have no current
report dependency. No historical receipt was overwritten.

[REVIEW.md](REVIEW.md) and [dependency_review.md](dependency_review.md)
record this integration before preserved earlier entries.
