# Collatz research report

Current version: **8 December 2026 — uniform growing-switch exclusion and revised proof priorities**, 337 pages.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Read the consequence and editorial analysis](RESULT_WEIGHT_ANALYSIS.md).
- [Start or resume research](../CONTINUATION.md).
- [Build, preservation, and verification record](report_validation.json).

The principal new result of this edition is a **uniform endpoint exclusion
for a growing initial-pair family**, covering every switch pattern and
every compatible remaining completion. The report now presents it in an
opening technical part, before the longer development of its foundations.
The full actual-word coverage problem and uniform coefficient crossing
remain open.

## What changed mathematically

Retain the certified parameter progression, original Mersenne target,
sixteen-valuation prefix, critical division total, and declared central
band. Put `m=n-16`. The attained maximum over all continuations with
`q` initial `(1,2)/(2,1)` pair slots lies below the band when

    q >= ceil((36341(m-1)+1545000)/108477).

The statement assumes at least one remaining valuation. Every compatible
suffix is included. For all nonbase progression members, the required
positions fit before the existing cut. The formal endpoint threshold is
asymptotically exactly one third of `m` pair slots; this sharpness is
about formal maxima and near-completions, not the optimal threshold for
actual trajectories.

This completes the proposed growing-family milestone. Deterministic
endpoint optimization has a proved role alongside prescribed-source
arithmetic: once an entire formal class is excluded, no further source
filter is needed for that class. The next task is to cover the earlier
exits or add source restrictions where formal candidates remain.

Supporting results have distinct roles:

| Result | Consequence | Limit |
| --- | --- | --- |
| Actual switch-description bound | Long actual pair prefixes require growing run complexity. | Arbitrarily growing complexity is still permitted. |
| Shallow occupation and signed returns | A critical central-band survivor must make linearly many short returns and coefficient-direction changes. | A contradictory prescribed-source upper bound is not proved. |
| Generic occupation counterfamily | Other actual sources at the same targets can have many distinct near-target visits escaping every fixed phase dictionary. | It changes the source and does not refute the residual-source objective. |
| Exact finite switch cylinders | Every fixed pattern occurs on one parameter cylinder. | Fixed-length densities cannot be inserted at a parameter-dependent length. |

The base calibration separates eligible integer endpoints (123 slots),
the real band (124), and the conservative uniform threshold (125). The
actual base trajectory's earlier barrier failure is a separate result.

## How the writing now reflects the result

The subtitle and abstract lead with the uniform exclusion. The
introduction explains its quantifiers, significance, and dependency route.
The new opening Part I gives the exact contract and proofs. The late
reassessment preserves its original review provenance while replacing its
former proposed milestone with the remaining coverage decision.

| Reading route | Source | Purpose |
| --- | --- | --- |
| Current endpoint result | [growing_switch_exclusion.tex](sections/growing_switch_exclusion.tex) | Attained maximum, explicit threshold, cut comparison, formal one-third sharpness, supporting constraints, and exact scope. |
| Foundations and earlier results | [introduction.tex](sections/introduction.tex) | Entry points into affine source arithmetic, guards, certificates, and actual-parity reductions. |
| Current proof decision | [critical_reassessment.tex](sections/critical_reassessment.tex) | Consequences of the theorem, earlier-exit coverage, further family optimization, and prescribed-source alternatives. |
| Staged targets and their status | [limits_next_steps.tex](sections/limits_next_steps.tex) | Broad crossing budget, historical staged plan, completed structured milestone, and remaining extensions. |
| Literature and analytic context | [classical_connections.tex](sections/classical_connections.tex), [complex_extensions.tex](sections/complex_extensions.tex) | The previously integrated classical and complex material retains its separate scope. |

The current-result chapter is **Section 2, pp. 13–23**. The effective
exclusion is **Theorem 2.3, p. 16**, and the formal one-third threshold is
**Theorem 2.7, pp. 18–19**. The revised assessment is **Section 36,
pp. 217–225**, with the remaining contract in **Section 36.6, p. 221**.
The full compiled location record is in
[report_validation.json](report_validation.json). Earlier page numbers
should not be used for this edition.

## Proof status and preserved sources

The new material integrates the frozen
[source-contract checkpoint](../research_directions/source-contract-tests-2026-12-08/README.md)
and [occupation/switch extension](../research_directions/occupation-and-switch-extensions-2026-12-08/README.md).
Their ordinary mathematical proofs, internal reviews, and exact finite
receipts remain unchanged. The research checkpoint records 315,505 exact
assertions across the three extension drivers; the report revision checks
their integrity without presenting that historical run as a new replay.

All 694 previously frozen research-source hashes are retained; 30
additional source files bring the manifest to 724. Report links are pinned
to research commit `bc8728fa9da6aaa1f3cf5c06b529cbb06332566f`.
The formal-artifact integrity check remains separate from a Lean replay.
The new theorem is not claimed to have been formalized in Lean or
externally peer reviewed.

Uniform crossing, descent throughout the residual family, and universal
reduction coverage remain separate unproved targets. Earlier exits, other
bands, lower totals, and other residual parameters need their own
coverage. Suffix coverage is already complete within the new excluded
family.

## Build

From the repository root:

    bash research_report/build.sh
    python research_report/check_sources.py

The build uses Tectonic when available, otherwise a complete TeX Live or
MiKTeX installation with `latexmk`. The compiled PDF is copied to this
directory; intermediates remain in the ignored `build/` directory.
The validation record identifies the compiler, actual build command,
source preservation, reference checks, and pages visually inspected.

## Previous editions and review

The preceding 321-page edition is preserved at
[the research checkpoint](https://github.com/vkuncak/collatz/blob/bc8728fa9da6aaa1f3cf5c06b529cbb06332566f/research_report/collatz_ordinal_report.pdf).
Its PDF SHA-256 is

    da7a270b4d02eada62d45f517a982c1e77ee6931f6a78ba73f298c6051117605

Its [README](history/README-2026-12-08-reassessment.md),
[validation record](history/report_validation-2026-12-08-reassessment.json),
and [source manifest](history/source_manifest-2026-12-08-reassessment.json)
are archived byte-for-byte. Relative links inside the archived README
retain their original historical context.

The 305-page edition is also preserved in Git history, with its
[README](history/README-2026-12-07.md) and
[validation record](history/report_validation-2026-12-07.json) already
archived. The original
[assessment records](../research_directions/report-reassessment-2026-12-08/README.md)
remain unchanged.

[REVIEW.md](REVIEW.md) and [dependency_review.md](dependency_review.md)
record the current review followed by earlier rounds. The
[related-work note](RELATED_WORK_NOTES.md) retains the literature mapping.
Read [AGENTS.md](../AGENTS.md) before extending a claim.
