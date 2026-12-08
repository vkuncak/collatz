# Collatz research report

Current edition: **8 December 2026 — actual survivor constraints and the
missing source cover**, 367 pages.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Start or resume research](../CONTINUATION.md).
- [Read the frozen research component](../research_directions/source-cover-continuation-2026-12-08/README.md).
- [Inspect the build, preservation, and verification record](report_validation.json).

This edition preserves the established endpoint exclusions and adds a
complete chapter on the actual candidates that could evade them. It
proves exact cap-cover diagnostics, actual state-order rigidity, growth
of the union of primes at shallow shifted states, and quantitative escape
from fixed center dictionaries and moderately growing prime pools.
These results are necessary conditions for a survivor. An actual cover
meeting the sufficient score, or a contrary source-dependent upper bound
on occupation, prime support, or escape, remains unproved.

## How the band could contribute to a proof

The band is a controlled range of candidate endpoints in one residual
case. If the maximum over a family lies below the band's lower edge,
that family cannot contain a survivor in that case. The remaining task
is to prove that every actual candidate belongs to an excluded family,
or that the behavior required of any remaining candidate is impossible.
The aim is to force descent below the original starting value. After all
bands, totals, and input cases are covered, descent for every integer
greater than one would prove convergence by strong induction.

The report's introduction and Section 4.1 now explain this route. Defining
a band or excluding some families does not itself supply the required
coverage. The current results do not prove the Collatz conjecture.

## What changed mathematically

All results retain the certified progression `r=4+2^54 j`, original target
`N=2^L-1`, source `z=(3^(L+2)+13)/128`, sixteen-valuation prefix, horizon,
critical division total, guards, feasibility conditions, and no-suffix
central band. Put `m=n-16` and `d=floor(3m/4)`.

| Result | Proved consequence | Remaining limit |
| --- | --- | --- |
| Exact cover capacity | Maximum capped positions equal twice a path's maximum matching size, with `K_max >= max(0,d-E_0-E_1-1)`. | Capacity alone does not pay the restart charge. |
| Exact interrupted score | A linear dynamic program optimizes `108477K-1530000J-60000G`, with gaps, both start parities, and the mandatory final gap. Full-prefix partitions have an optimal greedy rule when feasible. | One locally invalid pair can prevent every full-prefix partition. Running the optimizer is not a uniform source-cover theorem. |
| Actual state order | The retained height budget forces every actual state comparison to agree with its multiplicative coefficient comparison. All guarded states are distinct; required coefficient turns become actual strict extrema of the selected shallow subsequence. | A substitute-source two-type family has linearly many turns, so no generic growing return alphabet or sublinear turn bound follows. |
| Shallow prime-support growth | The union of primes dividing selected `y_i+1` must have size `sigma_sh(r) > (3r-866)/32`; every nonbase parameter therefore needs at least `floor(r/16)` primes. | This counts a union, not every individual shifted state. No contrary source-specific support upper bound is supplied. |
| Simultaneous prime escape | For a fixed finite admissible center dictionary, a positive fraction of selected visits escape every center's allowed prime pool, even for adaptively chosen pools with `2^(16|S_m|)=o(m)`. An explicit finite inequality precedes the limit result. | Centers remain fixed; the assertion is along actual loss failures with growing `m`. The needed contradictory upper bound on escape, or lower bound on shifted coverage, remains open. |

The existing interrupted-envelope theorem still supplies the sufficient
exclusion condition

    108477K-1530000J-60000G >= 72682(m-1)+2950000.

Every local cumulative cap remains a hypothesis. The new algorithms and
arithmetic lower bounds do not, by themselves, enlarge the already
excluded actual-source domain. They identify specific estimates that
would do so.

## Reading route

| Read | Compiled location | Source |
| --- | --- | --- |
| Earlier growing-pair exclusion | Section 2 | [growing_switch_exclusion.tex](sections/growing_switch_exclusion.tex) |
| Cumulative and interrupted envelopes | Section 3 | [interrupted_envelopes.tex](sections/interrupted_envelopes.tex) |
| New contract and proof strategy | Section 4.1, p. 38 | [source_cover_progress.tex](sections/source_cover_progress.tex) |
| Actual order and selected extrema | Sections 4.2–4.4, pp. 39–42; Theorem 4.1 and Corollary 4.2 | [source_cover_dynamics.tex](sections/source_cover_dynamics.tex) |
| Capacity, partitions, and exact score | Sections 4.5–4.8, pp. 42–45; Theorems 4.5 and 4.7 | [source_cover_geometry.tex](sections/source_cover_geometry.tex) |
| Simultaneous prime escape | Theorem 4.11 and Corollary 4.12, pp. 47–48 | [source_cover_prime_escape.tex](sections/source_cover_prime_escape.tex) |
| Explicit union-support growth | Theorem 4.14, p. 49 | [source_cover_prime_escape.tex](sections/source_cover_prime_escape.tex) |
| Remaining source implication | Section 4.13, p. 50; reassessment Section 38, pp. 245–254 | [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Evidence for this edition | Appendix G.2, p. 286 | [evidence.tex](sections/evidence.tex) |

The foundations, classical literature, complex extensions, and earlier
certificate results retain their separate scopes. Current locations come
from the compiled labels in [report_validation.json](report_validation.json).

## Proof and verification status

The new component has ordinary proofs, independent internal assistant
reviews, and four exact finite suites totaling **1,294,252 assertions**.
Repeated validation is not counted again. The finite controls check
identities, algorithms, constants, and examples; the uniform conclusions
rest on the written proofs and their attributed external inputs.

The sharper arithmetic input is Beukers and Schlickewei's 1996
unit-equation theorem. Its statement was checked in the primary author
manuscript. Adjoining the coefficient pair increases the group rank by at
most one, giving the stated per-word bound. The inherited Rhin estimate
retains the earlier attribution and original-source access limitation.
No new Lean formalization or external peer review is claimed.

The manifest preserves **745** previous source hashes and adds **22**
frozen component files: **767** source hashes and **301** cited paths.
All repository source URLs are pinned to the corrected research milestone
`f68baec71232d8c1e0fa90145a479cb24575f6b8`. Logical historical names retain
their hashes; the source macro maps their links to the exact archived
paths at that snapshot. The **188** formal-artifact hashes and **464**
historically audited declarations remain separate recorded evidence.
Historical suites and Lean were not replayed in this continuation.

## Repository organization

The previous cleanup is preserved. Earlier root reports, plans,
checkpoints, cycle receipts, and replay drivers live under
[historical/](../historical/README.md): **150 files, 1,058,211 bytes**,
preserved byte for byte. The retired root `research_overview/` and
`output/` directories have no active report-build dependency.

The [relocation ledger](../historical/relocations.json) and
[integrity record](../historical/integrity_validation.json) preserve their
source bindings. The earlier [cleanup replay](../historical/replay_validation.json)
passed 31 cycle-12 test groups and three experiment jobs in an isolated
export. That replay belongs to the preceding cleanup, not this research
round. Frozen receipts are unchanged.

## Build and check

From the repository root:

```sh
bash research_report/build.sh
python research_report/check_sources.py
python tools/check_historical.py
python research_directions/source-cover-continuation-2026-12-08/validate.py
```

The build uses Tectonic when available, otherwise a complete TeX Live or
MiKTeX installation with `latexmk`. The current PDF stays in this directory;
intermediates stay in the ignored `build/` directory. Use the
[archive guide](../historical/README.md) for isolated historical replays.

## Previous editions and review

The preceding **352-page** interrupted-envelope edition is preserved at
[the corrected research milestone](https://github.com/vkuncak/collatz/blob/f68baec71232d8c1e0fa90145a479cb24575f6b8/research_report/collatz_ordinal_report.pdf).
Its PDF SHA-256 is

    2488e6ae528552e797f6cf57bb30b779196d2618f77beb0926992de33a6124a2

Its [README](history/README-2026-12-08-interrupted-envelopes.md),
[validation record](history/report_validation-2026-12-08-interrupted-envelopes.json),
and [manifest](history/source_manifest-2026-12-08-interrupted-envelopes.json)
are archived byte for byte. The 337-page, 321-page, and earlier editions
remain in Git history with their metadata under `history/`. Relative links
inside historical READMEs retain their original context.

[REVIEW.md](REVIEW.md) and [dependency_review.md](dependency_review.md)
record this integration before the preserved historical reviews. The
[earlier result-weight analysis](RESULT_WEIGHT_ANALYSIS.md) belongs to the
337-page edition. Read [AGENTS.md](../AGENTS.md) before extending a claim.
