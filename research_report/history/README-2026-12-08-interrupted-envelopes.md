# Collatz research report

Current edition: **8 December 2026 — interrupted envelopes and stronger
survivor conditions**, 352 pages.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Start or resume research](../CONTINUATION.md).
- [Read the frozen research component](../research_directions/switch-defect-continuation-2026-12-08/README.md).
- [Inspect the build, preservation, and verification record](report_validation.json).

This edition extends the opening endpoint-exclusion results from initial
pair words to **arbitrary valuations under cumulative bounds**, including
delayed intervals and repeated restarts. It also strengthens the necessary
occupation and coefficient sign-change conditions for a surviving actual
candidate. The next proof obligation is to show that the prescribed source
has a qualifying cover, or to exclude the candidates outside these proved
families by another sufficient condition. Full actual-word coverage and
uniform coefficient crossing remain open.

## What changed mathematically

All results retain the certified progression, original Mersenne descent
target, sixteen-valuation prefix, critical division total, original-target
guards, and declared no-suffix central band. Put `m=n-16`.

| Result | Proved consequence | Remaining limit |
| --- | --- | --- |
| Initial cumulative envelopes | Every compatible completion is below the band once `q >= ceil((36341(m-1)+2270000)/108477)` pairs of positions obey the cap at **every prefix**, with any allowed source-sized offset. At offset zero, the preceding smaller pair threshold already excludes this larger family. | The actual source is not proved to retain such a cap. A bound only at the last position is insufficient. |
| Interrupted or delayed envelopes | For `J` disjoint even capped intervals, `K` capped positions, and `G` nonempty complementary intervals, `108477K >= 72682(m-1)+1530000J+60000G+2950000` excludes every compatible completion. | Every local prefix cap is a hypothesis; a formal maximum does not establish actual membership. |
| A linear restart budget | For `m>=3049`, partition the first `K=2 floor(3m/8)` positions into at most `floor(m/200)` adjacent positive even blocks. If each block obeys its cap, exclusion follows by the existing cut. This covers all nonbase certified parameter sizes. | An actual partition theorem is still missing. |
| Stronger occupation and returns | A weighted shallow-occupation inequality improves the all-four-bit sufficient cutoff from 1098 to 835. A length-sensitive affine separation bound gives a necessary sign-change count over the full return sequence. | No contradictory prescribed-source upper bound is proved. |
| Scattered-slot limitation | A formal real-band family has more scattered switch slots than the old initial-block threshold permits at the start. | This refutes transferring that particular threshold to a scattered count; it does not rule out every larger count-only criterion or assert actual-source compatibility. |

The initial-envelope formal asymptotic boundary remains `q=m/3`. For each
specified sublinear bound on the number of restarted intervals, the
interrupted-envelope boundary is `K=2m/3` capped positions. The lower-side
constructions are formal near-completions. They do not establish endpoint
integrality, the prescribed-source congruence, or an optimal actual-source
threshold. There is no common eventual cutoff over all unspecified
little-o restart schedules.

## Reading route

The title, abstract, introduction, technical chapters, late reassessment,
and next-step sections now reflect these results and their remaining
coverage obligation.

| Read | Compiled location | Source |
| --- | --- | --- |
| Earlier uniform growing-pair exclusion | Section 2, pp. 14–24; effective threshold Theorem 2.3, p. 17 | [growing_switch_exclusion.tex](sections/growing_switch_exclusion.tex) |
| Cumulative and interrupted envelopes | Section 3, pp. 25–37; initial envelope Theorem 3.3, p. 27 | [interrupted_envelopes.tex](sections/interrupted_envelopes.tex) |
| Interrupted exclusion and restart budget | Theorem 3.6 and Corollary 3.7, p. 30 | [interrupted_envelopes.tex](sections/interrupted_envelopes.tex) |
| Weighted occupation and full-return sign changes | Theorems 3.9 and 3.12, pp. 32 and 34 | [interrupted_envelopes.tex](sections/interrupted_envelopes.tex) |
| Scattered-slot limitation | Proposition 3.13, p. 35 | [interrupted_envelopes.tex](sections/interrupted_envelopes.tex) |
| Current remaining-proof decision | Section 37, pp. 232–240; remaining contract Section 37.6, p. 236 | [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Evidence for this edition and the cleanup | Appendix G.2, p. 272 | [evidence.tex](sections/evidence.tex) |

The foundations, classical literature, complex extensions, and earlier
certificate results keep their separate scopes. Current theorem locations
come from the compiled labels recorded in
[report_validation.json](report_validation.json); page numbers from older
editions should not be reused.

## Proof and verification status

The new component contains ordinary proofs, independent internal assistant
reviews, and four finite exact-check suites totaling **56,877 assertions**.
The independent interrupted-envelope rerun is recorded separately and is
not counted a second time. Finite checks support the formulas and controls;
the uniform claims depend on the written proofs.

The manifest preserves all **724** earlier source hashes and adds the
**21** new component files, for **745** frozen sources and **290** cited
paths. All report source URLs are pinned to research milestone
`31df963f17187c7166ee943d14595ade008cd7dc`, which still has the original
root layout. Local checks resolve moved files through the relocation
ledger without changing their logical source names or hashes.

The **188** historical formal-artifact hashes and recorded **464** audited
declarations remain separate evidence. This round does not claim a new
Lean proof, a Lean rebuild, or external peer review. Uniform crossing,
descent throughout the residual family, and universal reduction coverage
remain unproved.

## Repository cleanup and historical evidence

Earlier root reports, plans, checkpoints, cycle receipts, and replay
drivers now live under [historical/](../historical/README.md): **150 files,
1,058,211 bytes**, preserved byte for byte. Neither the old
`research_overview/` generator nor `output/` PDF directory is required by
this report; both are archived with their one-page source note.

The [relocation ledger](../historical/relocations.json) and
[integrity record](../historical/integrity_validation.json) preserve source
bindings. A separate [cleanup replay record](../historical/replay_validation.json)
records a fresh cycle-12 Python replay in an isolated export: 31 test groups
and three experiment jobs passed. It checked the 188 formal artifacts by
hash and did not rebuild Lean. Other historical suites were not replayed.
The frozen receipts were not overwritten.

## Build and check

From the repository root:

```sh
bash research_report/build.sh
python research_report/check_sources.py
python tools/check_historical.py
python research_directions/switch-defect-continuation-2026-12-08/validate.py
```

The build uses Tectonic when available, otherwise a complete TeX Live or
MiKTeX installation with `latexmk`. The PDF is copied to this directory;
intermediates remain in the ignored `build/` directory. Historical replay
instructions are in the [archive index](../historical/README.md); do not
run the archived drivers directly from their new locations.

## Previous editions and review

The preceding **337-page** growing-switch edition is preserved at
[the research milestone](https://github.com/vkuncak/collatz/blob/31df963f17187c7166ee943d14595ade008cd7dc/research_report/collatz_ordinal_report.pdf).
Its PDF SHA-256 is

    def0ee8f34e0d6f1dc7b18a0790d6babf7243063c32e20130a1abc3192724792

Its [README](history/README-2026-12-08-growing-switch.md),
[validation record](history/report_validation-2026-12-08-growing-switch.json),
and [manifest](history/source_manifest-2026-12-08-growing-switch.json)
are archived byte for byte. The earlier 321-page and 305-page editions
remain in Git history with their metadata under `history/`. Relative links
inside historical README files retain their original context.

[REVIEW.md](REVIEW.md) and [dependency_review.md](dependency_review.md)
give the current review followed by historical rounds. The
[earlier result-weight analysis](RESULT_WEIGHT_ANALYSIS.md) belongs to the
337-page edition; the [related-work note](RELATED_WORK_NOTES.md) retains
the literature mapping. Read [AGENTS.md](../AGENTS.md) before extending a
claim.
