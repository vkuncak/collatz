# Collatz research report

Current edition: **8 December 2026 — source carry, delayed entry, and
multiplicative coverage**, **380 pages**.

- [Read the report PDF](collatz_ordinal_report.pdf).
- [Resume from the exact checkpoint](../CONTINUATION.md).
- [Read the frozen research component](../research_directions/source-occupation-2026-12-08/README.md).
- [Inspect build, preservation, and verification](report_validation.json).

This edition integrates the parallel source-arithmetic, cover, and occupation
work. It proves a growing actual initial restriction and a bounded formal
construction explaining why delayed entry remains possible in the relaxed
problem. An exact normalized source carry identifies a quantitative bound that
would yield the next contradiction. The arithmetic route extends to intrinsic
rank and partial coverage by arbitrary cosets. **The needed source carry or
coverage estimate, unrestricted central-band exclusion, and Collatz conjecture
remain open.**

## What changed

All conclusions retain the prescribed progression `r=4+2^54j`, source
`z=(3^(L+2)+13)/128`, original target `N=2^L-1`, actual sixteen-valuation
prefix, horizon, critical total, feasibility, original-target guards, and
no-suffix central band. Necessary loss-failure conditions do not assert that
an exposed prefix's actual future reaches that critical endpoint.

| Result | Proved conclusion | Limit |
|---|---|---|
| Actual early window | An integer certificate gives `floor((3r-12)/(112+2 bit_length(r)))` further odd steps with slack at least four. At the first nonbase parameter this is 243,437,817,695,702. | The sharper window is `Theta(r/log r)=o(m)`, so it does not contradict required linear occupation. |
| Immediate profile excluded | The old immediate slack-one profile cannot be actual for any certified parameter. | This does not exclude delayed shallow entry. |
| Bounded delayed ramp | For `L>=3500`, any feasible prefix of up to `floor(L/6)` additional positions has a formal continuation with later valuations 1,2,3, a real central-band endpoint, and failure of the optimal published cap score. | Actualness is preserved only through the protected prefix; the complete source congruence is absent afterward. |
| Exact carry target | With `e_i=2^L C_i/3^(L+i+2)`, one has `e_(i+1)-e_i=1/(3 Gamma_i)`. Loss failure forces `e_(q+1)-e_(p+1)>(34703m-12194703)/1800000`. | The source upper bound `e_(q+1)-e_(p+1)<=m/60`, sufficient for exclusion at `m>=2593`, remains unproved. |
| Potential obstruction | The formal ramp defeats a specified class of potentials with small phase oscillation and a fixed sublinear normalized-carry term. | The obstruction does not apply to methods that retain additional source arithmetic and reject the ramp. |
| Intrinsic rank and cosets | The rank of the selected `Y+1` group satisfies the earlier prime-support lower bound. A finite inequality gives escape from arbitrary cosets within `K_m^2 2^(16rho_m)=o(m)`. | A contrary source coverage lower bound is missing; at center one, coverage above seven eighths would suffice eventually. |

The recovered source-isometry and long-window deductions now have complete
proofs. They retain the extra terminal-odd bit and distinguish fixed-word
cylinders from a parameter-dependent horizon. A short source formula does
not imply low rank or low long-word complexity.

## How this could contribute to a proof

The band describes possible endpoints in one residual case. A family whose
maximum lies below the band's lower edge cannot contain a survivor in that
case. The remaining task is to show that the actual source either belongs to
an excluded family or would require incompatible behavior.

The new carry estimate is one precise route: prove its proposed upper bound,
combine it with the proved necessary lower bound, and apply the existing
strict-loss transfer. That would exclude this critical central band. Other
bands, lower totals, residual parameters, and the broader crossing/coverage
problem would still need proof. Descent below the original starting value
for every integer greater than one would then prove convergence by strong
induction. A band definition or partial family exclusion alone does not give
that coverage.

## Reading route

| Topic | Compiled location | Source |
|---|---|---|
| Summary and proof route | Section 1.1, pp. 9–10 | [introduction.tex](sections/introduction.tex) |
| Existing endpoint exclusions | Sections 2–3 | [growing_switch_exclusion.tex](sections/growing_switch_exclusion.tex), [interrupted_envelopes.tex](sections/interrupted_envelopes.tex) |
| Actual order, exact covers, prime escape | Section 4, pp. 39–51 | [source_cover_progress.tex](sections/source_cover_progress.tex) |
| New contract and source window | Sections 5.1–5.3; Theorems 5.1–5.2 and Corollary 5.3, pp. 52–54 | [source_occupation_arithmetic.tex](sections/source_occupation_arithmetic.tex) |
| Bounded delayed ramp | Section 5.4; Theorem 5.8, p. 56 | [source_occupation_ramps.tex](sections/source_occupation_ramps.tex) |
| Carry criterion and potential limitation | Sections 5.5–5.6; Theorems 5.11 and 5.13, pp. 58–59 | [source_occupation_carry.tex](sections/source_occupation_carry.tex) |
| Source precision and long windows | Section 5.7, p. 60 | [source_occupation_carry.tex](sections/source_occupation_carry.tex) |
| Rank and partial coset coverage | Sections 5.8–5.9, pp. 61–63 | [source_occupation_rank.tex](sections/source_occupation_rank.tex) |
| Remaining contradiction target | Section 5.10, p. 63; reassessment Section 39, beginning p. 258 | [source_occupation_progress.tex](sections/source_occupation_progress.tex), [critical_reassessment.tex](sections/critical_reassessment.tex) |
| Evidence for this edition | Appendix G.2, p. 299 | [evidence.tex](sections/evidence.tex) |

The [validation record](report_validation.json) gives the actual compiled
labels, source URLs, build hash, and pages visually inspected.

## Proof and verification status

The four new suites pass **224,740 exact assertions**: 49,006 source controls,
421 cover controls, 170,880 occupation/precision controls, and 4,433 rank/coset
controls. Repeated runs are not counted again. These finite checks exercise
formulas, exact algorithms, constants, and examples; they do not establish
uniform source bounds or reprove the imported deep estimates.

The manifest preserves all **767** previous research-source hashes and adds
**29** component files, giving **796** frozen sources and **312** cited paths.
All source URLs are pinned to research milestone
`dbaa9bfebbc7b42730317f28765969761b43614e`, with the five relocated historical
logical names resolved to their exact archived locations. All **1,118** prior
labels, **311** statement environments, and **290** proof environments remain
unchanged. The **188** historical formal-artifact hashes and **464** recorded
public declarations retain their earlier scope.

Independent internal assistant reviews check the new mathematics and report
transcription. The new chapter's pages 51–63 and selected changed surrounding
pages were directly inspected as rendered images. No external peer review,
new Lean formalization, historical research-suite replay, or nonbase full
trajectory is claimed. The inherited Yu, Rhin, and Beukers–Schlickewei inputs
remain attributed; the Rhin source-access limitation is unchanged.

## Build and check

From the repository root:

```sh
bash research_report/build.sh
python research_report/check_sources.py
python tools/check_historical.py
python research_directions/source-occupation-2026-12-08/validate.py
```

The build uses Tectonic when available, otherwise `latexmk` with a complete
TeX installation. The current PDF stays here; build intermediates stay in
ignored `build/`.

## Preserved repository cleanup and prior edition

The historical cleanup remains intact: [historical/](../historical/README.md)
contains 150 relocated files, 1,058,211 bytes, preserved byte for byte. The
retired root `research_overview/` and `output/` directories have no current
build dependency. The relocation ledger and historical receipts remain
unchanged. The prior cleanup's cycle-12 replay is not a replay in this round.

The preceding **367-page** edition remains at
[the merged parent commit](https://github.com/vkuncak/collatz/blob/913aeaf033f797d4ae8affca5af1586c51fec18e/research_report/collatz_ordinal_report.pdf),
with SHA-256

    da86cd68b93bfda2f5c0db52d433be9dd8cb0423f1b7245856f8cd5000a6084e

Its [README](history/README-2026-12-08-actual-survivor-constraints.md),
[source manifest](history/source_manifest-2026-12-08-actual-survivor-constraints.json),
and [validation record](history/report_validation-2026-12-08-actual-survivor-constraints.json)
are archived byte for byte. Earlier editions remain in Git history and
`history/`. Relative links inside archived READMEs retain their original context.

[REVIEW.md](REVIEW.md) and [dependency_review.md](dependency_review.md) record
this integration before the preserved historical review entries. Follow
[AGENTS.md](../AGENTS.md) before extending any result.
