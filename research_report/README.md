# Collatz reduction certificates and rational coverage

[Read the 535-page report](collatz_ordinal_report.pdf) · [Start with the guide](../guide/README.md) · [Resume the investigation](../CONTINUATION.md)

The **12 December 2026** edition adds Part VIII, pages 367–416. It brings the results since the [8 December edition](https://github.com/vkuncak/collatz/blob/a8cef786017a193080fd4c3193190e198a4abd06/research_report/collatz_ordinal_report.pdf) into the report. The [previous reading notes](history/README-2026-12-08-residual.md), [source manifest](history/source_manifest-2026-12-08-residual.json) and [verification record](history/report_validation-2026-12-08-residual.json) preserve that edition's scope.

**Collatz remains open.** The relative long-ascent descent question has an affirmative answer. A statistical estimate cannot discard one possible least counterexample. On the two specified stress progressions even the time of a smaller-member merger cannot be bounded in terms of the number of initial expanding blocks alone.

## Reading Part VIII

The result codes below follow the research notes. R0–R7 in this part are local to the report. The guide uses its own chapter identifiers.

| Pages | Question | Main argument |
|---|---|---|
| 368–378 | What does the induction require? | [`51](sections/december_strategy.tex) gives the exact fixed-pair domains, recursive inverse families, failure at valuation 17, six forward returns and the conditions on a complete resolver. |
| 379–381 | What must a least counterexample satisfy? | [`52](sections/december_least.tex) bounds the cumulative correction by $5/4$ above an explicit height and derives the shortest representation test at each eligible prefix. It also gives a separate count on full binary refinements. |
| 382–392 | How long could a merger take? | [`53](sections/december_early.tex) bounds the odd-count excess. [`54](sections/december_late.tex) controls arbitrarily long incoming paths. [`55](sections/december_density.tex) and [`56](sections/december_delay.tex) bound the relative density of early success, including any further prescribed run of odd steps. |
| 393–401 | How can two ascents be compared? | [`57](sections/december_align.tex) gives the explicit finite families. [`58](sections/december_coalescence.tex) proves the affine coalescence theorem. [`59](sections/december_applications.tex) transfers it to actual Mersenne parameters and a separate comparison inside $S$. |
| 402–404 | Can one choose the smaller member before seeing the tail? | [`60](sections/december_bridge.tex) gives $(9x-103)/16$, the two continuations after the exact odd run and the equivalence of unrestricted $k,9k+2$ intersection with Collatz. |
| 405–408 | What happens beyond the free digits? | [`61](sections/december_descent.tex) proves the relative test in guide equation (6.11), first descent concentration and the progression theorem. The asymptotic threshold is ineffective. |
| 409–414 | What can be proved at individual exceptions? | [`62](sections/december_individual.tex) restricts repeated factors and unequal clocks. [`63](sections/december_allgaps.tex) constructs actual parameter classes delaying every smaller Mersenne comparison simultaneously. |
| 415–416 | How does one compute the next visit to 20 modulo 27? | [§64](sections/december_return.tex) proves termination of the search and exact preservation of cycles. See the [Lean project](../lean/README.md) for the executable map and its formal proofs. |

The development in Parts I–VII and the appendices retains the earlier hypotheses, conditional results and historical questions. The introduction and `51 point to the later answers. All 444 earlier statement environments and 423 proof environments are preserved verbatim.

## Reproduction and scope

Run from the repository root with Python 3 and either TeX Live with `latexmk` or Tectonic.

```sh
python3 research_report/check_sources.py
python3 tools/check_historical.py
bash research_report/build.sh
```

The [source manifest](source_manifest.json) pins 1,185 files at [the Lean checkpoint](https://github.com/vkuncak/collatz/tree/2fca611c0b427e2e8ec12379f6f2d1d21cfeb150), including all five research checkpoints merged in #48. The [build and validation record](report_validation.json) includes the page map, hashes, scope of review and comparison with the earlier report. See the [survivor checks](../research_directions/survivor-constraints-2026-12-12/CHECKS.md) and [affine comparison checks](../research_directions/affine-coalescence-2026-12-12/CHECKS.md) for the exact commands and the distinction between finite proof inputs and diagnostic examples.

The report describes ordinary proofs and computer-assisted arguments. The integrity checks verify files and stored receipts. They do not replay Lean, repeat the published external convergence bound or certify the new proofs.

The new [Lean 4.37.0-rc1 project](../lean/README.md) is separate from the 11 historical receipts. All six modules passed kernel replay. [Verification output](../lean/verification.txt) records the checks for the material in §64.
