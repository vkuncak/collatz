# Lee Marshall’s effective estimate for two logarithms

We use the part of [Lee Marshall’s repository](https://github.com/LeeMarshall1113/collatz-m-cycles/tree/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/Gelfond)
that proves the following statement. For natural numbers $p,K$, if
$K\ge10^{100}$ then
$$
       |p\ln2-K\ln3|>\exp(-K/2^{80}).
$$

[Main.lean](Main.lean) proves `CollatzAnalysis.Gelfond.effMeasure100`.
[LandingLog.lean](../LandingLog.lean) is our application to the
[period bound](../../../research_directions/landing-period-2026-12-13/PERIOD.md).
We can take $K$ to be the odd count of a hypothetical cycle once
its period is at least $2\cdot10^{100}$. The proof does not use
a numerical lower bound on local minima.

## Source, attribution and local changes

* Lee Marshall, [archived project](https://doi.org/10.5281/zenodo.24425005),
  commit `4c5dfafd793e408578ef41d1608aee876587e40d`. The project
  extends [Justin Alick’s earlier work](https://github.com/justinalick/collatz-m-cycles-101-lean/tree/d18959450f9acb5c0fa8c54310bc799a636d7db4).
  The [Apache 2.0 license](LICENSE) and [upstream notice](NOTICE)
  are reproduced verbatim here. The notice describes the upstream tree.
* We adapted `Collatz/Gelfond/{Basic,Analytic,Core,Params,Main}.lean`,
  using the same filenames and marking each file with its origin.
  The port from Lean 4.35.0-rc3 to 4.37.0-rc1 uses the module system,
  the namespace `CollatzAnalysis.Gelfond`, specific Mathlib imports,
  current lemma names and small proof and binder cleanups.
  In Main we retain the definitions and proofs through L10 only.
  No local-minimum certificates or interval verification are imported.
* [Basic](Basic.lean) constructs an auxiliary exponential sum with
  integer coefficients. [Analytic](Analytic.lean) controls its
  interpolation and its growth near multiple zeros. [Core](Core.lean)
  finds small coefficients by Siegel’s lemma. Assuming the logarithms
  are too close, it propagates vanishing conditions until a
  Vandermonde estimate contradicts a nonzero integer coefficient.
  [Params](Params.lean) checks the explicit constants.

## Alick and Marshall’s rational bounds

[Enclosure.lean](Enclosure.lean) is a separate adaptation of the
series lemmas in [Justin Alick's LogTwoThreeBounds.lean](https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/LogTwoThreeBounds.lean)
and [Lee Marshall's LogTwoThreeBounds215.lean](https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/LogTwoThreeBounds215.lean)
from the same snapshot, under the same license. We kept the generic
series lemmas and the 215-digit enclosure. The lower precision
specializations are omitted. The new module uses specific imports,
the namespace `CollatzAnalysis.Enclosure` and an exponentiation
threshold of 800 for the rational powers. Our [seven comparisons](../Farey.lean)
and the [unconditional power gap](../PowerSeparation.lean)
use this enclosure. Build `CollatzAnalysis.NoRepeat` and run
`lake env lean CheckNoRepeat.lean` for the [checks](../../no_repeat_verification.txt).

## Reproduction

From `lean-mathlib/` with the pinned Mathlib cache, run

```sh
lake build CollatzAnalysis.LandingLog
lake env lean CheckLandingLog.lean | diff -u landing_log_verification.txt -
lake env leanchecker -v CollatzAnalysis.LandingLog \
  CollatzAnalysis.Gelfond.Basic CollatzAnalysis.Gelfond.Analytic \
  CollatzAnalysis.Gelfond.Core CollatzAnalysis.Gelfond.Params \
  CollatzAnalysis.Gelfond.Main
```

The [twelve axiom queries](../../landing_log_verification.txt) report
`propext`, `Classical.choice` and `Quot.sound` only. The replay covers
the selected modules. Neither full upstream repository was audited.
The project without Mathlib still has no dependency on this directory.
