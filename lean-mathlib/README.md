# Collatz with Mathlib

Use this second Lake project for the steps involving real analysis,
finite sets of exceptions and number theory. It depends on
[the elementary development](../lean/README.md), which can still be
built on its own with no Mathlib dependency. Both use Lean 4.37.0-rc1.
The [manifest](lake-manifest.json) pins the corresponding Mathlib
release candidate.

## Descent from the low bits

[StreamDrop](CollatzAnalysis/StreamDrop.lean) supplies the verified power
gap to [Chapter 70](../lean/book/Chapter70.html). For every start at least
$2^k$, comparing $3^h$ with $2^k$ decides descent after $k$ steps.
Run `lake build CollatzAnalysis.StreamDrop` and `lake env lean CheckStreamDrop.lean`.
See the [receipt](stream_drop_verification.txt).

[StreamCoverage](CollatzAnalysis/StreamCoverage.lean) extends the result to
[Chapter 72](../lean/book/Chapter72.html). One prefix contraction covers every
positive index in a progression with the prescribed low bits. Run
`lake build CollatzAnalysis.StreamCoverage` and `lake env lean CheckStreamCoverage.lean`.
See the [receipt](stream_coverage_verification.txt).

[StreamSettle](CollatzAnalysis/StreamSettle.lean) uses the explicit
`RhinTwo` premise with the hypothetical coefficient deadline of
[Chapter 74](../lean/book/Chapter74.html) to derive polynomial time to
repetition. Run `lake build CollatzAnalysis.StreamSettle` and
`lake env lean CheckStreamSettle.lean`. See the [receipt](stream_settle_verification.txt).

[StreamScores](CollatzAnalysis/StreamScores.lean), [StreamCuts](CollatzAnalysis/StreamCuts.lean)
and [StreamCounts](CollatzAnalysis/StreamCounts.lean) prove the exact size
of the answer set in [Chapter 75](../lean/book/Chapter75.html).
Run `lake build CollatzAnalysis.StreamCounts` and `lake env lean CheckStreamCounts.lean`.
See the [receipt](stream_counts_verification.txt).

[StreamApply](CollatzAnalysis/StreamApply.lean) proves the [Chapter 76](../lean/book/Chapter76.html) results about actual descent with the verified power gap.
Run `lake build CollatzAnalysis.StreamApply` and `lake env lean CheckStreamApply.lean`.
See the [receipt](stream_apply_verification.txt).

[StreamOrder](CollatzAnalysis/StreamOrder.lean) supplies the verified power gap to [Chapter 77](../lean/book/Chapter77.html), including the odd strides version of the symmetry.
Run `lake build CollatzAnalysis.StreamOrder` and `lake env lean CheckStreamOrder.lean`.
See the [receipt](stream_order_verification.txt).

[StreamSoloLimit](CollatzAnalysis/StreamSoloLimit.lean) proves the exact exponential rate for isolation under two clocks in [Chapter 86](../lean/book/Chapter86.html).
[StreamSoloStride](CollatzAnalysis/StreamSoloStride.lean) gives a simultaneous lower bound for isolation and height in every progression of odd stride.
Run `lake build CollatzAnalysis.StreamSoloLimit` and `lake env lean CheckStreamSolo.lean`.
See the [receipt](stream_solo_verification.txt).

[StreamCreditExact](CollatzAnalysis/StreamCreditExact.lean) proves the unconditional progression and search results for [Chapter 88](../lean/book/Chapter88.html).
Run `lake build CollatzAnalysis.StreamCreditExact` and `lake env lean CheckStreamCredit.lean`.
See the [receipt](stream_credit_verification.txt).

[StreamVisitPeriod](CollatzAnalysis/StreamVisitPeriod.lean) proves the full-period exponent for [Chapter 89](../lean/book/Chapter89.html).
[StreamCountTail](CollatzAnalysis/StreamCountTail.lean) gives a uniform bound for all further refinements.
Run `lake build CollatzAnalysis.StreamCountTail` and `lake env lean CheckStreamVisitPeriod.lean`.
See the [receipt](stream_credit_rate_verification.txt).

[StreamEdges](CollatzAnalysis/StreamEdges.lean) counts first removals by a bijection with ordinary winners in [Chapter 90](../lean/book/Chapter90.html).
Run `lake build CollatzAnalysis.StreamEdges` and `lake env lean CheckStreamEdges.lean`.
See the [receipt](stream_records_verification.txt).

## Height and time on the fall clock

[SimpleResidue](CollatzAnalysis/SimpleResidue.lean) sums the integer
sparsity bound over all sizes and proves a uniform correction bound
on every simple positive path. It gives a finite criterion for
eventual repetition throughout a bit-length band. This is independent
of the external delay record used to [order terminal counts](../research_directions/fall-clock-2026-12-14/RESIDUE.md).

[PeakLoss](CollatzAnalysis/PeakLoss.lean) combines the two integer
predictions to bound the peak in terms of elapsed time and both
endpoints. A weighted distance gives an error controlled by the
residue. The bound for the first peak even allows later repetitions.

[Accurate](CollatzAnalysis/Accurate.lean) uses an existing Farey
certificate and gives square-root ranges for arbitrarily large
floors. A separate theorem uses the explicit `RhinTwo` premise.
[ScoreRanges](CollatzAnalysis/ScoreRanges.lean) certifies the
integer counter for band records and uses `SmallStartCST` only
for the all-starts first-drop result.
[Active](CollatzAnalysis/Active.lean) identifies the late-record list
with exactly the starts changed by the map in Chapter 7. It uses
neither a delay record nor a native computation.

[VolumeTail](CollatzAnalysis/VolumeTail.lean) applies that comparison
to sources of new destinations. [VolumeLimit](CollatzAnalysis/VolumeLimit.lean)
proves convergence of the distinct-state ratio as both cutoffs grow
with $h^{20}/N\to0$. The limit is the supremum of computable
finite averages with an explicit error estimate.
[HeightSample](CollatzAnalysis/HeightSample.lean) obtains the height
distribution below each fixed rational multiple of $N$.
[ProfileAverage](CollatzAnalysis/ProfileAverage.lean) computes the two
branch averages. [ProfileExcess](CollatzAnalysis/ProfileExcess.lean)
gives $3/2<C\le2$ and a reciprocal upper bound on the limiting number
of very high states per start.

[ShiftExtrema](CollatzAnalysis/ShiftExtrema.lean), [ShiftSizes](CollatzAnalysis/ShiftSizes.lean)
and [ShiftIntegral](CollatzAnalysis/ShiftIntegral.lean) are a separate
two-shift convergence criterion. [HighTail](CollatzAnalysis/HighTail.lean)
applies it and [MultiplierTail](CollatzAnalysis/MultiplierTail.lean)
shows that the scaled fraction of inverse roots has the same
limit. The [strict lower bound](../research_report/fall_clock.md#why-the-common-coefficient-is-positive)
is proved in three more steps. [TiltedWords](CollatzAnalysis/TiltedWords.lean)
bounds the total weight of a family with a prescribed number of
rises. [TiltedOverlap](CollatzAnalysis/TiltedOverlap.lean) proves that
a positive fraction remains when all earlier conflicts in a given
range are excluded. [PositiveTail](CollatzAnalysis/PositiveTail.lean)
sums over scales and gives $K\ge1/4000$ for the coefficient in
both limits.

[DepthExcess](CollatzAnalysis/DepthExcess.lean) compares the
improvements at two deadlines for a monotone observable of
the best inverse multiplier. [DepthRate](CollatzAnalysis/DepthRate.lean)
gives a pair of finite inequalities and two limiting regimes
for both scaled statistics. The [normal curve](../research_report/fall_clock.md#the-normal-transition-between-the-two-regimes-nolean)
uses an external classical limit. See the next section.

```sh
lake build CollatzAnalysis.SimpleResidue CollatzAnalysis.PeakLoss CollatzAnalysis.Accurate CollatzAnalysis.ScoreRanges CollatzAnalysis.AllBands CollatzAnalysis.Active
lake build CollatzAnalysis.DepthRate
lake build CollatzAnalysis.BinomialExpansion CollatzAnalysis.Transition
lake build CollatzAnalysis.FiniteLimits
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
lake env leanchecker -v CollatzAnalysis.SimpleResidue CollatzAnalysis.PeakLoss CollatzAnalysis.Accurate CollatzAnalysis.ScoreRanges CollatzAnalysis.AllBands CollatzAnalysis.Active
lake env leanchecker -v CollatzAnalysis.VolumeTail CollatzAnalysis.VolumeLimit CollatzAnalysis.HeightSample
lake env leanchecker -v CollatzAnalysis.ProfileAverage CollatzAnalysis.ProfileExcess
lake env leanchecker -v CollatzAnalysis.ShiftExtrema CollatzAnalysis.ShiftSizes CollatzAnalysis.ShiftIntegral CollatzAnalysis.HighTail CollatzAnalysis.MultiplierTail
lake env leanchecker -v CollatzAnalysis.TiltedWords CollatzAnalysis.TiltedOverlap CollatzAnalysis.PositiveTail
lake env leanchecker -v CollatzAnalysis.DepthExcess CollatzAnalysis.DepthRate
```

### The transition at a growing height

[BinomialBounds](CollatzAnalysis/BinomialBounds.lean) bounds the
gains and losses from additional time, and [BinomialExpansion](CollatzAnalysis/BinomialExpansion.lean)
computes the exact coefficients. [SplitWindow](CollatzAnalysis/SplitWindow.lean)
checks the scales in the proof. [Transition](CollatzAnalysis/Transition.lean)
takes the ordinary binomial upper-tail limit at the specified
offset as an explicit hypothesis (`Visits.BinomialLimit`).
The same transfer covers both statistics. The [1,362 axiom queries](clock_verification.txt)
include these modules.

```sh
lake build CollatzAnalysis.BinomialExpansion CollatzAnalysis.Transition
lake env leanchecker -v CollatzAnalysis.BinomialBounds CollatzAnalysis.BinomialExpansion CollatzAnalysis.SplitWindow CollatzAnalysis.Transition
```

### Estimates for the actual table

For the sum of an increasing test function on the set of
destinations see [ProgressionSum](CollatzAnalysis/ProgressionSum.lean),
[RootEnvelope](CollatzAnalysis/RootEnvelope.lean),
[WordBudget](CollatzAnalysis/WordBudget.lean) and
[TableEstimate](CollatzAnalysis/TableEstimate.lean). The resulting
error bound for the sum of heights applies at every deadline.
[BinomialPeak](CollatzAnalysis/BinomialPeak.lean) and
[HighWords](CollatzAnalysis/HighWords.lean) bound the scaled
count error uniformly in the threshold. [FiniteLimits](CollatzAnalysis/FiniteLimits.lean)
transfers the three limiting regimes. [BinomialPairs](CollatzAnalysis/BinomialPairs.lean)
and [BinomialMidpoint](CollatzAnalysis/BinomialMidpoint.lean)
give a direct proof at the center including shifts $o(\sqrt t)$.
See `Visits.central_unconditional` for the $16^n$ starts.

```sh
lake build CollatzAnalysis.FiniteLimits
lake env leanchecker -v CollatzAnalysis.ProgressionSum CollatzAnalysis.RootEnvelope CollatzAnalysis.WordBudget CollatzAnalysis.TableEstimate
lake env leanchecker -v CollatzAnalysis.BinomialPeak CollatzAnalysis.HighWords CollatzAnalysis.FiniteLimits
```

### How the sum is distributed

[ClippedProfile](CollatzAnalysis/ClippedProfile.lean) differentiates the
capped weight and [ProfileSlope](CollatzAnalysis/ProfileSlope.lean)
obtains its limiting slope from the two outer bounds.
[HeightMass](CollatzAnalysis/HeightMass.lean) transfers it to
the actual union and [MeanHeight](CollatzAnalysis/MeanHeight.lean)
compares two arithmetic means. [HalfHeight](CollatzAnalysis/HalfHeight.lean)
gives the example $256^n$ versus $432^n$ in `Table.half_the_sum`,
with no hypotheses. In `Table.large_count` the premise identifies
$K$. Use `Tilt.positive_tails` for its existence and positivity.

```sh
lake build CollatzAnalysis.BinomialMidpoint CollatzAnalysis.HalfHeight
lake env leanchecker -v CollatzAnalysis.BinomialPairs CollatzAnalysis.BinomialMidpoint
lake env leanchecker -v CollatzAnalysis.ClippedProfile CollatzAnalysis.ProfileSlope CollatzAnalysis.HeightMass CollatzAnalysis.MeanHeight CollatzAnalysis.HalfHeight
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

### Height at the time of first discovery

[ConcaveLaw](CollatzAnalysis/ConcaveLaw.lean) derives the next
increment from the average slope. [SplitGain](CollatzAnalysis/SplitGain.lean)
and [LayerCurve](CollatzAnalysis/LayerCurve.lean) prove simultaneous
upper and lower bounds using the weight lost since a fixed earlier
deadline. [ExactSlice](CollatzAnalysis/ExactSlice.lean) identifies
the actual new column with `FirstRows.layer`.
[LayerLaw](CollatzAnalysis/LayerLaw.lean) gives a uniform comparison
with a binomial score if $2^i=o(N)$ for step $i+1$.
[MidColumn](CollatzAnalysis/MidColumn.lean) compares two lists at
the same integer threshold in `Table.two_halves`.

[MovingCut](CollatzAnalysis/MovingCut.lean) sums the errors for all
columns and all cuts. [ArrivalLaw](CollatzAnalysis/ArrivalLaw.lean)
gives the joint law, conditional on the corresponding binomial
probability limit. [OwnHeight](CollatzAnalysis/OwnHeight.lean) checks
the integer test without assumptions in `Table.own_half` for the
dyadic cutoff. Use `Table.Broad.own_prefix` for general cutoffs
with $2^t=o(tN)$ and any positive limiting time fraction.

```sh
lake build CollatzAnalysis.MidColumn CollatzAnalysis.OwnHeight
lake env leanchecker -v CollatzAnalysis.ConcaveLaw CollatzAnalysis.SplitGain CollatzAnalysis.LayerCurve CollatzAnalysis.ExactSlice
lake env leanchecker -v CollatzAnalysis.LayerLaw CollatzAnalysis.MidColumn CollatzAnalysis.MovingCut CollatzAnalysis.ArrivalLaw CollatzAnalysis.OwnHeight
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

### Prediction from the discovery time

[CrossBound](CollatzAnalysis/CrossBound.lean) sums the weights on
the wrong sides of the crossing. [TimeCut](CollatzAnalysis/TimeCut.lean)
bounds the sum of values in the symmetric difference of the time
and height cuts. [TimeVote](CollatzAnalysis/TimeVote.lean) compares
the moving integer test to a rule giving one answer per column.
[HalfVote](CollatzAnalysis/HalfVote.lean) proves the limiting error
of one half even for the best rule. [TwoTests](CollatzAnalysis/TwoTests.lean)
proves `Table.four_quarters` with no assumptions. The leading
constant for the best static prediction error now has a
[second proof in Lean](#the-best-column-rule).

```sh
lake build CollatzAnalysis.TwoTests
lake env leanchecker -v CollatzAnalysis.CrossBound CollatzAnalysis.TimeCut CollatzAnalysis.TimeVote CollatzAnalysis.HalfVote CollatzAnalysis.TwoTests
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

### Optional native check for the uniform counter

[AllBands](CollatzAnalysis/AllBands.lean) proves the reductions
under explicit assumptions. [CounterNative](CollatzAnalysis/CounterNative.lean)
uses [one native computation](../lean/Collatz/ScoreNative.lean)
to cover bands below 19 bits. The resulting 2,500-step formula
uses no external inputs. Its extension to $2^{33}$ in all bands
also assumes a [reported delay bound](../research_report/fall_clock.md#one-counter-for-all-bands).
The separate axiom output includes the compiler dependency.

```sh
lake build CollatzAnalysis.CounterNative
lake env lean CheckScoreNative.lean | diff -u score_native_verification.txt -
lake env leanchecker -v Collatz.ScoreNative CollatzAnalysis.CounterNative
```

### Near the maximum of the table

[Ballot](CollatzAnalysis/Ballot.lean) proves the classical exact
count of words of nonnegative score and separates their large
values. [HighCover](CollatzAnalysis/HighCover.lean) covers the
whole table with a union indexed by words. [ModeCover](CollatzAnalysis/ModeCover.lean)
compares earlier words with their completions. [ColumnBound](CollatzAnalysis/ColumnBound.lean)
pays for earlier columns using the number of unused steps.
[NearMaximum](CollatzAnalysis/NearMaximum.lean) sums the bounds.
See `Near.uniform_count` and `Near.uniform_time` for the [two
conclusions](../research_report/fall_clock.md#a-binomial-bound-uniform-up-to-the-maximum).
They require no unproved hypotheses.

```sh
lake build CollatzAnalysis.NearMaximum
lake env leanchecker -v CollatzAnalysis.Ballot CollatzAnalysis.HighCover CollatzAnalysis.ModeCover CollatzAnalysis.ColumnBound CollatzAnalysis.NearMaximum
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

### The central count and its discovery times

[CenterCount](CollatzAnalysis/CenterCount.lean) proves the extra
square-root factor without Stirling’s formula. [Reindex](CollatzAnalysis/Reindex.lean)
proves a sequence lemma for arbitrary observation clocks.
[EarlierTable](CollatzAnalysis/EarlierTable.lean) makes the finite
comparison uniform over those clocks. [CenterTime](CollatzAnalysis/CenterTime.lean)
proves the unconditional limits for removing short and long final
time intervals and a conditional limit for the intervening scale.
[DiscoveryPercentile](CollatzAnalysis/DiscoveryPercentile.lean)
bounds every fixed percentile unconditionally.
[CenterExample](CollatzAnalysis/CenterExample.lean) gives two
integer deadlines with the same height test.

[HighFraction](CollatzAnalysis/HighFraction.lean) changes the
height by any fixed factor. [EarlySum](CollatzAnalysis/EarlySum.lean)
uses this comparison to put the same limiting height proportions
in two groups that have very different weights. See `Table.equal_counts`,
`Table.same_tails` and `Table.unequal_sums`. The ordinary binomial
limit at nonzero offsets only enters `Table.Fits.observed_limit`
and `Table.over_ratio_at` through their explicit hypotheses.

```sh
lake build CollatzAnalysis.CenterCount CollatzAnalysis.DiscoveryPercentile CollatzAnalysis.CenterExample CollatzAnalysis.EarlySum
lake env leanchecker -v CollatzAnalysis.CenterCount CollatzAnalysis.Reindex CollatzAnalysis.EarlierTable CollatzAnalysis.CenterTime CollatzAnalysis.DiscoveryPercentile CollatzAnalysis.CenterExample
lake env leanchecker -v CollatzAnalysis.HighFraction CollatzAnalysis.EarlySum
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Comparing the high means

[MovingFactor](CollatzAnalysis/MovingFactor.lean) raises the
cutoff in the early and late groups. The binomial limit at a
nonzero offset is explicit only in `Table.raised_early` here.
[DyadicTally](CollatzAnalysis/DyadicTally.lean) uses many
different cutoffs at once to prove a lower bound on the sum.
[GroupMeans](CollatzAnalysis/GroupMeans.lean) compares the
means. [WalkRamp](CollatzAnalysis/WalkRamp.lean) bounds the
occupation time of the comparison walk for every cutoff using
the expected excess at the last step. These finite bounds and
the two rates in `Table.early_mean` and `Table.late_mean`
are unconditional.

```sh
lake build CollatzAnalysis.GroupMeans CollatzAnalysis.WalkRamp
lake env leanchecker -v CollatzAnalysis.MovingFactor CollatzAnalysis.DyadicTally CollatzAnalysis.GroupMeans CollatzAnalysis.WalkRamp
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## The best column rule

[NarrowBand](CollatzAnalysis/NarrowBand.lean) adds small errors
near a moving time. [GapCharge](CollatzAnalysis/GapCharge.lean)
applies it both to errors in the comparison and to savings from
changing the answers. [CutVotes](CollatzAnalysis/CutVotes.lean)
proves the optimum in a finite table.
[EndpointPrice](CollatzAnalysis/EndpointPrice.lean) transfers
the same leading formula to the simple time rule and the optimum
for every sequence of cuts.

[CenterRamp](CollatzAnalysis/CenterRamp.lean) computes the
central excess in terms of the limiting scaled binomial mass.
[CenterValues](CollatzAnalysis/CenterValues.lean) uses the final
column to find the high mean, while [InteriorPrice](CollatzAnalysis/InteriorPrice.lean)
computes the costs for an interior cut. [FactorialRatio](CollatzAnalysis/FactorialRatio.lean)
and [StirlingCenter](CollatzAnalysis/StirlingCenter.lean) evaluate
the constants using Mathlib's Stirling theorem. Look for
`Table.Fits.prediction` and `Table.Fits.center_height`. Neither
requires a normal approximation.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Stirling
lake build CollatzAnalysis.StirlingCenter
lake env leanchecker -v CollatzAnalysis.NarrowBand CollatzAnalysis.GapCharge CollatzAnalysis.CutVotes CollatzAnalysis.EndpointPrice CollatzAnalysis.CenterRamp CollatzAnalysis.CenterValues CollatzAnalysis.InteriorPrice CollatzAnalysis.FactorialRatio CollatzAnalysis.StirlingCenter
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Height and the time left

[BlurWidth](CollatzAnalysis/BlurWidth.lean) gives one estimate for
all real cutoffs. [RealBand](CollatzAnalysis/RealBand.lean) adds
the errors across deadlines. [HeightGap](CollatzAnalysis/HeightGap.lean)
and [UnusedSteps](CollatzAnalysis/UnusedSteps.lean) compare the
total height and the total time left when each entry first appeared
with the same walk probabilities. [TailRatios](CollatzAnalysis/TailRatios.lean)
takes the ratio and [MeanAge](CollatzAnalysis/MeanAge.lean) computes
the central mean. [BeyondCenter](CollatzAnalysis/BeyondCenter.lean)
proves `Table.Fits.window_time_height` for every fixed offset in
square-root units, without a normal approximation.
[TopAges](CollatzAnalysis/TopAges.lean) gives a different limit at
the top three entries.

```sh
lake build CollatzAnalysis.TopAges
lake env leanchecker -v CollatzAnalysis.BlurWidth CollatzAnalysis.RealBand CollatzAnalysis.HeightGap CollatzAnalysis.UnusedSteps CollatzAnalysis.TailRatios CollatzAnalysis.MeanAge CollatzAnalysis.BeyondCenter CollatzAnalysis.TopAges
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Which columns matter?

[PowerFactor](CollatzAnalysis/PowerFactor.lean) compares the
moment of the slope with one. [PowerWords](CollatzAnalysis/PowerWords.lean)
and [PowerSlots](CollatzAnalysis/PowerSlots.lean) keep a fixed
weight of words with disjoint endpoints. [PowerTables](CollatzAnalysis/PowerTables.lean)
and [PowerBounds](CollatzAnalysis/PowerBounds.lean) handle
partial periods. [PowerClocks](CollatzAnalysis/PowerClocks.lean)
bounds the two tails geometrically. [ThreeClocks](CollatzAnalysis/ThreeClocks.lean)
proves `Powers.three_clocks` and the bounds for squares.
[PowerPeak](CollatzAnalysis/PowerPeak.lean) shows that few
entries have vanishing weight. These statements use all
starts below $N$ and one copy of each value through step $t$.

```sh
lake exe cache get Mathlib.Analysis.Convex.SpecificFunctions.Pow
lake build CollatzAnalysis.PowerPeak
lake env leanchecker -v CollatzAnalysis.PowerFactor CollatzAnalysis.PowerWords CollatzAnalysis.PowerSlots CollatzAnalysis.PowerTables CollatzAnalysis.PowerBounds CollatzAnalysis.PowerClocks CollatzAnalysis.ThreeClocks CollatzAnalysis.PowerPeak
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Biased parity words

[FiniteLaw](CollatzAnalysis/FiniteLaw.lean) defines independent
draws with relative rise weight $z>0$. [RiseMixing](CollatzAnalysis/RiseMixing.lean)
and [RiseRate](CollatzAnalysis/RiseRate.lean) give a uniform
finite error for the distribution of the rise count modulo
any period. [CircleAverages](CollatzAnalysis/CircleAverages.lean),
[CircleSmooth](CollatzAnalysis/CircleSmooth.lean) and
[CirclePairs](CollatzAnalysis/CirclePairs.lean) bound the
discrepancy of an affine image for every translation.

[OddMultiplier](CollatzAnalysis/OddMultiplier.lean) restricts
the multipliers to powers of three. [SourceWindow](CollatzAnalysis/SourceWindow.lean)
locates a real cutoff on the grid. [PredictSource](CollatzAnalysis/PredictSource.lean)
gives the finite error with an adaptive cutoff.
[SourceUniform](CollatzAnalysis/SourceUniform.lean) and
[EndpointUniform](CollatzAnalysis/EndpointUniform.lean)
prove `Mixing.source_uniform` and `Mixing.endpoint_uniform`.
See [the statements, parameters and comparison with hashing](../research_report/biased_sources.md).

```sh
lake build CollatzAnalysis.EndpointUniform
lake env leanchecker -v CollatzAnalysis.FiniteLaw CollatzAnalysis.RiseMixing CollatzAnalysis.RiseRate CollatzAnalysis.CircleAverages CollatzAnalysis.CircleSmooth CollatzAnalysis.CirclePairs CollatzAnalysis.OddMultiplier CollatzAnalysis.SourceWindow CollatzAnalysis.PredictSource CollatzAnalysis.SourceUniform CollatzAnalysis.EndpointUniform
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Products of neighboring heights

[NeighborMass](CollatzAnalysis/NeighborMass.lean) defines three finite sums.
[QuietCount](CollatzAnalysis/QuietCount.lean) bounds the number
of unresolved pairs that keep choosing equal parities.
[NeighborLimit](CollatzAnalysis/NeighborLimit.lean) proves a
common limit and an interval for gap one.
[UniformSquare](CollatzAnalysis/UniformSquare.lean) and
[FrozenRows](CollatzAnalysis/FrozenRows.lean) prove convergence of
the squared height contribution from balanced meetings up to
a fixed time. [HeightProducts](CollatzAnalysis/HeightProducts.lean)
uses this for the actual product limits (`Pairs.cross_limit` and
`Pairs.neighbors`). [NeighborDifferences](CollatzAnalysis/NeighborDifferences.lean)
computes the limit for squared differences and
[NeighborExamples](CollatzAnalysis/NeighborExamples.lean) states
both results for the executable functions in Chapter 15.
See [the report](../research_report/neighbor_heights.md).

```sh
lake build CollatzAnalysis.NeighborExamples
lake env leanchecker -v CollatzAnalysis.NeighborMass CollatzAnalysis.QuietCount CollatzAnalysis.NeighborLimit CollatzAnalysis.UniformSquare CollatzAnalysis.FrozenRows CollatzAnalysis.HeightProducts CollatzAnalysis.NeighborDifferences CollatzAnalysis.NeighborExamples
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Sums over gaps and isolated heights

[RowMoments](CollatzAnalysis/RowMoments.lean) and [RoundedRoom](CollatzAnalysis/RoundedRoom.lean)
bound the integer part of the shifted correction measured in starting units.
[GapSeries](CollatzAnalysis/GapSeries.lean) proves summability, a strict
bound below one half, a weighted sum and an inverse square bound.
[ShiftMatrix](CollatzAnalysis/ShiftMatrix.lean) controls the limiting
quadratic form independently of its dimension.
[ShiftProducts](CollatzAnalysis/ShiftProducts.lean) handles both ends
of a translated interval. [ShiftEnergy](CollatzAnalysis/ShiftEnergy.lean)
applies the matrix bound to the actual heights (`Pairs.no_cancellation`).
[EqualHeights](CollatzAnalysis/EqualHeights.lean) and
[RelativeHeight](CollatzAnalysis/RelativeHeight.lean) give the same
limiting probability for equality and for exceeding a fixed fraction
when weighting by the central square. [IsolatedPeaks](CollatzAnalysis/IsolatedPeaks.lean)
combines these tests to give a lower bound (`Pairs.isolated_lower`).
See [the report](../research_report/neighbor_heights.md#how-much-can-all-the-gaps-contribute).

```sh
lake build CollatzAnalysis.ShiftEnergy CollatzAnalysis.IsolatedPeaks
lake env leanchecker -v CollatzAnalysis.RowMoments CollatzAnalysis.RoundedRoom CollatzAnalysis.GapSeries CollatzAnalysis.ShiftMatrix CollatzAnalysis.ShiftProducts CollatzAnalysis.ShiftEnergy CollatzAnalysis.EqualHeights CollatzAnalysis.RelativeHeight CollatzAnalysis.IsolatedPeaks
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Distinct isolated heights

On a full period of starts at a single shortcut time,
[PeakInterior](CollatzAnalysis/PeakInterior.lean) keeps complete windows.
[RiseWindow](CollatzAnalysis/RiseWindow.lean) controls the loss from
three filters and [PeakWords](CollatzAnalysis/PeakWords.lean) bounds the
remaining sum of squares. [PeakTags](CollatzAnalysis/PeakTags.lean) makes
the multiplicity bound precise. [PeakBand](CollatzAnalysis/PeakBand.lean)
converts this sum to counts in a height band.
[DistinctPeaks](CollatzAnalysis/DistinctPeaks.lean) and
[PeakRate](CollatzAnalysis/PeakRate.lean) prove the bounds and exact
logarithmic rate for fixed radius and comparison factor.
[PeakTest](CollatzAnalysis/PeakTest.lean) transfers them to the actual
[list](../lean/Collatz/PeakValues.lean). See [the proof](../research_report/isolated_peaks.md).

```sh
lake build CollatzAnalysis.PeakTest
lake env leanchecker -v CollatzAnalysis.RiseWindow CollatzAnalysis.PeakInterior CollatzAnalysis.PeakWords CollatzAnalysis.PeakTags CollatzAnalysis.PeakBand CollatzAnalysis.DistinctPeaks CollatzAnalysis.PeakRate CollatzAnalysis.PeakTest
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## The share of high starts

[HighBand](CollatzAnalysis/HighBand.lean) counts all starts in the
$(t+1)$-bit band above a threshold after $t$ steps and lower bounds
the number of distinct isolated values with unique witnesses.
The [injection](../lean/Collatz/PadClimbs.lean) is in the core project.
[PeakShare](CollatzAnalysis/PeakShare.lean) compares the counts by
deleting positions in a subset and proves the limit when the
explicit error tends to zero. [GrowingShare](CollatzAnalysis/GrowingShare.lean)
gives one choice increasing the fall budget, comparison factor and
radius together. See the [statement and proof](../research_report/many_peaks.md).

```sh
lake build CollatzAnalysis.GrowingShare
lake env leanchecker -v CollatzAnalysis.HighBand CollatzAnalysis.PeakShare CollatzAnalysis.GrowingShare
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Fixed fall counts

[DigitLists](CollatzAnalysis/DigitLists.lean) counts rivals via
the [core carry test](../lean/Collatz/FiberCarry.lean).
[BandFibers](CollatzAnalysis/BandFibers.lean) proves that the
height set and multiplicities count actual starts.
[FiberWeights](CollatzAnalysis/FiberWeights.lean) distributes
a rational weight on a height among its witnesses.
[CountInterpolation](CollatzAnalysis/CountInterpolation.lean)
gives a finite difference criterion and its polynomial.
[ShiftedCounts](CollatzAnalysis/ShiftedCounts.lean) applies the
[long block lemma](../lean/Collatz/LongDigit.lean) to verify
the criterion. [FiberPolynomial](CollatzAnalysis/FiberPolynomial.lean)
gives the [counting theorem](../research_report/fixed_falls.md)
for all weights, in particular every fixed multiplicity.

```sh
lake build CollatzAnalysis.FiberPolynomial
lake env leanchecker -v CollatzAnalysis.DigitLists CollatzAnalysis.BandFibers CollatzAnalysis.FiberWeights CollatzAnalysis.CountInterpolation CollatzAnalysis.ShiftedCounts CollatzAnalysis.FiberPolynomial
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## The last step

[LastStepSets](CollatzAnalysis/LastStepSets.lean) partitions
the words by their final step and counts the intersection of
the two sets of heights. It uses [MeetingDigits](../lean/Collatz/MeetingDigits.lean).
[LastStepBound](CollatzAnalysis/LastStepBound.lean) gives
the [bound and exact equality criterion](../research_report/last_step_counts.md).
[DoubleHeights](CollatzAnalysis/DoubleHeights.lean) counts all
single and double heights with two falls and excludes triples.

```sh
lake build CollatzAnalysis.DoubleHeights
lake env leanchecker -v CollatzAnalysis.LastStepSets CollatzAnalysis.LastStepBound CollatzAnalysis.DoubleHeights
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## The distance between loops

[DropFractions](CollatzAnalysis/DropFractions.lean) cancels powers of
two in fractions with odd numerators and denominators.
[DropLength](CollatzAnalysis/DropLength.lean) gives the length test.
[DroppedPowers](CollatzAnalysis/DroppedPowers.lean) applies it to
accumulated drops. [LoopDistance](CollatzAnalysis/LoopDistance.lean)
proves the four-unit rule along paths of [paired carries](../lean/Collatz/PairedCarries.lean).
[WitnessBound](CollatzAnalysis/WitnessBound.lean) bounds multiplicity
uniformly in the number of rises. See the
[degree argument](../research_report/loop_spacing.md) for how
these facts combine.

```sh
lake build CollatzAnalysis.LoopDistance CollatzAnalysis.WitnessBound
lake env leanchecker -v CollatzAnalysis.DropFractions CollatzAnalysis.DropLength CollatzAnalysis.DroppedPowers CollatzAnalysis.LoopDistance CollatzAnalysis.WitnessBound
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## The degree of the intersection

[PathCounts](CollatzAnalysis/PathCounts.lean) counts the continuations
of a digit pair. The number of pairs is between the number of
shared heights and that number times the square of the witness
bound. [LoopCounts](CollatzAnalysis/LoopCounts.lean) proves the upper
estimate by summing over the time spent waiting at a loop.
[LoopFamily](CollatzAnalysis/LoopFamily.lean) proves the matching
binomial lower bound. [DegreeFromCounts](CollatzAnalysis/DegreeFromCounts.lean)
gives the polynomial comparison over the rationals.
[IntersectionDegree](CollatzAnalysis/IntersectionDegree.lean)
concludes with `intersection_degree` for all $b+2$ falls and
$1+(b+3)^2(b+4)+n$ rises, $n\ge0$. The degree is $\lfloor b/4\rfloor$
and the leading coefficient is positive.

```sh
lake build CollatzAnalysis.IntersectionDegree
lake env leanchecker -v CollatzAnalysis.PathCounts CollatzAnalysis.LoopCounts CollatzAnalysis.LoopFamily CollatzAnalysis.DegreeFromCounts CollatzAnalysis.IntersectionDegree
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Comparing different fall counts

[FourthLayer](CollatzAnalysis/FourthLayer.lean) uses
[FourFalls](../lean/Collatz/FourFalls.lean) to determine the
two shared heights and derive a lower bound on the shortfall.
[CountLeading](CollatzAnalysis/CountLeading.lean) extracts
the leading coefficient from the last nonzero difference.
[AdjacentCounts](CollatzAnalysis/AdjacentCounts.lean) proves
the [exact threshold](../research_report/shortfall.md)
for transferring differences between layers at a common
initial time. [Shortfall](CollatzAnalysis/Shortfall.lean)
proves the exact degree and leading coefficient of the
difference between the binomial bound and the actual count.

```sh
lake build CollatzAnalysis.Shortfall CollatzAnalysis.AdjacentCounts
lake env leanchecker -v CollatzAnalysis.FourthLayer CollatzAnalysis.CountLeading CollatzAnalysis.AdjacentCounts CollatzAnalysis.Shortfall
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Losses above the threshold

[HighValues](CollatzAnalysis/HighValues.lean) sums the disjoint
height sets for all fall counts up to a budget. It proves
the exact lower bound and its equality cases.
[HighShortfall](CollatzAnalysis/HighShortfall.lean) takes
finite differences in the time and [HighLossRatio](CollatzAnalysis/HighLossRatio.lean)
compares the resulting leading coefficients with the number
of qualifying starts.

```sh
lake build CollatzAnalysis.HighLossRatio
lake env leanchecker -v CollatzAnalysis.HighValues CollatzAnalysis.HighShortfall CollatzAnalysis.HighLossRatio
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Six missing values

[SixExceptions](CollatzAnalysis/SixExceptions.lean) counts
the distinct heights without an odd witness. It uses the
[explicit formula](../lean/Collatz/MissingValues.lean)
from the core project. It also counts the exceptions near
the maximum.

```sh
lake build CollatzAnalysis.SixExceptions
lake env leanchecker -v CollatzAnalysis.SixExceptions
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Three positive exceptions

[FirstExceptions](CollatzAnalysis/FirstExceptions.lean)
counts the heights given by the [formula for the first block](../lean/Collatz/FirstLoss.lean),
both with and without the zero start.

```sh
lake build CollatzAnalysis.FirstExceptions
lake env leanchecker -v CollatzAnalysis.FirstExceptions
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Surviving words

The namespace `CollatzAnalysis.Survival` uses odds $z=p/(1-p)$
for sampling parity words. See the [report](../research_report/surviving_words.md)
and [Chapter 19](../lean/book/Chapter19.html).

* `WordPacking` counts words by the prefix, the winning rival and
  a bounded suffix tag from core Lean. `WalkRisk` and `WalkTilt`
  estimate the affine correction and the mass at small scores.
* `transfer` in `FadingWeights` turns
  a lower bound on two successive geometric averages into a bound
  on every term of a nonincreasing sequence. `PositiveDrift` and
  `CriticalDrift` give the threshold, including the case of zero mean.
* `PrefixLimit` passes a uniform limit through any prefix-closed
  test. `squared_share` in `LiveHeights`
  identifies the limiting fraction of the sum of squares carried
  by distinct winning heights. `share_bounds` puts it in
  $(1/80,81/100]$. The finite enumeration in the report is separate.

```sh
lake build CollatzAnalysis.LiveHeights
lake env leanchecker -v CollatzAnalysis.WordPacking CollatzAnalysis.WalkRisk CollatzAnalysis.WalkTilt CollatzAnalysis.FadingWeights CollatzAnalysis.PositiveDrift CollatzAnalysis.CriticalDrift CollatzAnalysis.PrefixLimit CollatzAnalysis.LiveHeights
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## First meetings

For parity words with independent rise probability $p>\log_3 2$,
$0<p<1$, fix two rise counts and a signed offset. The sum of
geometric means of the weights of pairs first meeting after
$n$ steps is at most $2\rho^n$ with $\rho<1$ independent of
the three data. See the [report](../research_report/late_rivals.md)
and [guide](../guide/late_rivals.md) for the passage to
first losses and the limiting winning probability.

* `ExitMark`, `PairPrices` and `PairBarrier` construct a weight
  whose average contracts strictly for both possible parity
  comparisons. See `pay_match` and `pay_mismatch`.
* `PairLabel`, `PairMass` and `SquarePrice` apply that estimate
  to first meetings. See `Survival.first_meet_exp` and
  `Survival.square_meeting` for the uniform and explicit bounds.

* `LossByTime` pays for large savings, `AlignedCount` for small ones.
  `SavingSplit` combines the bounds. `GeometricTail` proves
  `tail_sequence` at any natural degree and `exponential_error`.
* `SquareTail` and `WinningBits` give a computable integer
  approximation for the limiting share of squared heights, with
  error at most $2^{-k}$ after scaling down by $2^k$.
* `LossSeries` uses `ComplexLimits` for the locally uniform sum
  of the first loss polynomials. See `survival_analytic` and
  `not_analytic_threshold`. The general algorithm for derivatives
  in the report is written.

```sh
lake build CollatzAnalysis.WinningBits CollatzAnalysis.LossSeries
lake env leanchecker -v CollatzAnalysis.ExitMark CollatzAnalysis.PairPrices CollatzAnalysis.PairBarrier CollatzAnalysis.PairLabel CollatzAnalysis.PairMass CollatzAnalysis.SquarePrice CollatzAnalysis.LossByTime CollatzAnalysis.AlignedCount CollatzAnalysis.SavingSplit CollatzAnalysis.GeometricTail CollatzAnalysis.SquareTail CollatzAnalysis.LossSeries CollatzAnalysis.WinningBits
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## The critical bias

At $p=\log_3 2$ the log multiplier has mean zero. The probability
of winning against all arrivals by time $n$ is bounded above and
below by positive multiples of $1/\sqrt n$ for every $n\ge1$.
The [guide](../guide/critical_words.md) explains the result and
the [report](../research_report/critical_words.md) gives the bounds.

* `CriticalScore` and `LowVisits` prove that the expected
  winning credit decreases and that the cost of low scores
  before leaving the ballot set is summable.
* `CriticalBudget` bounds the expected cost of the affine offset
  with the same credit. `ScorePacking` transfers that credit
  to winners. `spread_transfer` in `SeriesTransfer` (in the namespace
  `CollatzAnalysis.Survival`) removes the two delays.
  `PositiveReserve` proves `reserve_pos`.
* `CriticalUpper` keeps a quadratic term in the exponential
  estimate. `CriticalVariance` and `CriticalOrder` use the
  surviving second moment for the opposite bound. The theorem
  `critical_order` assumes only positive odds and zero drift.

```sh
lake build CollatzAnalysis.CriticalOrder
lake env leanchecker -v CollatzAnalysis.CriticalScore CollatzAnalysis.LowVisits CollatzAnalysis.CriticalBudget CollatzAnalysis.ScorePacking CollatzAnalysis.SeriesTransfer CollatzAnalysis.PositiveReserve CollatzAnalysis.CriticalUpper CollatzAnalysis.CriticalVariance CollatzAnalysis.CriticalOrder
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Waiting for a first loss

[Chapter 20](../lean/book/Chapter20.html) and the
[proof map](../research_report/critical_words.md#the-exact-constant)
now include the exact coefficient and two consequences for timing.

* `WinningSlope` computes the derivative of the finite winning
  probability at critical bias and its limit as time increases.
* `DiscountScore` and `DiscountSeries` stop an exponential
  average when a word first loses. `CriticalTilt` gives the
  resulting square root singularity of the generating function.
* `SeriesSamples`, `GaussianPolys`, `IntervalPolys`, `RootPartial`
  and `RootDensity` prove a special case of Karamata's theorem
  and monotone density (`root_tauberian`). `SeriesIntegrals`
  imports the Gaussian integral and polynomial approximation.
* `CriticalConstant` gives `critical_exact` and `mean_score`.
  `LossClock` proves `loss_certain`, `mean_loss_infinite` and
  `continued_survival`. These are sums and ratios of word
  probabilities. They impose no hypothesis about the parities
  of a given integer.

```sh
lake build CollatzAnalysis.LossClock
lake env leanchecker -v CollatzAnalysis.WinningSlope CollatzAnalysis.DiscountScore CollatzAnalysis.DiscountSeries CollatzAnalysis.CriticalTilt CollatzAnalysis.SeriesSamples CollatzAnalysis.GaussianPolys CollatzAnalysis.IntervalPolys CollatzAnalysis.RootPartial CollatzAnalysis.RootDensity CollatzAnalysis.CriticalConstant CollatzAnalysis.LossClock CollatzAnalysis.SeriesIntegrals
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Powers of winning heights

The [report](../research_report/height_powers.md) and
[guide](../guide/height_powers.md) compare all heights at a single
time with those carrying a winning path.

* `LateTest` proves `conditional_limit` for any test inherited
  by prefixes whose probability changes by a vanishing fraction
  over every fixed delay. See `conditional_source` and
  `conditional_endpoint` even at critical bias.
* `UnitPowers` passes from uniformity to all positive powers
  using the area under the tail probability (`power_error`).
* `ColumnPowers` identifies the two actual sums and proves
  `full_moment` and `share_ratio`. `PowerThreshold` proves
  `subcritical_column`, `threshold_column`, `positive_column`
  and the example `root_column`.

```sh
lake build CollatzAnalysis.PowerThreshold
lake env leanchecker -v CollatzAnalysis.LateTest CollatzAnalysis.UnitPowers CollatzAnalysis.ColumnPowers CollatzAnalysis.PowerThreshold
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## How many copies of a winning word?

[PolynomialCopies](CollatzAnalysis/PolynomialCopies.lean)
uses `RhinTwo` from [Rhin](CollatzAnalysis/Rhin.lean) explicitly.
The reversed estimate `reverse_gap` applies when the power of
three is larger. Then `polynomial_copies` gives a universal
table of $(2+n^{14})2^n$ rows. See the
[guide](../guide/first_winners.md) and
[proofs](../research_report/first_winners.md).
The elementary table and exact minimum at 19 are in
[core Lean](../lean/Collatz/CopyGap.lean) without this hypothesis.

```sh
lake build CollatzAnalysis.PolynomialCopies
lake env leanchecker -v CollatzAnalysis.PolynomialCopies
```

## When the earlier ratio stops changing

[The proof](../research_report/ratio_law.md) studies the best
strictly earlier multiplier relative to the winner's. The
[guide](../guide/ratio_law.md) works out the first 19 steps from 239.

* `RivalCount` and `ChangeCost` prove `change_bound`. A change can
  be a first loss or an improvement while still winning.
* In `FixedRatio` the theorem `Survival.frozen_error`
  bounds the chance of any future change using limits of
  probabilities on finite words. `RatioTests` gives `always_frozen`
  and `uniform_error` for every test in the unit interval.
* `RatioAtoms` gives `candidate_count`, `test_clip`, `atoms_total`
  and `live_atom`. The last proves that a ratio below one has
  positive mass at positive drift. These are finite-law limits.
  Identifying them with events on an infinite independent bit
  sequence uses continuity of probability from above.

```sh
lake build CollatzAnalysis.RatioAtoms
lake env leanchecker -v CollatzAnalysis.RivalCount CollatzAnalysis.ChangeCost CollatzAnalysis.FixedRatio CollatzAnalysis.RatioTests CollatzAnalysis.RatioAtoms
```

## Partial periods and hidden records

[The report](../research_report/corner_records.md) and
[guide](../guide/corner_records.md) separate sums from extremes.
[CutError](CollatzAnalysis/CutError.lean) proves `restore`,
`prediction_count` and `prediction_error`.
[CutScale](CollatzAnalysis/CutScale.lean) proves `scaled_strip`
for arbitrary sequences with a positive lower bound on the number
of periods. [HiddenRecords](CollatzAnalysis/HiddenRecords.lean)
applies the coordinated climb theorem to exclude a predicted
all-time record in its smallest table outside an exceptional set
of $O(X^{287/320})$ bit lengths below $X$.

```sh
lake build CollatzAnalysis.HiddenRecords CollatzAnalysis.CutScale
lake env leanchecker -v CollatzAnalysis.HiddenRecords CollatzAnalysis.CutError CollatzAnalysis.CutScale
```

## The power sum of discoveries at one time

[Chapter 22](../lean/book/Chapter22.html) includes the integer
bijection and an example with two and a half periods.
[The proof](../research_report/discovery_mean.md) and
[guide](../guide/discovery_mean.md) explain the passage to a limit.

* [CopyGrid](CollatzAnalysis/CopyGrid.lean) gives the exact
  predicted sum at arbitrary cutoffs (`CollatzAnalysis.Survival.grid_identity`).
* [GridCount](CollatzAnalysis/GridCount.lean),
  [CutCurve](CollatzAnalysis/CutCurve.lean) and
  [GridPowers](CollatzAnalysis/GridPowers.lean) control every
  positive power using two cuts on a shifted grid.
* [MovingGrid](CollatzAnalysis/MovingGrid.lean) separates the
  late ratio error from endpoint mixing.
  [DiscoveryMean](CollatzAnalysis/DiscoveryMean.lean) gives
  `discovery_limit`, `first_positive`, `first_zero`, `finite_anti`
  and `first_rate` for the limiting constant. The exponential
  rate is for the finite integral means.

```sh
lake build CollatzAnalysis.DiscoveryMean
lake env leanchecker -v CollatzAnalysis.CopyGrid CollatzAnalysis.GridCount CollatzAnalysis.CutCurve CollatzAnalysis.GridPowers CollatzAnalysis.MovingGrid CollatzAnalysis.DiscoveryMean
```

## Adding all the columns

[The report](../research_report/discovery_sums.md) and
[guide](../guide/discovery_sums.md) explain the normalization.
[WideLayer](CollatzAnalysis/WideLayer.lean) controls the error
for any one column by the reciprocal of the number of binary
periods. [BackwardSum](CollatzAnalysis/BackwardSum.lean)
gives the reusable `weighted_backward` lemma.
[WholeComparison](CollatzAnalysis/WholeComparison.lean)
applies it in `CollatzAnalysis.Survival.table_comparison` for
every fixed positive exponent.

[GrowingTotal](CollatzAnalysis/GrowingTotal.lean) proves
`total_above`, `through_fraction` and `last_fifth`.
[PowerPrimitive](CollatzAnalysis/PowerPrimitive.lean)
estimates sums at fixed depth. [ProfileIdentity](CollatzAnalysis/ProfileIdentity.lean)
uses that estimate to prove `profile_series` at every depth.
Its `square_total` and `cube_profile` give the limits from
[Chapter 14](../lean/Collatz/PowerLimit.lean) for the core
definitions. The joint normal fluctuations still have a
[written proof](../research_report/power_limit.md#the-clock-and-the-height-together).

[CalibratedSlope](CollatzAnalysis/CalibratedSlope.lean)
proves `first_slope` and `tail_by_discovery`.
[ColumnIntercept](CollatzAnalysis/ColumnIntercept.lean)
gives `total_intercept` with the model error in `intercept_rate`.
[RejectionDate](CollatzAnalysis/RejectionDate.lean) identifies
twice the constant as a first moment in `rejection_moment`.
The general sequence bound in
[DiscountTail](CollatzAnalysis/DiscountTail.lean) supplies the
lower powers in [BelowOne](CollatzAnalysis/BelowOne.lean),
especially `total_tail`.

```sh
lake build CollatzAnalysis.RejectionDate CollatzAnalysis.BelowOne
lake env leanchecker -v CollatzAnalysis.WideLayer CollatzAnalysis.BackwardSum CollatzAnalysis.WholeComparison
lake env leanchecker -v CollatzAnalysis.GrowingTotal CollatzAnalysis.PowerPrimitive CollatzAnalysis.ProfileIdentity
lake env leanchecker -v CollatzAnalysis.CalibratedSlope CollatzAnalysis.ColumnIntercept CollatzAnalysis.RejectionDate CollatzAnalysis.DiscountTail CollatzAnalysis.BelowOne
```

## When does the least start maximize the multiplier?

[BinaryMinimum](CollatzAnalysis/BinaryMinimum.lean) proves
`CollatzAnalysis.Survival.binary_copy` and `shift_loss_exact`
at each deadline, using the core [gap comparison](../lean/Collatz/GapContest.lean).
The early visit theorem `early_minimum` also works if the
least start gets there before the deadline.
The bounds for starts of size at least $2^n$ are unconditional.
Only `polynomial_minimum` and `early_polynomial` take
`RhinTwo` as a hypothesis.
See [the report](../research_report/one_binary.md).

```sh
lake build CollatzAnalysis.BinaryMinimum
lake env leanchecker -v CollatzAnalysis.BinaryMinimum
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
```

## Exceptional cylinders

[GapBelow](CollatzAnalysis/GapBelow.lean) proves
`CollatzAnalysis.Survival.power_below` using Marshall's
effective bound, a verified rational approximation and
a kernel check at small exponents. This discharges
`Collatz.Multiplier.GapBelow`. [ExceptionMass](CollatzAnalysis/ExceptionMass.lean)
proves the source cutoff and the mass bound for shortcut
words. [OddMass](CollatzAnalysis/OddMass.lean) proves
`odd_once`, `odd_mass_bound`, `odd_mass_decay` and
`odd_mass_little` with the normalized weight on odd
starts. See [the report](../research_report/odd_visitors.md)
for the comparison with manuscripts 152 and 167.

```sh
lake build CollatzAnalysis.GapBelow CollatzAnalysis.ExceptionMass CollatzAnalysis.OddMass
lake env leanchecker -v CollatzAnalysis.GapBelow CollatzAnalysis.ExceptionMass CollatzAnalysis.OddMass
```

## From first drops to inverse error

[ErrorRange](CollatzAnalysis/ErrorRange.lean) imports the
[core bound](../lean/Collatz/ErrorMaximum.lean) and the
coefficient search in [ScoreRanges](CollatzAnalysis/ScoreRanges.lean).
`CollatzAnalysis.Survival.error_range` bounds the inverse
error by the tag of the last rise rule through step
10,439,860,590, assuming `Comparison.SmallStartCST`.
The [exact maximum at 51](../lean/Collatz/RowReturn.lean)
is a separate unconditional result in core Lean.

```sh
lake build CollatzAnalysis.ErrorRange
lake env leanchecker -v CollatzAnalysis.ErrorRange
```

## The rotation bound for inverse errors

[Chapter 29](../lean/book/Chapter29.html) and the
[report](../research_report/error_law.md) describe the bound.
[NearTurns](CollatzAnalysis/NearTurns.lean) and
[TurnMean](CollatzAnalysis/TurnMean.lean) prove the rotation
estimate uniformly over all phases. [WholeWeights](CollatzAnalysis/WholeWeights.lean)
and [TurnGap](CollatzAnalysis/TurnGap.lean) compare each
suffix multiplier with the best one. [ErrorLaw](CollatzAnalysis/ErrorLaw.lean)
proves `uniform_inverse_error` with no return hypothesis,
and `last_limit` and `low_limit` for the two word costs.
[ErrorShape](CollatzAnalysis/ErrorShape.lean) proves
`shape_iff` for any sequence of visits from the minimum.
[WorstGrowth](CollatzAnalysis/WorstGrowth.lean) gives
`worst_rate`, `linear_needs_rows` and the matching limit
`tight_along` on any sequence of winning deadlines.
The last statement assumes such a sequence is supplied.
The other results above are unconditional. None of these
modules imports the separate native check.

```sh
lake build CollatzAnalysis.WorstGrowth
lake env leanchecker -v CollatzAnalysis.NearTurns CollatzAnalysis.TurnMean CollatzAnalysis.WholeWeights CollatzAnalysis.TurnGap CollatzAnalysis.ErrorLaw CollatzAnalysis.ErrorShape CollatzAnalysis.WorstGrowth
```

## Starting size and inverse errors

[Chapter 30](../lean/book/Chapter30.html) and
[the report](../research_report/table_margin.md) compare
polynomial tables with the worst error over all sizes.
[CutRank](CollatzAnalysis/CutRank.lean) recovers mechanical
blocks by their rank. [BlockEdits](CollatzAnalysis/BlockEdits.lean)
and [EditWeights](CollatzAnalysis/EditWeights.lean) give the
general `edit_size` bound on sequences near a rounded affine
line. [BlockStates](CollatzAnalysis/BlockStates.lean) applies
it to a first visit from the least start. [TableSize](CollatzAnalysis/TableSize.lean)
gives `polynomial_table` and `needs_large_inputs`.
[FiniteMargin](CollatzAnalysis/FiniteMargin.lean) uses
[BinaryMinimum](CollatzAnalysis/BinaryMinimum.lean) to prove
`all_margins` and `largest_through` without external inputs.
The correction rows in `polynomial_patch` are fixed through
the final deadline. Use the pinned toolchain from this directory.

```sh
lake build CollatzAnalysis.FiniteMargin
lake env leanchecker -v CollatzAnalysis.CutRank CollatzAnalysis.BlockEdits CollatzAnalysis.EditWeights CollatzAnalysis.BlockStates CollatzAnalysis.TableSize CollatzAnalysis.FiniteMargin
```

## Predictable changes of the next bit

[PredictableFlips](CollatzAnalysis/PredictableFlips.lean)
gives the finite binary tree inequality `Trial.bound` with
a charge for conditioning. It proves the two sets of numerical
bounds used in [the construction](../research_report/bounded_winners.md).
The choice of events, block distributions, use of the Lovász
local lemma and dimension estimate remain [NoLean].

```sh
lake build CollatzAnalysis.PredictableFlips
lake env leanchecker -v CollatzAnalysis.PredictableFlips
```

## Summing over odd depths

[VisitorSize](CollatzAnalysis/VisitorSize.lean) proves
a cutoff in the number of falls for a winning word to
be strict, with no external hypothesis. The separate
polynomial cutoff assumes `RhinTwo`.
[VisitorSeries](CollatzAnalysis/VisitorSeries.lean)
proves the general array lemma `column_deadlines`
and the unconditional series and limit for odd
classes in `odd_series_total`. [Argument](../research_report/visitor_sum.md)

```sh
lake build CollatzAnalysis.VisitorSize CollatzAnalysis.VisitorSeries
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
lake env leanchecker -v CollatzAnalysis.VisitorSize CollatzAnalysis.VisitorSeries
```

## The time a competing row saves

[LongLeads](CollatzAnalysis/LongLeads.lean) applies the
earlier power bounds to the [order of competing visits](../research_report/shared_dates.md).
The results `uniform_leads` and `large_leads` are
unconditional. The latter uses arbitrarily large scales.
The power bound at every scale (`rhin_leads`) assumes
`RhinTwo`.

```sh
lake build CollatzAnalysis.LongLeads
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
lake env leanchecker -v CollatzAnalysis.LongLeads
```

## Detecting convergence from inverse estimates

[CycleSpacing](CollatzAnalysis/CycleSpacing.lean) combines
the [core count](../lean/Collatz/MovingRow.lean) with
`CyclePair.price`, `Cofactor.distance` and the kernel prefix
through $2^{20}$. Any period avoiding one with every value
at least $2^k$ exceeds $10(2k+5)$. This is enough to prove
that $5x+1$ consecutive exact estimates on a trajectory
from $x>0$ force a visit to one in that interval. See
[the proof](../research_report/exact_inverse.md).

```sh
lake build CollatzAnalysis.CycleSpacing
lake env leanchecker -v CollatzAnalysis.CycleSpacing
```

[CutoffWidth](CollatzAnalysis/CutoffWidth.lean) applies
`above_period` from [FiniteMargin](CollatzAnalysis/FiniteMargin.lean)
to the extra rows needed for a table. The cost can only decrease
on the first binary shift, then repeats. The second block alone
decides whether an allowance fails arbitrarily far out.
[Chapter 40](../lean/book/Chapter40.html) · [Report](../research_report/extra_rows.md)

```sh
lake build CollatzAnalysis.CutoffWidth
lake env leanchecker -v CollatzAnalysis.CutoffWidth
```

[RunDensity](CollatzAnalysis/RunDensity.lean) turns uniform
block counts into natural density one (`typical_of_blocks`).
For runs of any fixed length of at least three starting at the
first possible missed record, almost all cutoffs have no such
run. Almost all bit lengths have some such cutoff. Both limits
use `Typical` from [Density](CollatzAnalysis/Density.lean).
[Chapter 41](../lean/book/Chapter41.html) · [Report](../research_report/missed_runs.md)

```sh
lake build CollatzAnalysis.RunDensity
lake env leanchecker -v CollatzAnalysis.RunDensity
```

## Counting small cycle values

[GridSum](CollatzAnalysis/GridSum.lean) estimates the balanced
word by a geometric sum. [LiftEstimate](CollatzAnalysis/LiftEstimate.lean)
changes the starting point to allow a different shift at each
value. [GridScale](CollatzAnalysis/GridScale.lean) handles common
factors in the counts. [GridValues](CollatzAnalysis/GridValues.lean)
counts different values. See [GridCase](CollatzAnalysis/GridCase.lean)
and [GridHits](CollatzAnalysis/GridHits.lean) for the first ratio,
[ShortValues](CollatzAnalysis/ShortValues.lean) for the three
possible pairs, and the [proof map](../research_directions/landing-period-2026-12-13/FREQUENCY.md).
These estimates use no native check. `Grid.sparse75` explicitly
assumes further interval coverage. [GridWeight](CollatzAnalysis/GridWeight.lean)
gives a stronger criterion for gaps in several bands. [LocalLength](CollatzAnalysis/LocalLength.lean)
proves the unconditional bounds of 14,187 shortcut and 23,138 ordinary
steps using the existing kernel proof through $2^{22}$. The first
build of that interval proof can take longer than the estimates.

```sh
lake build CollatzAnalysis.GridWeight
lake build CollatzAnalysis.LocalLength
lake env lean CheckGrid.lean | diff -u grid_verification.txt -
lake env lean CheckWeight.lean | diff -u weight_verification.txt -
lake env lean CheckLocalLength.lean | diff -u local_length_verification.txt -
lake env leanchecker -v CollatzAnalysis.GridSum CollatzAnalysis.GridCase CollatzAnalysis.LiftEstimate CollatzAnalysis.GridHits
lake env leanchecker -v CollatzAnalysis.GridScale CollatzAnalysis.GridValues CollatzAnalysis.ShortValues
lake env leanchecker -v CollatzAnalysis.GridWeight CollatzAnalysis.LocalLength
```

## Bounds without an external interval

[FromDrop32](CollatzAnalysis/FromDrop32.lean) uses one native check,
[the verified interval through $2^{32}$](../lean/Collatz/DropNative.lean).
[DropLength32](CollatzAnalysis/DropLength32.lean) gives at least
125,743 shortcut steps and 79,335 odd inputs, hence 205,078 ordinary
steps. [DropVisits32](CollatzAnalysis/DropVisits32.lean) gives at least
33 returns to $20\bmod27$ without additional tree checks.
The [implications at a minimum](from_drop32_verification.txt)
use only standard axioms. See the
[calculations](../research_report/local_periods.md#two-thresholds-for-33-visits).

```sh
lake build CollatzAnalysis.FromDrop32
lake env lean CheckFromDrop32.lean | diff -u from_drop32_verification.txt -
lake env leanchecker -v CollatzAnalysis.SmallGap CollatzAnalysis.DropLength32 CollatzAnalysis.DropVisits32 CollatzAnalysis.FromDrop32
```

Use [Periods17](CollatzAnalysis/Periods17.lean) for the theorem
with just the standard axioms and [Periods23](CollatzAnalysis/Periods23.lean)
for the stronger bound with one native check. Both reuse the
existing kernel proof through $2^{22}$. Its initial build is
longer than the new individual modules. The [small table](../lean/Collatz/SmallPlan.lean)
is separate from the [computation](../lean/Collatz/SmallTrees.lean).

```sh
lake build CollatzAnalysis.Periods17
lake build CollatzAnalysis.Periods23
lake env lean CheckLocalPeriods.lean | diff -u local_periods_verification.txt -
lake env leanchecker -v CollatzAnalysis.PlanPrice CollatzAnalysis.SmallGap
lake env leanchecker -v CollatzAnalysis.Periods17 CollatzAnalysis.Periods23
```

[Proof map and independent checks](../research_directions/landing-period-2026-12-13/LOCAL.md).
Kernel replay can recheck a proof using a native axiom but
does not remove the trust in that axiom.

## How many visits?

[VisitPrice](CollatzAnalysis/VisitPrice.lean) proves
`Lap.ninety` at minimum $2^{71}$ without any tree check.
[RestartCost](CollatzAnalysis/RestartCost.lean) proves `Lap.ninety_six`
at the same minimum given `Windows.Remaining`. The versions for all
nontrivial landing periods are `Lap.periods90` and `Lap.periods96`.
[LongPeriods](CollatzAnalysis/LongPeriods.lean) gives `Lap.ninety_eight`
and `Lap.periods98` with the separate `Windows.Long.Remaining`.
The three transfers take `LapPeriod.Below (2^71)` as the interval hypothesis.
See the [argument and proof map](../research_directions/landing-period-2026-12-13/ACCOUNT.md)
and [two external checks](../research_directions/landing-period-2026-12-13/ACCOUNT.md#reproducing-the-check-for-98-nolean).
The axiom logs concern the implications. They leave the interval
and the specified tree checks explicit.

```sh
lake build CollatzAnalysis.RestartCost
lake env lean CheckVisitPrice.lean | diff -u visit_price_verification.txt -
lake env leanchecker -v CollatzAnalysis.LapList CollatzAnalysis.CountCuts CollatzAnalysis.BasicAccount
lake env leanchecker -v CollatzAnalysis.CutPrices CollatzAnalysis.VisitPrice CollatzAnalysis.RestartCost
lake build CollatzAnalysis.LongPeriods
lake env lean CheckLongPeriods.lean | diff -u long_periods_verification.txt -
lake env leanchecker -v CollatzAnalysis.LongPeriods
```

## A sharp logarithmic correction between landings

[LogCut](CollatzAnalysis/LogCut.lean) proves the logarithmic form
and its optimality. [ShortLap](CollatzAnalysis/ShortLap.lean) sums
the estimate on a cycle to obtain [two lower bounds on visits for
short periods](../research_report/return_charge.md).

```sh
lake build CollatzAnalysis.ShortLap
lake env lean CheckLogCut.lean | diff -u log_cut_verification.txt -
lake env leanchecker -v CollatzAnalysis.LogCut CollatzAnalysis.ShortLap
```

## A separate target for the logarithm estimate

[Marshall’s Gelfond proof](CollatzAnalysis/Gelfond/README.md)
supplies the large-period estimate used in the
[cycle bound](../research_report/cycle_bound.md). Our
[application](CollatzAnalysis/LandingLog.lean) proves `large_gap`
and `period_lt` without `RhinTwo`. The latter takes two coarse
inequalities about cycle minima as hypotheses. Use
`lake build CollatzAnalysis.LandingLog` and
`lake env lean CheckLandingLog.lean`. The [replay instructions](CollatzAnalysis/Gelfond/README.md#reproduction)
include the full list of modules and [the axiom queries](landing_log_verification.txt).
[NoRepeat.lean](CollatzAnalysis/NoRepeat.lean) also eliminates the
logarithm hypothesis from the power gap and the product theorem for
pairs of landings. Run `lake build CollatzAnalysis.NoRepeat` then
`lake env lean CheckNoRepeat.lean` for [the second set of checks](no_repeat_verification.txt).
The default build stays independent of these optional targets.

## Inverse words and short cycle counts

[Suffix](CollatzAnalysis/Suffix.lean) compares the whole multiplier
with the effects of discarding a prefix. [Cofactor](CollatzAnalysis/Cofactor.lean)
proves the two tests for a prescribed word, including the congruence.
[CyclePair](CollatzAnalysis/CyclePair.lean) uses only the assumption
on the minimum to isolate three possible pairs of step and odd counts
before a threshold. The odd-count premise in `transfer` is explicit.
See the [guide](../guide/inverse_word.md) and [report](../research_report/inverse_word.md).

```sh
lake build CollatzAnalysis.Cofactor CollatzAnalysis.CyclePair
lake env lean CheckCofactor.lean | diff -u cofactor_verification.txt -
lake env lean CheckCyclePair.lean | diff -u cycle_pair_verification.txt -
lake env leanchecker -v CollatzAnalysis.Suffix CollatzAnalysis.Cofactor CollatzAnalysis.CyclePair
```

## Counting after the first period

[StreamBound](CollatzAnalysis/StreamBound.lean) bounds the size of the
direct correction to the [rank count](../research_report/stream_search.md)
using the existing `Suffix.long_gap`. Its three theorems are included
in [the clock audit](clock_verification.txt). They have no external
hypothesis on logarithms or stopping times.

~~~sh
lake build CollatzAnalysis.StreamBound
lake env lean CheckClocks.lean | diff -u clock_verification.txt -
lake env leanchecker -v CollatzAnalysis.StreamBound
~~~

## What is checked

[Forms.lean](CollatzAnalysis/Forms.lean) isolates one external input,
`SubspaceAtTwo : Prop`. It is the rational Subspace Theorem with a
single linear combination at the place 2. The local-product calculation
and reference are in [the written argument](../research_directions/word-growth-2026-12-13/BOUNDED.md#2-the-arithmetic-step).
The finite list of exceptional relations may include relations solely
among the smaller coordinates. The proof of `separated_budget` eliminates
one variable at a time in that case. The dimension, coefficients and
requested precision are fixed before the cutoff is chosen.
`list_budget` specializes to sums with a bounded number of terms.
Both take the theorem as an **explicit argument**. No global axiom
is introduced. Float or real logarithms are unnecessary for this step.

[Columns.lean](CollatzAnalysis/Columns.lean) imports the elementary
[piece construction](../lean/Collatz/VisitPieces.lean) directly.
It checks the arithmetic of all the correction terms and proves
that they are relatively small for all sufficiently large endpoints.
The finite bound `chain_budget` combines these steps with `list_budget`.

[Visits.lean](CollatzAnalysis/Visits.lean) completes the upper bound
on the actual shortcut and landing maps under that single hypothesis.
`visits_refined` retains the valuation, self-step and duration estimates.
`bounded_visits` lets the stopping time vary arbitrarily.
`fixed_landings` applies to the iterated first return and `many_visits`
rules out every fixed visit budget for a fixed extra exponent.

[Scale.lean](CollatzAnalysis/Scale.lean) takes real logarithms of
the explicit lower bounds at a prescribed second landing.
[Greedy.lean](CollatzAnalysis/Greedy.lean) defines the minimum for
a fixed number of returns and its greedy analogue, and proves the
upper exponent and both kinds of lower bound from
[the shortest-path examples](../research_directions/word-growth-2026-12-13/SHORTEST.md).
Only the upper exponent uses `SubspaceAtTwo`.

[Heights.lean](CollatzAnalysis/Heights.lean) proves the two sharp
real-power bounds for a single landing and all equality cases.
`pure_power_iff` proves the exact change at depth three for inverse
optimization. These theorems need no external hypothesis.

[Cost.lean](CollatzAnalysis/Cost.lean) proves the uniform
[fall bound and two-thirds gap](../research_directions/word-growth-2026-12-13/COST.md).
The proof is by induction on the actual first-return time and
uses no outside hypothesis.

[Family.lean](CollatzAnalysis/Family.lean) imports
[Extremal.lean](../lean/Collatz/Extremal.lean). It identifies
every equality case, proves unboundedness for each prescribed
positive fall count and shows that two thirds is optimal even for
three falls alone.

[Rhin.lean](CollatzAnalysis/Rhin.lean) takes a second, independent
input `RhinTwo` for a different question. It proves the separation
of powers in the earlier report using the [finite verification](../lean/Collatz/PowerGap.lean)
and rules out adjacent perfect returns. See the [derivation and citation](../research_directions/word-growth-2026-12-13/PAIR.md).

[Positive.lean](CollatzAnalysis/Positive.lean) states a more general
instance `SubspaceHeight` of the same Subspace Theorem. It implies
`SubspaceAtTwo`. The proof of `positive_budget` eliminates exceptional
relations without requiring the first summand to dominate.
[Sparse.lean](CollatzAnalysis/Sparse.lean) uses the [shared expansion
arithmetic](../lean/Collatz/Sums.lean) for new bounds on the growth
of starting values with few digits and on the next excursions after
a large landing. See [the proof and scope](../research_directions/word-growth-2026-12-13/SPARSE.md).

[Words.lean](CollatzAnalysis/Words.lean) uses the same
`SubspaceHeight` for the cost of a parity word. It drops the
visit restriction, including in [the interval bound](../research_directions/word-growth-2026-12-13/WORD_COST.md).

Read [the statements and axiom checks](verification.txt) together.
A parameter of a theorem appears in its type, outside the list reported
by `#print axioms`. The checks do not supply that parameter.

[Bucket](CollatzAnalysis/Bucket.lean), [Variance](CollatzAnalysis/Variance.lean)
and [Shift](CollatzAnalysis/Shift.lean) count simultaneous hits of
a bin, control the exceptional set and remove the auxiliary shift.
[Trials](CollatzAnalysis/Trials.lean) turns that count into actual
starts. See [the unconditional theorem](../research_directions/word-growth-2026-12-13/HASH.md).

[Spaced](CollatzAnalysis/Spaced.lean) and [Binomial](CollatzAnalysis/Binomial.lean)
count families with controlled falls. [Supply](CollatzAnalysis/Supply.lean)
proves the finite tradeoff and [Density](CollatzAnalysis/Density.lean)
the power saving up to every sufficiently large cutoff.
[Excursions](CollatzAnalysis/Excursions.lean) proves the gains at
individual starts and for the fixed-time maximum. See
[the four parameter choices](../research_directions/word-growth-2026-12-13/DENSITY.md).

[Progressions](CollatzAnalysis/Progressions.lean) and [Residues](CollatzAnalysis/Residues.lean)
prescribe all initial classes modulo any odd modulus in the stated range.
[Returning](CollatzAnalysis/Returning.lean) specializes to both ends in
the section. [IndexGains](CollatzAnalysis/IndexGains.lean) checks the
[gains on the index map](../research_directions/word-growth-2026-12-13/INDEX.md),
including the direct formulation `index_records`.

The same starts satisfy the [equal-balance comparisons](../research_directions/word-growth-2026-12-13/SECOND.md).
Look for `Padded.Least` in `Excursions` and `Padded.FirstThree`
in `Returning`. The comparison itself is in the fast project.

## Reproduce

From this directory with the checked-in manifest, populate the package
cache and build. The optional list of modules avoids fetching all of
Mathlib's precompiled files.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics \
  Mathlib.Analysis.SpecialFunctions.Log.Base \
  Mathlib.Analysis.SpecialFunctions.Stirling \
  Mathlib.Tactic.Linarith \
  Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Positivity \
  Mathlib.Tactic.GCongr \
  Mathlib.Tactic.Ring \
  Mathlib.Tactic.NormNum \
  Mathlib.Data.Nat.Choose.Bounds \
  Mathlib.NumberTheory.Padics.PadicVal.Basic
lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) produces the checked-in verification output.
For the fast development alone use `cd ../lean` and its usual commands.
The HTML reader includes direct disclosures for selected Mathlib
statements and proofs. Its generator reads the source files directly
and does not run either compiler.

## Detecting a wrap on a cycle of any length

[Chapter 1A](../lean/book/Chapter01A.html) concerns unsigned
arithmetic. [WrapSeparation](CollatzAnalysis/WrapSeparation.lean)
proves that an overflowing 64-bit cycle has parity multiplier
above one. The [proof](../research_report/wrap_multiplier.md)
uses a small parity count, an injective assignment to pairs
of 32-bit parts and two rotations of a lap. Its
[31 queries](machine_verification.txt) distinguish the
arithmetic from uses of the earlier exact height certificate
`DropScan.checked32`. No other native check is used.

```sh
lake build CollatzAnalysis.WrapSeparation
lake env lean CheckMachine.lean | diff -u machine_verification.txt -
lake env leanchecker -v CollatzAnalysis.WrapResidues CollatzAnalysis.WrapHarmonic CollatzAnalysis.WrapPacking CollatzAnalysis.WrapRotation CollatzAnalysis.WrapWeights CollatzAnalysis.WrapLog CollatzAnalysis.WrapSeparation
```

## Bit 63 of the exact trajectory

[HighDigit](CollatzAnalysis/HighDigit.lean) discharges the
machine hypothesis in [Chapter 53](../lean/book/Chapter53.html).
Every exact $x\ge 2^{63}$ eventually shows bit 63. The
[six checks](high_digit_verification.txt) use only the native
axiom of `DropScan.checked32` in addition to standard Lean
axioms. `Machine.with_interval` separately takes a larger
interval as a parameter.

```sh
lake build CollatzAnalysis.HighDigit
lake env lean CheckHighDigit.lean | diff -u high_digit_verification.txt -
lake env leanchecker -v CollatzAnalysis.HighDigit
```

## Correction bounds from a prefix score

[ScoreMass](CollatzAnalysis/ScoreMass.lean), [ScoreBand](CollatzAnalysis/ScoreBand.lean)
and [ScorePack](CollatzAnalysis/ScorePack.lean) bound the total
weight of all flagged inputs. [ScorePotential](CollatzAnalysis/ScorePotential.lean),
[ScorePay](CollatzAnalysis/ScorePay.lean), [ScoreTail](CollatzAnalysis/ScoreTail.lean)
and [ScoreCharge](CollatzAnalysis/ScoreCharge.lean) bound the
reciprocal sum on one segment. [ScoreLog](CollatzAnalysis/ScoreLog.lean)
and [ScoreRecords](CollatzAnalysis/ScoreRecords.lean) give the
correction inequalities and the record-time consequences.
Among [56 queries](high_paths_verification.txt) only the
three [ScoreEscape](CollatzAnalysis/ScoreEscape.lean) corollaries
use native evaluation, via `DropScan.checked32`.

```sh
lake build CollatzAnalysis.ScoreEscape
lake env lean CheckHighPaths.lean | diff -u high_paths_verification.txt -
lake env leanchecker -v CollatzAnalysis.ScoreMass CollatzAnalysis.ScoreBand CollatzAnalysis.ScorePack CollatzAnalysis.ScorePotential CollatzAnalysis.ScorePay CollatzAnalysis.ScoreTail CollatzAnalysis.ScoreCharge CollatzAnalysis.ScoreLog CollatzAnalysis.ScoreRecords CollatzAnalysis.ScoreEscape
```

## A cost per overflow

[WideSign](CollatzAnalysis/WideSign.lean) applies the exact
segment bound from [ScoreRecords](CollatzAnalysis/ScoreRecords.lean)
at every word width of at least 63. [Six checks](wide_sign_verification.txt)
use the native height result from `DropScan.checked32`.

```sh
lake build CollatzAnalysis.WideSign
lake env lean CheckWideSign.lean | diff -u wide_sign_verification.txt -
lake env leanchecker -v CollatzAnalysis.WideSign
```

## The whole path before one

[UnitCost](CollatzAnalysis/UnitCost.lean) controls the
odd reciprocal sum on the high part with standard axioms.
[MiddleCost](CollatzAnalysis/MiddleCost.lean) uses the
two compiled calculations on exact arithmetic.
[WholeCost](CollatzAnalysis/WholeCost.lean) bounds the
error and [AllWidths](CollatzAnalysis/AllWidths.lean)
deduces the per-wrap and exact column results for every
width. See the [35 queries](whole_verification.txt).

```sh
lake build CollatzAnalysis.AllWidths
lake env lean CheckWhole.lean | diff -u whole_verification.txt -
lake env leanchecker -v CollatzAnalysis.UnitBand CollatzAnalysis.UnitPack CollatzAnalysis.UnitArc CollatzAnalysis.UnitCost CollatzAnalysis.SmallCost CollatzAnalysis.MiddleCost CollatzAnalysis.WholeCost CollatzAnalysis.AllWidths
```

## Heights and unsigned termination

[QuietHeight](CollatzAnalysis/QuietHeight.lean) closes the
hypothesis of the core [first-drop test](../lean/Collatz/QuietDrop.lean).
The general equivalences inherit both compiled exact checks.
The 64-bit versions need only `DropScan.checked32`.
The exact interval below $2^{63}$ is an explicit additional
premise of `with_exact_interval` alone. See the
[11 queries](quiet_height_verification.txt).

```sh
lake build CollatzAnalysis.QuietHeight
lake env lean CheckQuietHeight.lean | diff -u quiet_height_verification.txt -
lake env leanchecker -v CollatzAnalysis.QuietHeight
```
