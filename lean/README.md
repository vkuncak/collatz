# Collatz cycles and first returns in Lean 4

**Every nontrivial positive cycle visits a number congruent to 20 modulo 27.** A visit is enough. Other states on the cycle can lie outside this class. The ordinary cycle $1,4,2$ and its shortcut version $1,2$ avoid the class.

This is a formal proof of the hitting conclusion in [Monks, Monks, Monks and Monks, Theorem 6.4](https://arxiv.org/pdf/1204.3904v2#page=22). The proof below gives an explicit terminating search and a first-return map. No assumption that all positive inputs converge is used.

The optional [second Lake project](../lean-mathlib/README.md) imports
Mathlib for the analysis of growth. The ordinary build in this directory
stays independent of Mathlib.

## The minimum binary machine

[Chapter 64](book/Chapter64.html) computes any fixed number of steps on
both clocks. It proves that the reachable triples are exactly the listed
ones and that no smaller family of future functions can handle every
input prefix. [Report](../research_report/binary_transducers.md) and
[axiom check](stream_verification.txt). Run `lake build Collatz.StreamMinimum`
and `lake env lean CheckStream.lean` from this directory.

[Chapter 65](book/Chapter65.html) uses the first return on $83\bmod128$
to rule out every finite suffix list at an input cut. The
[report](../research_report/landing_transducers.md) explains how this
rules out finite transducers. Run `lake build Collatz.StreamCut` and
`lake env lean CheckStreamReturn.lean`. See the
[receipt](stream_return_verification.txt).

[Chapter 66](book/Chapter66.html) computes the exact intersection of
bounded-clause inductive invariants for avoiding multiples of three.
Run `lake build Collatz.StreamInvariant` and `lake env lean CheckStreamSafety.lean`.
See the [receipt](stream_safety_verification.txt).

[Chapter 67](book/Chapter67.html) minimizes the aligned binary tests
for the graph of each shortcut power. Run `lake build Collatz.StreamPairSize`
and `lake env lean CheckStreamPairs.lean`. See the [receipt](stream_pairs_verification.txt).

[Chapter 68](book/Chapter68.html) proves a gate lower bound, the
grouped transition and the drain bound. Run `lake build Collatz.StreamClock`
and `lake env lean CheckStreamHardware.lean`. See the [receipt](stream_hardware_verification.txt)
and the [circuit generator](../research_directions/binary-transducers-2026-12-16/hardware/README.md).

[Chapter 69](book/Chapter69.html) characterizes observational equivalence
in a carry component. Run `lake build Collatz.StreamLevels` and
`lake env lean CheckStreamObservations.lean`. See the [receipt](stream_observations_verification.txt).

[Chapter 70](book/Chapter70.html) determines when the low bits suffice for descent.
Run `lake build Collatz.StreamWidth` and `lake env lean CheckStreamBands.lean`.
See the [receipt](stream_bands_verification.txt) and the
[unconditional version](../lean-mathlib/CollatzAnalysis/StreamDrop.lean).

[Chapter 71](book/Chapter71.html) proves the composition rule and divide-and-conquer evaluation.
Run `lake build Collatz.StreamSensitive` and `lake env lean CheckStreamComposition.lean`.
See the [receipt](stream_composition_verification.txt).

[Chapter 72](book/Chapter72.html) proves the progression and infinite-path results.
Run `lake build Collatz.StreamFalsePath` and `lake env lean CheckStreamCoverage.lean`.
See the [receipt](stream_coverage_verification.txt) and the
[positive-index theorem](../lean-mathlib/CollatzAnalysis/StreamCoverage.lean).

[Chapter 73](book/Chapter73.html) characterizes grammar separators by coefficient stopping time.
Run `lake build Collatz.StreamSeparation` and `lake env lean CheckStreamSeparation.lean`.
See the [receipt](stream_separation_verification.txt).

[Chapter 74](book/Chapter74.html) uses an overshoot to shorten the next test.
Run `lake build Collatz.StreamSmall` and `lake env lean CheckStreamSettle.lean`.
See the [receipt](stream_settle_verification.txt) and the
[conditional bound on time to repetition](../lean-mathlib/CollatzAnalysis/StreamSettle.lean).

[Chapter 75](book/Chapter75.html) gives exact states for counting survivors in a full block.
Run `lake build Collatz.StreamStairs` and `lake env lean CheckStreamCounts.lean`.
See the [receipt](stream_counts_verification.txt) and the
[exact number of counts](../lean-mathlib/CollatzAnalysis/StreamCounts.lean).

[Chapter 76](book/Chapter76.html) decides survival on ordinary low bits and proves a lower bound on the storage of any streaming solution.
Run `lake build Collatz.StreamHalves` and `lake env lean CheckStreamApply.lean`.
See the [receipt](stream_apply_verification.txt) and the [actual descent versions](../lean-mathlib/CollatzAnalysis/StreamApply.lean).

[Chapter 77](book/Chapter77.html) pairs trajectories by time and rank for all positive high parts and verifies the continuation count formula.
Run `lake build Collatz.StreamCountWords` and `lake env lean CheckStreamOrder.lean`.
See the [receipt](stream_order_verification.txt) and the [unconditional versions](../lean-mathlib/CollatzAnalysis/StreamOrder.lean).

[Chapter 78](book/Chapter78.html) grows the two padded binary languages backwards from 1 and verifies the first missing values.
Run `lake build Collatz.StreamFirstGap` and `lake env lean CheckStreamBasin.lean`.
See the [receipt](stream_basin_verification.txt).

[Chapter 79](book/Chapter79.html) forces exponentially many states in either input direction, even allowing nondeterminism.
Run `lake build Collatz.StreamExponential` and `lake env lean CheckStreamExponential.lean`.
See the [receipt](stream_exponential_verification.txt).

[Chapter 80](book/Chapter80.html) shows that regularity of the union is equivalent to Collatz. The proof includes the required case of Cobham's theorem.
Run `lake build Collatz.StreamRigidity` and `lake env lean CheckStreamRigidity.lean`.
See the [receipt](stream_rigidity_verification.txt).

[Chapter 81](book/Chapter81.html) compares finite tables with unrestricted high digits and explains which order of limits matters for convergence.
Run `lake build Collatz.StreamCutSize` and `lake env lean CheckStreamCutSize.lean`.
See the [receipt](stream_cut_size_verification.txt).

[Chapter 82](book/Chapter82.html) proves nonregularity of each phase, extends the rigidity theorem to any fixed block of steps and classifies arbitrary observation dates.
Run `lake build Collatz.StreamPhaseRows` and `lake env lean CheckStreamPhaseRows.lean`.
See the [receipt](stream_phase_verification.txt).

[Chapter 83](book/Chapter83.html) classifies every set of permitted first visits to 1. It proves rigidity with a finite set of exceptions.
Run `lake build Collatz.StreamSquareDates` and `lake env lean CheckStreamSquareDates.lean`.
See the [receipt](stream_first_dates_verification.txt).

[Chapter 84](book/Chapter84.html) characterizes the internal nodes of the low-first survival diagram and proves a verification rule for sets of current heights.
Run `lake build Collatz.StreamOrders` and `lake env lean CheckStreamOrders.lean`.
See the [receipt](stream_obdd_verification.txt).

[Chapter 85](book/Chapter85.html) computes the 501-node count and bounds the diagram including inverse comparisons. It proves a sufficient check on accepted paths.
Run `lake build Collatz.StreamParityCount` and `lake env lean CheckStreamParityCount.lean`.
See the [receipt](stream_parity_obdd_verification.txt).

[Chapter 86](book/Chapter86.html) bounds the cost of listing survivors of the two meeting tests. The proof of the rate continues in Lean with Mathlib.
Run `lake build Collatz.StreamSoloSize` and `lake env lean CheckStreamSoloSize.lean`.
See the [receipt](stream_solo_verification.txt).

[Chapter 87](book/Chapter87.html) bounds the number of residual questions at every depth, including after hiding the additional parities.
Run `lake build Collatz.StreamOffsets` and `lake env lean CheckStreamOffsets.lean`.
See the [receipt](stream_windows_verification.txt).

[Chapter 88](book/Chapter88.html) uses the same inverse search for visits and progression certificates, including with extra steps for a smaller visitor.
Run `lake build Collatz.StreamCompile` and `lake env lean CheckStreamCompile.lean`.
See the [receipt](stream_credit_verification.txt).

[Chapter 89](book/Chapter89.html) bounds how many starts survive arbitrarily large finite allowances and how much further refinement can remove.
Run `lake build Collatz.StreamLastRise` and `lake env lean CheckStreamLastRise.lean`.
See the [receipt](stream_credit_rate_verification.txt).

[Chapter 90](book/Chapter90.html) uses one tree of inverse winners for extra meeting time, counting removals and the previous multiplier of a discovery.
Run `lake build Collatz.StreamRecordCount` and `lake env lean CheckStreamRecordCount.lean`.
See the [receipt](stream_records_verification.txt).

## Optional unsigned arithmetic

[Chapter 1A](book/Chapter01A.html) has a separate namespace
`Collatz.Wrap`. Its modular shortcut `Wrap.reduced k` keeps $k$
bits after division. The same step occurs in a machine with
a $(k+1)$-bit numerator. [WrapMod](Collatz/WrapMod.lean)
classifies reachability of zero by the parity of $k$ and
exhibits a cycle of the reduced map missing 20 modulo 27.
[WrapMaximum](Collatz/WrapMaximum.lean)
uses $M$ to predict when all intermediate results fit.
[WrapConnection](Collatz/WrapConnection.lean) relates an
expanding machine lap to large exact gains missing a digit.
Check these [eighteen theorems](wrap_mod_verification.txt)
and the original unsigned results with

```sh
lake build Collatz.WrapFamily Collatz.WrapZero Collatz.WrapNative Collatz.WrapBudget Collatz.WrapCut Collatz.WrapSign
lake env lean CheckWrap.lean
lake build Collatz.WrapConnection
lake env lean CheckWrapMod.lean | diff -u wrap_mod_verification.txt -
```

[Dependencies](wrap_verification.txt) separate the native
`Wrap.checked32` from the exact-orbit check `DropScan.checked32`.
[The estimate for all periods](../lean-mathlib/README.md#detecting-a-wrap-on-a-cycle-of-any-length)
uses Mathlib and the earlier exact height check.
The C++ period scan has a [separate scope](../research_report/machine_words.md).

## Several missing positions at once

[Chapter 63](book/Chapter63.html) asks when ordinary
gains are unbounded with a list of bits held at zero.
`Twelve.criterion` reduces this to common expanding
cycles of length bounded by the smallest machine.
Its [proof](Collatz/TwelveMask.lean) uses no compiled
check. `Twelve.capacity` uses finite calculations from
Chapters 60, 62 and 63. See the [proof dependencies](twelve_verification.txt).

```sh
lake build Collatz.TwelveRank
lake env lean CheckTwelve.lean | diff -u twelve_verification.txt -
```

## An individual bit of the exact shortcut

[Chapter 52](book/Chapter52.html) proves a quantitative
necessary condition at bit 31. The finite test runs on the
auxiliary machine. The statements in `Collatz.Digit` about
`T` keep the exact trajectory. The [report](../research_report/digit_frequency.md)
distinguishes these proofs from the 64-bit corollary
(`Wrap.gap64`).

```sh
lake build Collatz.WrapDigit
lake env lean CheckDigits.lean
```

The [dependency list](digit_verification.txt) shows the
separate `Digit.checked` computation. The numerical
consequences for the 64-bit machine also use
`DropScan.checked32`. The exact digit bounds use only
the first of these compiled checks.

## Height and time on three clocks

[FallClock](Collatz/FallClock.lean) implements a shortcut through a
whole run of rises followed by one fall. [ClockMaximum](Collatz/ClockMaximum.lean)
defines the two maxima and [TwoTimes](Collatz/TwoTimes.lean) locates
every highest peak when $b+3\le k$. [BandRecord](Collatz/BandRecord.lean)
compares the first successful time with the fewest falls for a given
height. [TwoLandings](Collatz/TwoLandings.lean) handles the landing
index, the full two-step image and maxima on that clock.

[HighArc](Collatz/HighArc.lean) removes the fall limit at strict
records given an explicit correction bound. [ArcCount](Collatz/ArcCount.lean)
and [ArcBudget](Collatz/ArcBudget.lean) discharge it at $2^{500}$.
[TimeEnvelope](Collatz/TimeEnvelope.lean) estimates the running
maximum at every deadline from the table of times alone.
The written $2^{71}$ estimate and the limsup reformulation are
separate [report results](../research_report/fall_clock.md).

[TerminalClock](Collatz/TerminalClock.lean) characterizes convergence
of a band. [LastTwoTicks](Collatz/LastTwoTicks.lean) detects coincident
maxima and [ClockExamples](Collatz/ClockExamples.lean) checks two
intervals by kernel reduction. [TerminalOrder](Collatz/TerminalOrder.lean)
gives the exact longest stopping time under a residue hypothesis.
The [separate numerical proof](../research_directions/fall-clock-2026-12-14/RESIDUE.md)
uses a reported delay record.

[ClockLimits](Collatz/ClockLimits.lean) separates escape from
repetition. [EventualShift](Collatz/EventualShift.lean) and
[ClockLap](Collatz/ClockLap.lean) show how an actual lap controls
the long-run rate. The [Mathlib proof](../lean-mathlib/CollatzAnalysis/SimpleResidue.lean)
gives a finite test for repetition.

[WordShape](Collatz/WordShape.lean) bounds the height loss by the
distance to one climb and descent. [PeakPosition](Collatz/PeakPosition.lean)
brackets the time of the first maximum. [OneClimb](Collatz/OneClimb.lean)
classifies equality for a path ending at one, using the existing
power-of-two order calculation in [Extremal](Collatz/Extremal.lean).

[WordComparison](Collatz/WordComparison.lean) turns a power gap
into an order theorem. [PeakRecords](Collatz/PeakRecords.lean)
then proves the exact block formula for a running maximum.
[IntegerScore](Collatz/IntegerScore.lean) replaces exponentiation
in this selection step with addition. [CoefficientSearch](Collatz/CoefficientSearch.lean)
compares the two first-drop tests. See [Mathlib](../lean-mathlib/README.md#height-and-time-on-the-fall-clock)
for the concrete ranges. [RecordScores](Collatz/RecordScores.lean)
proves that only winning rows need accurate comparisons.
[SmallScores](Collatz/SmallScores.lean) checks the first part of
a row and proves the checker sound. The separate optional
[ScoreNative](Collatz/ScoreNative.lean) runs it through 18 bits.
See the [dedicated verification](../lean-mathlib/README.md#optional-native-check-for-the-uniform-counter).

[FirstRows](Collatz/FirstRows.lean) and [NewStates](Collatz/NewStates.lean)
give a general method for counting the union of many paths.
[FirstBand](Collatz/FirstBand.lean) applies it to shortcut maxima,
using [AboveBand](Collatz/AboveBand.lean) to bound the number of
possible sources. [VolumeHeight](Collatz/VolumeHeight.lean)
bounds the size of the union in terms of an earlier height.
[SameRate](Collatz/SameRate.lean) compares the three clocks.
[IndexRate](Collatz/IndexRate.lean) changes the starting set.

[InverseProfile](Collatz/InverseProfile.lean) tests membership
at a given destination. [ProfileVolume](Collatz/ProfileVolume.lean)
counts the exact union and [DiscoveryWidth](Collatz/DiscoveryWidth.lean)
bounds later discoveries. See [the limit proof](../lean-mathlib/CollatzAnalysis/VolumeLimit.lean)
in the separate project. [TernaryProfile](Collatz/TernaryProfile.lean)
compresses the residue table and checks the 12-step count in the kernel.
[WordCredit](Collatz/WordCredit.lean) separates all words at
fixed counts that pass the prefix score. [WordRoot](Collatz/WordRoot.lean)
converts their congruences to lower bounds on the inverse profile.
[HeightTable](Collatz/HeightTable.lean) checks the examples in
[Chapter 13](book/Chapter13.html), including the counts above the
threshold after two shortcut steps. [RootPath](Collatz/RootPath.lean)
identifies the entire progression for every word and witnesses
the best multiplier. [HeightShare](Collatz/HeightShare.lean)
checks an example of splitting a table by height. [DiscoveryHeight](Collatz/DiscoveryHeight.lean)
checks the corresponding [rule at each discovery time](../lean-mathlib/README.md#height-at-the-time-of-first-discovery).
[FourGroups](Collatz/FourGroups.lean) checks the four-way split and
the implication between the two tests on either side of the crossing.
[BestCut](Collatz/BestCut.lean) computes the best answer per column
and proves the resulting forecast minimizes total loss.
[Chapter 14](book/Chapter14.html) starts with the positions in
[one full period](Collatz/OnePeriod.lean). [ThreeHigh](Collatz/ThreeHigh.lean)
identifies the four largest values. [HighWindow](Collatz/HighWindow.lean)
bounds the falls and time left at every high occurrence. See
[the binomial count](../lean-mathlib/README.md#near-the-maximum-of-the-table)
for the number and timing of distinct high entries.
[BoundaryTime](Collatz/BoundaryTime.lean) keeps a fixed threshold
while the observation time varies. [HighSplit](Collatz/HighSplit.lean)
separates early and late discoveries at that threshold.
[HeightFactors](Collatz/HeightFactors.lean) raises the cutoff
in either group and introduces the different orders of the means.
[TimeAndHeight](Collatz/TimeAndHeight.lean) adds the first appearances
of the three highest entries and an example of summing earlier counts.
The [height to time ratio](../lean-mathlib/README.md#height-and-the-time-left)
compares means on the same list.
[PowerSample](Collatz/PowerSample.lean) compares counts, sums and
squares on a single list. [ThreeClocks](../lean-mathlib/README.md#which-columns-matter)
covers every nonnegative real power.
[PrefixOrder](Collatz/PrefixOrder.lean) and [SourceDigits](Collatz/SourceDigits.lean)
prove the two word calculations in the [written limit argument](../research_report/power_limit.md).
[PowerLimit](Collatz/PowerLimit.lean) compares two small totals and
introduces [the source and endpoint laws](../lean-mathlib/README.md#biased-parity-words).
[BalancedRows](Collatz/BalancedRows.lean), [QuietRows](Collatz/QuietRows.lean),
[PairWeights](Collatz/PairWeights.lean) and [HeightNeighbors](Collatz/HeightNeighbors.lean)
introduce the meeting test, two lifts, weighted pair sums and
the eight-pair example. [The product and difference limits](../lean-mathlib/README.md#products-of-neighboring-heights)
use Mathlib. [ReachRight](Collatz/ReachRight.lean) bounds every
gap at once. [IsolatedRows](Collatz/IsolatedRows.lean) and
[HeightFilters](Collatz/HeightFilters.lean) illustrate the
[isolation and linear combination theorems](../lean-mathlib/README.md#sums-over-gaps-and-isolated-heights).
[PeakValues](Collatz/PeakValues.lean) computes the distinct isolated
heights and checks two lists. Its [growth theorem](../lean-mathlib/README.md#distinct-isolated-heights)
applies directly to the length of that list.
[FewFalls](Collatz/FewFalls.lean) controls errors near multiples of powers
of two. [TwoLongRuns](Collatz/TwoLongRuns.lean) forces a nearby start
to exceed a fall budget. [WidePeaks](Collatz/WidePeaks.lean) computes
[a start near the maximum](../research_report/wide_peaks.md) at two
times and compares its height with a growing neighborhood at both.
[PadClimbs](Collatz/PadClimbs.lean) inserts two runs of rises and
proves the resulting heights are distinct. The [proportion bound](../lean-mathlib/README.md#the-share-of-high-starts)
uses Mathlib.
[Chapter 16](book/Chapter16.html) counts repetitions at a fixed
fall count. [FallDigits](Collatz/FallDigits.lean) encodes the
rises, [FiberCarry](Collatz/FiberCarry.lean) computes multiplicity,
[CarryRank](Collatz/CarryRank.lean) bounds changes in a block
and [LongDigit](Collatz/LongDigit.lean) proves stability.
[MeetingDigits](Collatz/MeetingDigits.lean) compares witnesses
ending in different steps and proves uniqueness of the common
height with two and three falls.
The [last-step recurrence](../lean-mathlib/README.md#the-last-step)
uses this comparison. [PairedCarries](Collatz/PairedCarries.lean)
varies both words. [LoopSpacing](Collatz/LoopSpacing.lean)
exhibits a repeatable transition which uses exactly four
units in the [loop separation theorem](../lean-mathlib/README.md#the-distance-between-loops).
The [proof of the exact growth degree](../lean-mathlib/README.md#the-degree-of-the-intersection)
includes both comparisons between pairs and heights.
[FourFalls](Collatz/FourFalls.lean) uses a bounded test to
count all the shared heights with four falls. This is the
base case of the [comparison of growth across layers](../lean-mathlib/README.md#comparing-different-fall-counts).

[TopFraction](Collatz/TopFraction.lean) relates a fall budget
to the maximum at time $t$ over $(t+1)$-bit starts. The
[loss calculation](../lean-mathlib/README.md#losses-above-the-threshold)
counts extra copies among all entries above this cutoff.

[ZeroDigit](Collatz/ZeroDigit.lean) and [HiddenDigits](Collatz/HiddenDigits.lean)
detect when a digit list admits an equivalent list containing
zero. [BlockSources](Collatz/BlockSources.lean) gives an odd
start at the same height and [MissingValues](Collatz/MissingValues.lean)
identifies all exceptions in each noninitial block.
The [cardinality proof](../lean-mathlib/README.md#six-missing-values)
uses Mathlib.

[ForcedEnd](Collatz/ForcedEnd.lean) peels off a final run of
rises. [FirstLoss](Collatz/FirstLoss.lean) determines which
[three positive values](../lean-mathlib/README.md#three-positive-exceptions)
are lost when keeping only the odd starts below $2^t$.

[InverseLengths](Collatz/InverseLengths.lean) converts the
digit comparison into a test for an odd start at exact time.
[FirstTime](Collatz/FirstTime.lean) supplies a finite bound
on the minimum. [ArrivalGaps](Collatz/ArrivalGaps.lean)
gives the entire set of arrival times, and
[SyracuseCost](Collatz/SyracuseCost.lean) identifies them
with total divisions in the odd-to-odd map for odd targets.

[ExactCosts](Collatz/ExactCosts.lean) checks specific times
when the odd source must be prime to three. At depth three
or higher all times from six past the first odd arrival
work. [LastGap](Collatz/LastGap.lean) classifies the failures
of a delay of five after a successful cost. Both bounds,
including ten at depth two, are sharp.

[FirstCompanion](Collatz/FirstCompanion.lean) forces the
larger neighboring source on a shortest path outside the
two exceptional classes. [BinaryDelays](Collatz/BinaryDelays.lean)
keeps every leading bit when changing the cost.
[DelayedRecords](Collatz/DelayedRecords.lean) replays a
strict record after four steps. [RecordCompanion](Collatz/RecordCompanion.lean)
excludes two consecutive falls after the initial rise run
of every strict record winner past the bit length.

[PathOrder](Collatz/PathOrder.lean) compares arbitrary
multipliers at meetings. [BestSource](Collatz/BestSource.lean)
gives each escaping component a unique winner after
tie breaking. [BestProfile](Collatz/BestProfile.lean)
and [WordTest](Collatz/WordTest.lean) characterize
boundedness by finite prefix failures.
[FreeTest](Collatz/FreeTest.lean) shows that both
decisions use just the parity word. [WordChoice](Collatz/WordChoice.lean)
selects a winner with at most the original rise count
and proves uniqueness per terminal residue and rise count.

[WinnerWord](Collatz/WinnerWord.lean) splits a ballot word at the
rises discarded by a winning path. A bounded integer tag recovers
the remaining suffix. [WinningColumn](Collatz/WinningColumn.lean)
proves distinctness at a fixed time and strict rise-count growth
at later winning visits to one height. The [Mathlib development](../lean-mathlib/README.md#surviving-words)
proves the probability threshold and limiting square fraction.

[NewRival](Collatz/NewRival.lean) aligns the clocks at a first loss.
[PairOffset](Collatz/PairOffset.lean) predicts agreement and
bounds the number of signed offsets for a given saving.
The [uniform exponential bound](../lean-mathlib/README.md#first-meetings)
on first meetings uses the optional Mathlib project.

[WinningMass](Collatz/WinningMass.lean) computes the numerator of
the winning mass at odds nine to one. The integer approximation
`Multiplier.winningBits` has a [proved accuracy](../lean-mathlib/CollatzAnalysis/WinningBits.lean).
Its sufficient depth is enormous. Only the small fixed example
is run.

[WinningRows](Collatz/WinningRows.lean) groups the surviving rows
by rise count and checks the entire four-step list by kernel
reduction. The [estimates at zero drift](../lean-mathlib/README.md#the-critical-bias)
use the distribution with mean log multiplier zero.

[WaitingRows](Collatz/WaitingRows.lean) gives the capped time to
a first loss (`Multiplier.waitLoss`) and checks the example
from 15. The [probability law](../lean-mathlib/README.md#waiting-for-a-first-loss)
has an exact constant at the critical bias.

[PowerRows](Collatz/PowerRows.lean) compares integer powers of
winning heights with the full column. The
[threshold in the exponent](../lean-mathlib/README.md#powers-of-winning-heights)
allows arbitrary positive real powers.

[FirstWinner](Collatz/FirstWinner.lean) selects the new heights
among multiplier winners by the earlier profile. [CopyGap](Collatz/CopyGap.lean)
gives an unconditional table size and the sharp depth-19 example.
See [Chapter 21](book/Chapter21.html), [the proofs](../research_report/first_winners.md)
and [the optional logarithm bound](../lean-mathlib/CollatzAnalysis/PolynomialCopies.lean).

[RisingFloor](Collatz/RisingFloor.lean) follows the best strictly
earlier multiplier through a word. [MarginCode](Collatz/MarginCode.lean)
controls the number of possible meetings. See the
[probability law](../research_report/ratio_law.md).

[PartialPeriod](Collatz/PartialPeriod.lean) confines any
prediction error to the last $\lfloor n/3\rfloor$ rows.
[OnlyVisit](Collatz/OnlyVisit.lean) checks the unique peak from
27 and 54 permanent omissions. [CornerRule](Collatz/CornerRule.lean)
characterizes the last-row words that pass and proves the necessary
pure climb for a predicted record. See [the comparison](../research_report/corner_records.md)
and [exceptional lengths](../lean-mathlib/CollatzAnalysis/HiddenRecords.lean).

[DueCopies](Collatz/DueCopies.lean) indexes each prediction
at its first date exactly once by a word and a copy number.
[FirstSquares](Collatz/FirstSquares.lean) checks the sum added
at 40 starts and four steps. The [discovery limit](../research_report/discovery_mean.md)
and positivity threshold are in the Mathlib project.

[WholeLayers](Collatz/WholeLayers.lean) checks the decomposition
by first date and the examples with 16 and 40 starts. See
[the sum read backwards](../research_report/discovery_sums.md)
for the Mathlib proof with a moving cutoff.

[ProfileSums](Collatz/ProfileSums.lean) recovers a discovery
mean from consecutive profiles. [The analytic proof](../lean-mathlib/README.md#adding-all-the-columns)
connects this identity to the share of the last column
and both limits in [PowerLimit](Collatz/PowerLimit.lean).

[ThreeSums](Collatz/ThreeSums.lean) checks the small inverse
profiles and introduces the [intercept and the omitted tail](../research_report/discovery_sums.md#at-one-there-is-a-common-intercept).
The series identities and asymptotics are proved with Mathlib.

[FixedRivals](Collatz/FixedRivals.lean) proves that the best
earlier ratio eventually stops changing on an escaping path.
[CopyCutoff](Collatz/CopyCutoff.lean) gives a rational rule
for all periods at once. [CopyPrefix](Collatz/CopyPrefix.lean)
reduces boundedness to one failure per pair.
[ScreenRivals](Collatz/ScreenRivals.lean) bounds the required
sources, lifts the meeting of 31 and 27 in `earlier31`
and checks the 51-depth plateau for 27.
See [the argument](../research_report/fixed_copies.md).

[RivalRange](Collatz/RivalRange.lean) uses a first arrival
to bound maximizing starts at every deadline, including
on repeating paths. [SmallRivals](Collatz/SmallRivals.lean)
decides the same word test with a short list. [TestCopies](Collatz/TestCopies.lean)
checks a first appearance with two such lists independent
of the period count. See [the example](../guide/rival_ranges.md)
and [the proof](../research_report/rival_ranges.md).

[RelativeCost](Collatz/RelativeCost.lean) estimates the least
start uniformly over targets and deadlines. [RecoveryRows](Collatz/RecoveryRows.lean)
proves that one list per bit length corrects the inverse test
at **all** times and recovers every discovery date.
[ProfileCheck](Collatz/ProfileCheck.lean) verifies a miss
from five below the cutoff with 46 bits. See
[the examples](../guide/recovery_rows.md) and
[the proofs](../research_report/recovery_rows.md).

[Chapter 25](book/Chapter25.html) compares the least
start and the best multiplier. [StrideGap](Collatz/StrideGap.lean)
separates the integer shifts. [LeastShift](Collatz/LeastShift.lean)
proves `one_shift` for all targets at least $3^n$ and
`excess_bound` for the worst error at fixed deadline.
[MissIntervals](Collatz/MissIntervals.lean) includes the
infinite family `first46_step` and the sharp example
`worst_five`, both using the shortcut clock.

[RowWinner](Collatz/RowWinner.lean) gives the forward
direction of the binary copy test. [GapContest](Collatz/GapContest.lean)
and [LaterScore](Collatz/LaterScore.lean) isolate the power
comparisons for the converse and earlier dates.
[BinaryMinimum](../lean-mathlib/CollatzAnalysis/BinaryMinimum.lean)
discharges the required bound. The boundedness criterion
itself needs only [OneBinary](Collatz/OneBinary.lean),
including `component_one_copy` and `bounded_visitors`.

[Chapter 26](book/Chapter26.html) gives a finite test for
an infinite class of odd starts. [OddVisitors](Collatz/OddVisitors.lean)
allows arbitrary durations with a fixed odd budget.
[FallVisitor](Collatz/FallVisitor.lean) and
[ExceptionSize](Collatz/ExceptionSize.lean) separate the
power estimate `GapBelow` from the fall-count argument.
[SyracuseMinimum](Collatz/SyracuseMinimum.lean) proves the
equivalences with the odd map, including `last_valuation_iff`.
[OddCylinder](Collatz/OddCylinder.lean) proves `eventual_odd_iff`,
`strict_odd_iff` and `exception_iff`. The [Mathlib project](../lean-mathlib/README.md#exceptional-cylinders)
proves the required gap and the mass estimates.

[FallCharge](Collatz/FallCharge.lean) gives `excess_falls` and
`excess_quarter` for arbitrary targets. [ClockError](Collatz/ClockError.lean)
uses the fall clock for `patch_maximum` and `patch_first`.
[ErrorWitness](Collatz/ErrorWitness.lean) gives the exact error
on winning lifts and the infinite progression `eight_rows`.
[LastRise](Collatz/LastRise.lean) proves `max_cost` for all
ballot words up to a given length. [ErrorMaximum](Collatz/ErrorMaximum.lean)
separates the unconditional `large_error_bound` from
`error_bound_of_return`. [RowReturn](Collatz/RowReturn.lean)
proves `maximum51` by discharging both finite checks with kernel
reduction. [ErrorRange](../lean-mathlib/CollatzAnalysis/ErrorRange.lean)
uses a published first-drop result as an explicit assumption
for the longer range.

[Chapter 28](book/Chapter28.html) compares the rule with a
[shortest rival](Collatz/ShortRival.lean). The
[narrow range](Collatz/LowStrip.lean) of prefix gains leaves
[a short list](Collatz/CutLabels.lean) of input differences
to try. [GapStep](Collatz/GapStep.lean) and [AllCuts](Collatz/AllCuts.lean)
prove `checked_order`. [BracketTime](Collatz/BracketTime.lean)
proves `checked_max` and discharges the example at 19 in
the kernel. The [optional native module](Collatz/OrderNative.lean)
discharges all deadlines through 8,192. It adds three compiler
axioms for `maximum_range` and one further axiom for the
specific error 1,243 at the last deadline. Its [separate
receipt](order_verification.txt) also checks that `checked_max`
uses none of these. [CostNative](Collatz/CostNative.lean)
reuses the order check and adds a single native evaluation for
the two tags at 8,189 and 8,190. Its general implications are in
[CostLevels](Collatz/CostLevels.lean), without the compiler axioms.

```sh
lake build Collatz.OrderNative Collatz.CostNative
lake env lean CheckOrder.lean | diff -u order_verification.txt -
lake env leanchecker -v Collatz.OrderNative Collatz.CostNative
```

[QuarterStep](Collatz/QuarterStep.lean) charges all positions
in the coordinate $4x+1$. [WorstRow](Collatz/WorstRow.lean)
defines `worstError`, proves attainment and bounds the
error for each fixed starting value. [TightWord](Collatz/TightWord.lean)
identifies the two possibilities when all proper prefix
multipliers stay in $[1,3)$ under the ballot constraint.
See [the real-valued results](../lean-mathlib/README.md#the-rotation-bound-for-inverse-errors)
for the unconditional upper rate and both directions of
the characterization of near equality.

[DistinctBlocks](Collatz/DistinctBlocks.lean) recovers a small
state from its next parities and bounds its contribution to
the target. [RowMargin](Collatz/RowMargin.lean) defines the
finite test `marginTest` and the running maximum `margin`.
Its reduction assumes `WinsAbovePeriod`. [FiniteMargin](../lean-mathlib/CollatzAnalysis/FiniteMargin.lean)
discharges this with the binary minimum theorem and proves
a strict saving for polynomial tables. See [Chapter 30](book/Chapter30.html).

[BoundedCredit](Collatz/BoundedCredit.lean) and
[ManyMisses](Collatz/ManyMisses.lean) take `BoundedWinners K`
as a premise for the linear lower bound and the simultaneous
misses. [ClosedWinner](Collatz/ClosedWinner.lean) gives a
kernel-checked length-17 winner whose two children lose.
[AgreedBlock](Collatz/AgreedBlock.lean) and
[RunOffsets](Collatz/RunOffsets.lean) prove forward skipping,
backward recovery and the bound on possible exits. The
[existence proof](../research_report/bounded_winners.md) in
[Chapter 31](book/Chapter31.html) remains [NoLean].

[VisitorGap](Collatz/VisitorGap.lean) charges at most the
winner's number of falls when testing a second visitor.
[FallDuration](Collatz/FallDuration.lean) bounds the duration
of any path with a fixed fall budget. The [sum over all
odd depths](../research_report/visitor_sum.md) is proved
in the Mathlib project.

[LocalVisitors](Collatz/LocalVisitors.lean) limits a disagreement
to the nearby rows, [TwoPowers](Collatz/TwoPowers.lean)
certifies two power gaps and [VisitorScan](Collatz/VisitorScan.lean)
reduces agreement over infinitely many starts and times to a
finite test. [SameSource](Collatz/SameSource.lean) and
[PeriodLink](Collatz/PeriodLink.lean) prove the general equivalence
between choosing the right row, binary periodicity of first arrival
and ternary periodicity of the inverse error.

The [finite check](Collatz/VisitorNative.lean) and its
[implications for every target](Collatz/WholePeriod.lean)
are separate. Here is how to check the one native axiom
and its uses.

```sh
lake build Collatz.WholePeriod
lake env lean CheckVisitors.lean | diff -u visitor_verification.txt -
lake env leanchecker -v Collatz.VisitorNative Collatz.WholePeriod
```

[VisitWindow](Collatz/VisitWindow.lean) replaces a high visit
by a winning one. [WindowTest](Collatz/WindowTest.lean)
keeps the escaping component and [WindowHeights](Collatz/WindowHeights.lean)
gives explicit bounds on height and time from a finite test.
[WindowPair](Collatz/WindowPair.lean) locates two permanent
winners for different contests. [WindowCount](Collatz/WindowCount.lean)
requires five multiplier winners in every sufficiently late
block of three bit lengths. These results use core Lean and
do not depend on the checks in `VisitorNative`.

[CloseLead](Collatz/CloseLead.lean) bounds the lead
required by a competitor, [PairedRows](Collatz/PairedRows.lean)
orders the dates of common visits, and [SlidingEdge](Collatz/SlidingEdge.lean)
gives the dichotomy between one joint winner and many
reversals. [SharedDates](Collatz/SharedDates.lean)
returns to the ternary period at one common height.

[RoundingRoom](Collatz/RoundingRoom.lean) characterizes
exact inverse estimates by two parity patterns.
[ExactHeights](Collatz/ExactHeights.lean) gives the sharp
height $3^k-1$ for zero error with starts below $2^k$.
[ExactTail](Collatz/ExactTail.lean) follows one fixed
positive start. [ExactBlocks](Collatz/ExactBlocks.lean),
[RowBudget](Collatz/RowBudget.lean) and [MovingRow](Collatz/MovingRow.lean)
bound the count of exact estimates using the explicit
premise `Multiplier.LongLaps`, proved in
[CycleSpacing](../lean-mathlib/CollatzAnalysis/CycleSpacing.lean).
[Chapter 36](book/Chapter36.html) gives the criterion
for convergence and the [report](../research_report/exact_inverse.md)
records its scope.

[ReadyRows](Collatz/ReadyRows.lean) carries all
maximizing visits forward at once on an escape.
[SteadyEstimate](Collatz/SteadyEstimate.lean) gives two
positive error constants. [FixedTarget](Collatz/FixedTarget.lean)
combines this with the repeated case. [DiscoveryErrors](Collatz/DiscoveryErrors.lean)
records the stable list of triples for first arrivals
in any fixed table. See [Chapter 37](book/Chapter37.html)
and the [report](../research_report/repeating_error.md).

[DatedPrediction](Collatz/DatedPrediction.lean) proves
the delay law. [MissSchedule](Collatz/MissSchedule.lean)
and [MissGrowth](Collatz/MissGrowth.lean) give two exact
rates for a fixed table. [ThreeLater](Collatz/ThreeLater.lean)
and [TwoTables](Collatz/TwoTables.lean) give the full
counts at cutoffs 28 and 32, with a delay of three
on 47 discoveries in the latter table.
[Chapter 38](book/Chapter38.html) · [Report](../research_report/miss_schedule.md)

[ComponentCost](Collatz/ComponentCost.lean) and
[EntryCutoffs](Collatz/EntryCutoffs.lean) give the
two exact thresholds for each escaping component.
[GlobalCutoff](Collatz/GlobalCutoff.lean) and
[RecordMisses](Collatz/RecordMisses.lean) characterize
boundedness by the prediction of new records.
[LargerTables](Collatz/LargerTables.lean) compares all
deadlines at two cutoffs. [PeakCertificate](Collatz/PeakCertificate.lean)
bounds every future height from one predicted peak.
[Chapter 39](book/Chapter39.html) · [Report](../research_report/component_thresholds.md)

[CompleteClimbs](Collatz/CompleteClimbs.lean) computes the early
maximum for any cutoff, including partial blocks.
[ExtraRows](Collatz/ExtraRows.lean) gives the least enlargement
covering every discovery at its original date.
[CutoffPeriod](Collatz/CutoffPeriod.lean) gives a period in the
number of rows. [CutoffWidth](../lean-mathlib/CollatzAnalysis/CutoffWidth.lean)
discharges `WinsAbovePeriod` for the sharp starting threshold.
[LeastCostPeriod](Collatz/LeastCostPeriod.lean) proves minimality
at the first failure of a given allowance on arbitrarily large tables.
[CostLevels](Collatz/CostLevels.lean) gives exact examples through 51
and states the uniform extension with `BoundedWinners` as a premise.
[Chapter 40](book/Chapter40.html) · [Report](../research_report/extra_rows.md)

[OneFallEstimate](Collatz/OneFallEstimate.lean) and
[SingleVisit](Collatz/SingleVisit.lean) give a one-row miss
and the only visit. [RecordEdge](Collatz/RecordEdge.lean) and
[FirstRun](Collatz/FirstRun.lean) characterize the first possible
run of missed records. [RunFrequency](Collatz/RunFrequency.lean)
counts such runs along a doubling sequence.
[RunWindow](Collatz/RunWindow.lean) relates them to the maximum
at a single time. [RunSearch](Collatz/RunSearch.lean) computes
all qualifying cutoffs in a band, evaluates $M(23,26)$ and proves
a finite count of failing bit lengths. All use kernel proofs.
[Chapter 41](book/Chapter41.html) · [Report](../research_report/missed_runs.md)

[LastThree](Collatz/LastThree.lean) checks the final three
steps after complete blocks. [SingleCutoff](Collatz/SingleCutoff.lean)
shows which heights a shorter path rescues.
[EveryPeriod](Collatz/EveryPeriod.lean) proves that asking
whether any extra row is needed requires the entire eventual
period at every horizon from five on. These are kernel proofs.
[Chapter 42](book/Chapter42.html) · [Report](../research_report/discovery_period.md)

[OutsideCost](Collatz/OutsideCost.lean) and [LastExit](Collatz/LastExit.lean)
charge at most half a row per fall up to the stated allowance.
[SparseRepair](Collatz/SparseRepair.lean) needs at most
$\lceil b/8\rceil$ forward paths in addition to the inverse test
for the running maximum through $S_b(k)$.
[ShortWinner](Collatz/ShortWinner.lean) gives a condition under
which a first visit maximizes the multiplier.
[FewRecords](Collatz/FewRecords.lean) characterizes missed
records after one or two falls.
[Chapter 43](book/Chapter43.html) · [Report](../research_report/outside_cost.md)

[OddRecord](Collatz/OddRecord.lean) propagates a missed record
through every rise. [RecordRun](Collatz/RecordRun.lean) proves
the converse through two falls. [TwoWait](Collatz/TwoWait.lean),
[ThreeDates](Collatz/ThreeDates.lean) and [SecondTest](Collatz/SecondTest.lean)
certify a two-fall run by testing at most three columns on each
one-fall rival. The example with 112 starts uses kernel reduction.
[Chapter 45](book/Chapter45.html) · [Report](../research_report/record_window.md)

[FallLag](Collatz/FallLag.lean) proves the linear bound for a
path outside the table. [RecordRivals](Collatz/RecordRivals.lean)
and [RecordWindow](Collatz/RecordWindow.lean) compare rival
dates with separate cutoffs for visits and prediction.
[RivalRows](Collatz/RivalRows.lean), [RecordSearch](Collatz/RecordSearch.lean)
and [RecordExamples](Collatz/RecordExamples.lean) give an exact
finite test for any positive fall count under the size conditions.
[Chapter 46](book/Chapter46.html) · [Report](../research_report/fall_lag.md)

The [polynomial formula](../lean-mathlib/README.md#fixed-fall-counts)
is proved in the separate Mathlib project.

The [general limits for the sum](../lean-mathlib/README.md#how-the-sum-is-distributed)
use Mathlib. The [finite comparison](../lean-mathlib/README.md#estimates-for-the-actual-table)
uses Mathlib.

```sh
lake build Collatz.RecordNodes Collatz.ClockExamples Collatz.TwoLandings Collatz.ClockLap Collatz.OneClimb Collatz.IntegerScore Collatz.CoefficientSearch Collatz.RecordScores Collatz.SmallScores
lake build Collatz.VolumeHeight Collatz.IndexRate Collatz.DiscoveryWidth Collatz.TernaryProfile Collatz.WordCredit Collatz.WordRoot Collatz.HeightTable Collatz.RootPath Collatz.HeightShare Collatz.DiscoveryHeight Collatz.FourGroups Collatz.BestCut Collatz.OnePeriod Collatz.ThreeHigh Collatz.HighWindow Collatz.BoundaryTime Collatz.HighSplit Collatz.HeightFactors Collatz.TimeAndHeight Collatz.PowerSample Collatz.PrefixOrder Collatz.SourceDigits Collatz.PowerLimit Collatz.BalancedRows Collatz.QuietRows Collatz.PairWeights Collatz.HeightNeighbors Collatz.ReachRight Collatz.IsolatedRows Collatz.HeightFilters Collatz.PeakValues Collatz.FewFalls Collatz.TwoLongRuns Collatz.WidePeaks Collatz.PadClimbs Collatz.FallDigits Collatz.FiberCarry Collatz.CarryRank Collatz.LongDigit Collatz.MeetingDigits Collatz.PairedCarries Collatz.LoopSpacing Collatz.FourFalls Collatz.TopFraction Collatz.ZeroDigit Collatz.HiddenDigits Collatz.BlockSources Collatz.MissingValues Collatz.ForcedEnd Collatz.FirstLoss Collatz.InverseLengths Collatz.FirstTime Collatz.ArrivalGaps Collatz.SyracuseCost Collatz.ExactCosts Collatz.LastGap Collatz.FirstCompanion Collatz.BinaryDelays Collatz.DelayedRecords Collatz.RecordCompanion Collatz.PathOrder Collatz.BestSource Collatz.BestProfile Collatz.WordTest Collatz.FreeTest Collatz.WordChoice Collatz.WinnerWord Collatz.WinningColumn Collatz.NewRival Collatz.PairOffset Collatz.WinningMass Collatz.WinningRows Collatz.WaitingRows Collatz.PowerRows Collatz.FirstWinner Collatz.CopyGap Collatz.RisingFloor Collatz.MarginCode Collatz.PartialPeriod Collatz.OnlyVisit Collatz.CornerRule Collatz.DueCopies Collatz.FirstSquares Collatz.WholeLayers Collatz.ProfileSums Collatz.ThreeSums Collatz.FixedRivals Collatz.CopyCutoff Collatz.CopyPrefix Collatz.ScreenRivals Collatz.RivalRange Collatz.SmallRivals Collatz.TestCopies Collatz.RelativeCost Collatz.RecoveryRows Collatz.ProfileCheck Collatz.StrideGap Collatz.LeastShift Collatz.MissIntervals Collatz.RowWinner Collatz.GapContest Collatz.OneBinary Collatz.LaterScore Collatz.OddVisitors Collatz.FallVisitor Collatz.ExceptionSize Collatz.SyracuseMinimum Collatz.OddCylinder Collatz.FallCharge Collatz.ClockError Collatz.ErrorWitness Collatz.LastRise Collatz.ErrorMaximum Collatz.RowReturn Collatz.ShortRival Collatz.LowStrip Collatz.CutLabels Collatz.GapStep Collatz.AllCuts Collatz.BracketTime Collatz.QuarterStep Collatz.WorstRow Collatz.TightWord Collatz.DistinctBlocks Collatz.RowMargin Collatz.BoundedCredit Collatz.AgreedBlock Collatz.RunOffsets Collatz.ManyMisses Collatz.ClosedWinner Collatz.VisitorGap Collatz.FallDuration Collatz.LocalVisitors Collatz.TwoPowers Collatz.VisitorScan Collatz.SameSource Collatz.PeriodLink Collatz.VisitWindow Collatz.WindowTest Collatz.WindowHeights Collatz.WindowPair Collatz.WindowCount Collatz.CloseLead Collatz.PairedRows Collatz.SlidingEdge Collatz.SharedDates Collatz.RoundingRoom Collatz.ExactHeights Collatz.ExactTail Collatz.ExactBlocks Collatz.RowBudget Collatz.MovingRow Collatz.ReadyRows Collatz.SteadyEstimate Collatz.FixedTarget Collatz.DiscoveryErrors Collatz.DatedPrediction Collatz.MissSchedule Collatz.ThreeLater Collatz.MissGrowth Collatz.TwoTables Collatz.ComponentCost Collatz.EntryCutoffs Collatz.GlobalCutoff Collatz.RecordMisses Collatz.LargerTables Collatz.PeakCertificate Collatz.CompleteClimbs Collatz.ExtraRows Collatz.CutoffPeriod Collatz.LeastCostPeriod Collatz.CostLevels Collatz.OneFallEstimate Collatz.SingleVisit Collatz.RecordEdge Collatz.FirstRun Collatz.RunFrequency Collatz.RunWindow Collatz.RunSearch Collatz.LastThree Collatz.SingleCutoff Collatz.EveryPeriod Collatz.OutsideCost Collatz.LastExit Collatz.SparseRepair Collatz.ShortWinner Collatz.FewRecords Collatz.OddRecord Collatz.RecordRun Collatz.TwoWait Collatz.ThreeDates Collatz.SecondTest Collatz.FallLag Collatz.RecordRivals Collatz.RecordWindow Collatz.RivalRows Collatz.RecordSearch Collatz.RecordExamples Collatz.FallSum Collatz.ResiduePairs Collatz.TwoFallCover Collatz.PeakInterval Collatz.Peak64 Collatz.Inverse64 Collatz.Timely Collatz.CutTree Collatz.CheckCut Collatz.WaitCount Collatz.SharpFarey Collatz.ShortRange Collatz.ExtendCounts Collatz.SharpCounter Collatz.DropClasses Collatz.DropDates Collatz.Forced64 Collatz.ModScreen Collatz.SplitScreen Collatz.ScreenDeadline Collatz.WordAddress Collatz.PieceSum Collatz.WordBarrier Collatz.CountWindow Collatz.WordGroups Collatz.PairAddress Collatz.CountDates Collatz.CountDeadline Collatz.ScreenCover Collatz.ReplayList Collatz.HalfInput Collatz.ExactWindow Collatz.SmallCorrection Collatz.PieceCost Collatz.CostCuts Collatz.CostPool Collatz.WindowSpace Collatz.OuterPiece Collatz.MeetOutput
lake env lean CheckFallClock.lean | diff -u fall_clock_verification.txt -
lake env leanchecker -v Collatz.FixedTime Collatz.FallClock Collatz.ClockMaximum Collatz.TwoTimes Collatz.BandRecord Collatz.TwoLandings Collatz.BinaryWords Collatz.HighArc Collatz.ArcCount Collatz.ArcBudget Collatz.TimeEnvelope
lake env leanchecker -v Collatz.FiniteRank Collatz.TerminalClock Collatz.LastTwoTicks Collatz.TerminalOrder Collatz.ClockExamples
lake env leanchecker -v Collatz.ClockLimits Collatz.EventualShift Collatz.ClockLap
lake env leanchecker -v Collatz.WordShape Collatz.PeakPosition Collatz.OneClimb
lake env leanchecker -v Collatz.WordComparison Collatz.PeakRecords Collatz.IntegerScore Collatz.CoefficientSearch Collatz.RecordScores Collatz.SmallScores
lake env leanchecker -v Collatz.DyadicPair Collatz.BandFilter Collatz.RecordTree Collatz.RecordCount Collatz.RecordNodes
lake env leanchecker -v Collatz.AboveBand Collatz.FirstRows Collatz.NewStates Collatz.FirstBand Collatz.VolumeHeight Collatz.SameRate Collatz.IndexRate
lake env leanchecker -v Collatz.InverseProfile Collatz.ProfileVolume Collatz.DiscoveryWidth Collatz.TernaryProfile Collatz.WordCredit Collatz.WordRoot Collatz.HeightTable Collatz.RootPath Collatz.HeightShare Collatz.DiscoveryHeight Collatz.FourGroups Collatz.BestCut Collatz.OnePeriod Collatz.ThreeHigh Collatz.HighWindow Collatz.BoundaryTime Collatz.HighSplit Collatz.HeightFactors Collatz.TimeAndHeight Collatz.PowerSample Collatz.PrefixOrder Collatz.SourceDigits Collatz.PowerLimit Collatz.BalancedRows Collatz.QuietRows Collatz.PairWeights Collatz.HeightNeighbors Collatz.ReachRight Collatz.IsolatedRows Collatz.HeightFilters Collatz.PeakValues Collatz.FewFalls Collatz.TwoLongRuns Collatz.WidePeaks Collatz.PadClimbs Collatz.FallDigits Collatz.FiberCarry Collatz.CarryRank Collatz.LongDigit Collatz.MeetingDigits Collatz.PairedCarries Collatz.LoopSpacing Collatz.FourFalls Collatz.TopFraction Collatz.ZeroDigit Collatz.HiddenDigits Collatz.BlockSources Collatz.MissingValues Collatz.ForcedEnd Collatz.FirstLoss Collatz.InverseLengths Collatz.FirstTime Collatz.ArrivalGaps Collatz.SyracuseCost Collatz.ExactCosts Collatz.LastGap Collatz.FirstCompanion Collatz.BinaryDelays Collatz.DelayedRecords Collatz.RecordCompanion Collatz.PathOrder Collatz.BestSource Collatz.BestProfile Collatz.WordTest Collatz.FreeTest Collatz.WordChoice Collatz.WinnerWord Collatz.WinningColumn Collatz.NewRival Collatz.PairOffset Collatz.WinningMass Collatz.WinningRows Collatz.WaitingRows Collatz.PowerRows Collatz.FirstWinner Collatz.CopyGap Collatz.RisingFloor Collatz.MarginCode Collatz.PartialPeriod Collatz.OnlyVisit Collatz.CornerRule Collatz.DueCopies Collatz.FirstSquares Collatz.WholeLayers Collatz.ProfileSums Collatz.ThreeSums Collatz.FixedRivals Collatz.CopyCutoff Collatz.CopyPrefix Collatz.ScreenRivals Collatz.RivalRange Collatz.SmallRivals Collatz.TestCopies Collatz.RelativeCost Collatz.RecoveryRows Collatz.ProfileCheck Collatz.StrideGap Collatz.LeastShift Collatz.MissIntervals Collatz.RowWinner Collatz.GapContest Collatz.OneBinary Collatz.LaterScore Collatz.OddVisitors Collatz.FallVisitor Collatz.ExceptionSize Collatz.SyracuseMinimum Collatz.OddCylinder Collatz.FallCharge Collatz.ClockError Collatz.ErrorWitness Collatz.LastRise Collatz.ErrorMaximum Collatz.RowReturn Collatz.ShortRival Collatz.LowStrip Collatz.CutLabels Collatz.GapStep Collatz.AllCuts Collatz.BracketTime Collatz.QuarterStep Collatz.WorstRow Collatz.TightWord Collatz.DistinctBlocks Collatz.RowMargin Collatz.BoundedCredit Collatz.AgreedBlock Collatz.RunOffsets Collatz.ManyMisses Collatz.ClosedWinner Collatz.VisitorGap Collatz.FallDuration Collatz.LocalVisitors Collatz.TwoPowers Collatz.VisitorScan Collatz.SameSource Collatz.PeriodLink Collatz.VisitWindow Collatz.WindowTest Collatz.WindowHeights Collatz.WindowPair Collatz.WindowCount Collatz.CloseLead Collatz.PairedRows Collatz.SlidingEdge Collatz.SharedDates Collatz.RoundingRoom Collatz.ExactHeights Collatz.ExactTail Collatz.ExactBlocks Collatz.RowBudget Collatz.MovingRow Collatz.ReadyRows Collatz.SteadyEstimate Collatz.FixedTarget Collatz.DiscoveryErrors Collatz.DatedPrediction Collatz.MissSchedule Collatz.ThreeLater Collatz.MissGrowth Collatz.TwoTables Collatz.ComponentCost Collatz.EntryCutoffs Collatz.GlobalCutoff Collatz.RecordMisses Collatz.LargerTables Collatz.PeakCertificate Collatz.CompleteClimbs Collatz.ExtraRows Collatz.CutoffPeriod Collatz.LeastCostPeriod Collatz.CostLevels Collatz.OneFallEstimate Collatz.SingleVisit Collatz.RecordEdge Collatz.FirstRun Collatz.RunFrequency Collatz.RunWindow Collatz.RunSearch Collatz.LastThree Collatz.SingleCutoff Collatz.EveryPeriod Collatz.OutsideCost Collatz.LastExit Collatz.SparseRepair Collatz.ShortWinner Collatz.FewRecords Collatz.OddRecord Collatz.RecordRun Collatz.TwoWait Collatz.ThreeDates Collatz.SecondTest Collatz.FallLag Collatz.RecordRivals Collatz.RecordWindow Collatz.RivalRows Collatz.RecordSearch Collatz.RecordExamples Collatz.FallSum Collatz.ResiduePairs Collatz.TwoFallCover Collatz.PeakInterval Collatz.Peak64 Collatz.Inverse64 Collatz.Timely Collatz.CutTree Collatz.CheckCut Collatz.WaitCount Collatz.SharpFarey Collatz.ShortRange Collatz.ExtendCounts Collatz.SharpCounter Collatz.DropClasses Collatz.DropDates Collatz.Forced64 Collatz.ModScreen Collatz.SplitScreen Collatz.ScreenDeadline Collatz.WordAddress Collatz.PieceSum Collatz.WordBarrier Collatz.CountWindow Collatz.WordGroups Collatz.PairAddress Collatz.CountDates Collatz.CountDeadline Collatz.ScreenCover Collatz.ReplayList Collatz.HalfInput Collatz.ExactWindow Collatz.SmallCorrection Collatz.PieceCost Collatz.CostCuts Collatz.CostPool Collatz.WindowSpace Collatz.OuterPiece Collatz.MeetOutput
```

### Checking the first-drop counter

[Chapter 48](book/Chapter48.html) proves exactness through
447 for all starts using the [small tree](Collatz/CutTree.lean)
and [two neighboring fractions](Collatz/SharpFarey.lean). It
also proves the [64-bit count](Collatz/ShortRange.lean),
[optimal increments and failure examples](Collatz/SharpCounter.lean)
by kernel checks. [LongRange](Collatz/LongRange.lean)
uses the native interval certificate for 125,742 steps.
The theorem for running maxima additionally uses the smaller
band computation. [Proofs](../research_report/drop_scores.md) ·
[Dependency report](drop_scores_verification.txt)

~~~sh
lake build Collatz.LongRange
lake env lean CheckDropScores.lean | diff -u drop_scores_verification.txt -
lake env leanchecker -v Collatz.LongRange
~~~

### Modular screening

[Chapter 49](book/Chapter49.html) proves the
[classification of extensions](Collatz/DropClasses.lean),
[exact possible dates](Collatz/DropDates.lean) and
[two counts](Collatz/Forced64.lean). [ModScreen](Collatz/ModScreen.lean)
proves the circular lookup, [SplitScreen](Collatz/SplitScreen.lean)
factors it, and [ScreenDeadline](Collatz/ScreenDeadline.lean)
reduces the deadline obligation to the surviving bits.
These modules are covered by the standard axiom audit
above. The [C++ implementation and measurements](../research_report/modular_screen.md)
are separate.

### Counting first drops on partial periods

[Chapter 50](book/Chapter50.html) proves the
[four-piece sum](Collatz/PieceSum.lean), [local word tests](Collatz/WordBarrier.lean)
and [rank formula](Collatz/CountWindow.lean). The main
[correctness theorems](Collatz/CountDates.lean) are
`DropScan.ranked_eq` and `DropScan.drops_by_ranks`.
[CountDeadline](Collatz/CountDeadline.lean) proves the
subtraction identity and the worked deadline through 8.
The audit above covers the formal modules. The
[64-bit measurements after step 64](../research_report/count_dates.md)
come from separate software.

### Time and memory for checking a deadline

[Chapter 51](book/Chapter51.html) proves the coverage obligation
([ScreenCover](Collatz/ScreenCover.lean), [ReplayList](Collatz/ReplayList.lean))
and the [exact correction](Collatz/SmallCorrection.lean) at every time.
See [StreamBound](../lean-mathlib/CollatzAnalysis/StreamBound.lean)
for the growth estimate with standard axioms. The unique cuts,
list bounds and window sizes are checked from
[PieceCost](Collatz/PieceCost.lean) to [OuterPiece](Collatz/OuterPiece.lean).
[MeetOutput](Collatz/MeetOutput.lean) gives the output identities.
Only the bound on the number of exceptions uses
[an explicit assumption](Collatz/HalfInput.lean) from Jha.
The [heap costs](../research_report/stream_search.md)
are written arguments. The core proofs use the audit above.

### Checking the 64-bit record

There are two independent computational proofs of the same
height bound. For the kernel proof follow [FallSum](Collatz/FallSum.lean)
and [ResiduePairs](Collatz/ResiduePairs.lean) to
[TwoFallCover](Collatz/TwoFallCover.lean). One cut at step 71
controls the whole table through step 73. [PeakInterval](Collatz/PeakInterval.lean)
and [Peak64](Collatz/Peak64.lean) give the exact interval of
table sizes, the unique winner and `FallResidue.maximum64_kernel`.
[Inverse64](Collatz/Inverse64.lean) proves the inverse result
at each intermediate date. [Chapter 47](book/Chapter47.html) ·
[Report](../research_report/peak_interval.md) ·
[Axioms](record64_kernel_verification.txt)

```sh
lake build Collatz.Inverse64 Collatz.Timely Collatz.CutTree Collatz.CheckCut Collatz.WaitCount Collatz.SharpFarey Collatz.ShortRange Collatz.ExtendCounts Collatz.SharpCounter Collatz.DropClasses Collatz.DropDates Collatz.Forced64 Collatz.ModScreen Collatz.SplitScreen Collatz.ScreenDeadline Collatz.WordAddress Collatz.PieceSum Collatz.WordBarrier Collatz.CountWindow Collatz.WordGroups Collatz.PairAddress Collatz.CountDates Collatz.CountDeadline Collatz.ScreenCover Collatz.ReplayList Collatz.HalfInput Collatz.ExactWindow Collatz.SmallCorrection Collatz.PieceCost Collatz.CostCuts Collatz.CostPool Collatz.WindowSpace Collatz.OuterPiece Collatz.MeetOutput
lake env lean Check64Kernel.lean | diff -u record64_kernel_verification.txt -
lake env leanchecker -v Collatz.FallSum Collatz.ResiduePairs Collatz.TwoFallCover Collatz.PeakInterval Collatz.Peak64 Collatz.Inverse64 Collatz.Timely Collatz.CutTree Collatz.CheckCut Collatz.WaitCount Collatz.SharpFarey Collatz.ShortRange Collatz.ExtendCounts Collatz.SharpCounter Collatz.DropClasses Collatz.DropDates Collatz.Forced64 Collatz.ModScreen Collatz.SplitScreen Collatz.ScreenDeadline Collatz.WordAddress Collatz.PieceSum Collatz.WordBarrier Collatz.CountWindow Collatz.WordGroups Collatz.PairAddress Collatz.CountDates Collatz.CountDeadline Collatz.ScreenCover Collatz.ReplayList Collatz.HalfInput Collatz.ExactWindow Collatz.SmallCorrection Collatz.PieceCost Collatz.CostCuts Collatz.CostPool Collatz.WindowSpace Collatz.OuterPiece Collatz.MeetOutput
```

The original proof by a compiled search is also available.

[DyadicPair](Collatz/DyadicPair.lean) pairs a start with a
negative trajectory. [BandFilter](Collatz/BandFilter.lean)
and [RecordTree](Collatz/RecordTree.lean) select the starts
that can still win by a deadline. [RecordCount](Collatz/RecordCount.lean)
sizes the search before enumerating any starts. The general
[certificate proof](Collatz/RecordNodes.lean) is in the
ordinary axiom check above. [SixtyFour](Collatz/SixtyFour.lean)
checks one witness by kernel reduction. Only its upper check
needs a native computation. The target is a maximum through
step 73 on 64-bit starts.

```sh
lake build Collatz.SixtyFour
lake env lean Check64.lean | diff -u record64_verification.txt -
lake env leanchecker -v Collatz.SixtyFour
```

## Counting small cycle values

[StepCounts](Collatz/StepCounts.lean) translates exact lengths
between ordinary and shortcut paths. It includes a rotation to
an odd input for cycles starting halfway through a shortcut.

[GridCut](Collatz/GridCut.lean) proves the upper-bound direction
of the Halbeisen–Hungerbühler comparison for integer cycles.
[LiftCut](Collatz/LiftCut.lean) shifts the cut to count small
odd inputs and gives their residue restrictions. See the
[guide](../guide/short_values.md) and the [companion estimates](../lean-mathlib/README.md#counting-small-cycle-values).

```sh
lake build Collatz.StepCounts Collatz.GridCut Collatz.LiftCut
lake env lean CheckStepCounts.lean | diff -u step_counts_verification.txt -
lake env leanchecker -v Collatz.StepCounts
lake env lean CheckGridCut.lean | diff -u grid_cut_verification.txt -
lake env lean CheckLiftCut.lean | diff -u lift_cut_verification.txt -
lake env leanchecker -v Collatz.GridCut Collatz.LiftCut
```

## Local window checks

[WindowRule](Collatz/WindowRule.lean) proves a common rule for
one row of any table. [WindowPlan](Collatz/WindowPlan.lean)
stops before a specified future climb. [SmallPlan](Collatz/SmallPlan.lean)
instantiates the fourteen rows used with the local interval proof.
Only [SmallTrees](Collatz/SmallTrees.lean) uses native evaluation
in this sequence. It checks 385 roots.
[LongPlan](Collatz/LongPlan.lean) checks the budgets and 64 sample
roots for sixteen rows. Two [external calculations](../research_directions/landing-period-2026-12-13/ACCOUNT.md#reproducing-the-check-for-98-nolean)
cover all 1,239 trees. The 1,175 roots outside the kernel remain
a separate premise.

```sh
lake build Collatz.SmallPlan
lake env lean CheckPlans.lean | diff -u plans_verification.txt -
lake env leanchecker -v Collatz.WindowRule Collatz.WindowPlan Collatz.SmallPlan
lake build Collatz.SmallTrees
lake build Collatz.LongPlan
lake env lean CheckLongPlan.lean | diff -u long_plan_verification.txt -
lake env leanchecker -v Collatz.LongPlan
```

See [the two resulting period bounds](../guide/short_periods.md)
and [the Mathlib replay](../lean-mathlib/README.md#bounds-without-an-external-interval).

## Bounds for the evaluators

[RunLimit](Collatz/RunLimit.lean) charges a later climb by the
number of intervening visits. [ReturnTrace](Collatz/ReturnTrace.lean)
keeps the same ordered cuts for both inequalities.
[PeriodTransfer](Collatz/PeriodTransfer.lean) turns any bound at
a minimum with verified coverage below it into a period bound for
the three evaluators, including the index map. Compare the
[proofs of 90, 96 and 98](../research_directions/landing-period-2026-12-13/ACCOUNT.md)
with the [separate Mathlib checks](../lean-mathlib/README.md#how-many-visits).

```sh
lake build Collatz.PeriodTransfer
lake env lean CheckTrace.lean | diff -u trace_verification.txt -
lake env leanchecker -v Collatz.RunLimit Collatz.ReturnTrace Collatz.PeriodTransfer
```

## A sharp bound on the error of the multiplier

[Anchor](Collatz/Anchor.lean) bounds the effect of the added ones
between landings, and [AnchorSharp](Collatz/AnchorSharp.lean) constructs
returns approaching equality at arbitrarily large minima. Build with
`lake build Collatz.AnchorSharp` and compare `lake env lean CheckAnchor.lean`
with [the axiom log](anchor_verification.txt). See the
[guide](../guide/return_charge.md) and the
[logarithmic form](../lean-mathlib/CollatzAnalysis/LogCut.lean).

## Binary windows and restarts

[WindowBits](Collatz/WindowBits.lean) proves the low-bit tree
sound. [WindowBound](Collatz/WindowBound.lean) replaces the
logarithmic potential by comparisons of powers.
[WindowSchedule](Collatz/WindowSchedule.lean) derives the restart
rule from 810 explicit tests after checking 48 small trees in the
kernel. Build with `lake build Collatz.WindowSchedule` and compare
`lake env lean CheckWindows.lean` with [the axiom log](windows_verification.txt).
The [proof of 96](../research_directions/landing-period-2026-12-13/PERIOD.md)
uses additional arguments and external computation.

## Whole words and suffixes

[LastSource](Collatz/LastSource.lean) isolates when some suffix can
certify a smaller start. [WholePath](Collatz/WholePath.lean) retains
a prescribed path. [IntegralWord](Collatz/IntegralWord.lean) proves
that an integer inverse of a positive target is positive and realizes
all its bits. Run `lake build Collatz.IntegralWord` and
`lake env lean CheckWholePath.lean` to reproduce the [checks](whole_path_verification.txt).
The [optional analysis](../lean-mathlib/README.md#inverse-words-and-short-cycle-counts)
supplies the power comparisons and the three pairs of counts.

## Read the Lean book

[Collatz in Lean](book/README.md) starts from the two maps, derives the
modular return test and sharp growth bound, and develops certified search
before the research chapters. Open `book/index.html` locally and click any
Lean name for its statement and proof. The prose lives in the Lean files.
[Results by question](book/results.html) groups the strongest conclusions
under each set of hypotheses. [Search Lean](book/lemma-index.html) includes public definitions,
theorems and lemmas in the core and Mathlib projects.
[Related work](book/related-work.html) has a thematic reading guide and
[searchable references](book/related-work.html#bibliography).
The HTML book and Lean sources are authoritative. The [PDF](book/Collatz-in-Lean.pdf)
is a conventional fallback [generated from the same pages](book/README.md#print-edition).

The [statement register](book/statements.html) links the guide and report
back to the book. In Chapter 2, [`rank_linear`](Collatz/Rank.lean)
bounds the initial search by $128x$. [`terminal_fibre`](Collatz/Branches.lean)
proves the [inverse description](../research_directions/landing-dynamics-2026-12-12/INVERSE.md)
of all positive inputs that land at 1 in one jump. Only 20 and 128 are
in the section. Use `lake build Collatz.Index` and
`lake env lean CheckReader.lean` to reproduce the
[axiom inventory](reader_verification.txt).

The [other formalizations](book/related-work.html#lit-formalization)
section links to the relevant papers and implementations.
[RationalDigits](Collatz/RationalDigits.lean) develops the base $3/2$
example from that review. It proves that three states suffice and are
necessary for immediate right-to-left halving and that the suffix
$121$ detects a visit. For a parity word with $h$ rises it gives
the exact gain of $h$ matching digits. See the
[15 axiom checks](rational_digits_verification.txt) and
[replay commands](../research_report/rational_digits.md#lean-scope).

The new [trace](Collatz/Trace.lean), [growth](Collatz/GrowthLab.lean)
and [search](Collatz/SearchLab.lean) lessons share the namespace
`Collatz.Lesson`. See the [19 axiom checks](lessons_verification.txt)
and [rebuild instructions](book/README.md#rebuild-and-check).

[VisitPieces](Collatz/VisitPieces.lean) in Chapter 11 relates the
number of visits to $20\bmod 27$ to the duration of the stretches
$26\to26$ needed for a large endpoint. Its decomposition and
[eight checks](visit_pieces_verification.txt) are elementary.
The analysis of the resulting integer linear forms continues
in [the separate project](../lean-mathlib/README.md).

[PeakReturns](Collatz/PeakReturns.lean) prescribes a long second
climb and any binary class at the second landing. [ShortestFork](Collatz/ShortestFork.lean)
uses this choice to compare two inverse paths even when **all**
greedy jumps have gap three. See the [six](peak_returns_verification.txt)
and [seven](shortest_fork_verification.txt) axiom checks and
[the order comparison](../research_directions/word-growth-2026-12-13/SHORTEST.md).

[FirstHeights](Collatz/FirstHeights.lean) supplies the integer cases
for [two sharp real-power bounds](../lean-mathlib/CollatzAnalysis/Heights.lean),
including the second equality family $2^{18n+14}-2$. See the
[case checks](first_heights_verification.txt) and [proof](../research_directions/word-growth-2026-12-13/HEIGHTS.md).

[LandingCost](Collatz/LandingCost.lean) keeps the whole fall count.
The [seven checks](landing_cost_verification.txt) cover the steps and
final run. [The real inequality and gap](../lean-mathlib/CollatzAnalysis/Cost.lean)
are unconditional.

[Extremal](Collatz/Extremal.lean) checks all equality parameters,
the exact jumps and an infinite family approaching the two-thirds
boundary. See the [twelve checks](extremal_verification.txt) and
[real equivalences](../lean-mathlib/CollatzAnalysis/Family.lean).

[PowerGap](Collatz/PowerGap.lean) proves that perfect jumps cannot
repeat, assuming a distance estimate between powers of two and three.
See the [seven checks](power_gap_verification.txt). The [separate derivation](../lean-mathlib/CollatzAnalysis/Rhin.lean)
uses a published lower bound on two logarithms as an explicit input.

[Sums](Collatz/Sums.lean) provides positive representations shared
between the two projects. The [nine checks](sums_verification.txt)
cover their arithmetic. See [the exponent-one bound](../research_directions/word-growth-2026-12-13/SPARSE.md)
for its use in the companion project.

[DigitCost](Collatz/DigitCost.lean) certifies a recursive minimum
at fixed term count. [WordCost](Collatz/WordCost.lean) applies it
to corrections on parity words. See the [fourteen](digit_cost_verification.txt)
and [nine](word_cost_verification.txt) checks and the [unrestricted-time
constraint](../research_directions/word-growth-2026-12-13/WORD_COST.md).

[SharedPrefix](Collatz/SharedPrefix.lean) shows how to fit many
parity words into prescribed bit lengths. See the [twelve checks](shared_prefix_verification.txt)
and the [finite counting theorem](../lean-mathlib/CollatzAnalysis/Trials.lean).

[Spacing](Collatz/Spacing.lean) proves that two rises after each
fall make every peak a record, even relative to starts inside the
blocks. See the [eleven checks](spacing_verification.txt) and the
[stronger density theorem](../research_directions/word-growth-2026-12-13/DENSITY.md).

[CleanWords](Collatz/CleanWords.lean) turns the spaced falls into
chains of first returns. See the [fourteen checks](clean_words_verification.txt)
and [the index growth theorem](../research_directions/word-growth-2026-12-13/INDEX.md).

[Rewind](Collatz/Rewind.lean) and [FixedBalance](Collatz/FixedBalance.lean)
compare arrivals at the same balance. [BalanceGap](Collatz/BalanceGap.lean)
handles unrestricted durations and [TwoRivals](Collatz/TwoRivals.lean)
gives [the complete list near the minimum](../research_directions/word-growth-2026-12-13/SECOND.md).
See the [signed comparison](rewind_verification.txt), [price](fixed_balance_verification.txt),
[all times](balance_gap_verification.txt) and [first three](two_rivals_verification.txt)
axiom checks.

[Dominance](Collatz/Dominance.lean) gives the two smallest
starts at a fixed shortcut time for words with spaced falls.
See the [argument](../research_directions/spaced-inverses-2026-12-13/README.md) and
[axiom checks](dominance_verification.txt).

[OddFront](Collatz/OddFront.lean) and [RiseDeficit](Collatz/RiseDeficit.lean)
cover [other arrival clocks](../research_directions/spaced-inverses-2026-12-13/DEPTH.md).
See the [odd depth](odd_front_verification.txt) and
[price](rise_deficit_verification.txt) checks.

[RivalStates](Collatz/RivalStates.lean) and [TwoDeficits](Collatz/TwoDeficits.lean)
give [all seven formulas](../research_directions/spaced-inverses-2026-12-13/STATES.md)
for rivals with one or two fewer rises. See the [transition](rival_states_verification.txt)
and [classification](two_deficits_verification.txt) checks.

[FiveSources](Collatz/FiveSources.lean) proves [the complete list in a time or size bound](../research_directions/spaced-inverses-2026-12-13/SECTION.md),
including the extra visit. See the [checks](five_sources_verification.txt).

[ArrivalScreen](Collatz/ArrivalScreen.lean) and [TenSteps](Collatz/TenSteps.lean)
prove the [sharp ten-step gap](../research_directions/return-rivals-2026-12-13/README.md)
for competitors with a common endpoint, balance and number of visits.
[EqualReturns](Collatz/EqualReturns.lean) translates it to the index map and
gives infinitely many pairs attaining equality in just two jumps.
Use `lake build Collatz.EqualReturns` and `lake env lean CheckTenSteps.lean`.
[All 26 checks](ten_steps_verification.txt) use only standard axioms.
The three finite prefix tables use kernel reduction.

## Unequal balances

In [Chapter 12](book/Chapter12.html) two paths agree on their endpoint
and number of visits. [Surplus](Collatz/Surplus.lean) bounds the cost of
extra falls. [LastEight](Collatz/LastEight.lean) reduces an unbounded
rise surplus to one kernel-checked table of $256\cdot5$ cases.
[RiseLaw](Collatz/RiseLaw.lean) and [FiveFalls](Collatz/FiveFalls.lean)
give the sharp bounds and converse. [ReturnFactor](Collatz/ReturnFactor.lean)
and [ReturnChain](Collatz/ReturnChain.lean) give infinite families.

[ReturnRatio](Collatz/ReturnRatio.lean) proves `Spread.landing_ratio_iff`
and `Spread.index_ratio_iff` for every return after the first. See the
[full statements](../research_directions/unequal-returns-2026-12-13/README.md).
Run `lake build Collatz.ReturnRatio`, then `lake env lean CheckReturnRatio.lean`.
The [50 checks](return_ratio_verification.txt) use at most the standard axioms.

[SpacedReturns](Collatz/SpacedReturns.lean) covers all jump counts,
including zero and one, and removes the positive-index guard
(`Spread.all_returns_iff`, `Spread.all_indices_iff`).
Run `lake build Collatz.SpacedReturns` and
`lake env lean CheckSpacedReturns.lean`. The
[eight checks](spaced_returns_verification.txt) need no additional axioms.

When second landings differ, [AgreementLimit](Collatz/AgreementLimit.lean)
bounds the number of remaining falls. [LastTen](Collatz/LastTen.lean)
uses the digit rule to check $1024\cdot7$ cases by kernel reduction.
[LaterGap](Collatz/LaterGap.lean) obtains the seven extra falls,
[ThirdReturn](Collatz/ThirdReturn.lean) builds an infinite family,
and [LaterRatio](Collatz/LaterRatio.lean) proves the sharp delay
of 19 (`Spread.later_time_iff`) and the exact ratio tests for both
maps (`Spread.later_returns_iff`, `Spread.later_indices_iff`).
Run `lake build Collatz.LaterRatio` and `lake env lean CheckLaterRatio.lean`.
All [27 checks](later_ratio_verification.txt) use only standard axioms.

[MinimumStarts](Collatz/MinimumStarts.lean) separates a least failure
in the section from the minimum on a cycle. It proves a bound for
five extra falls and an explicit progression, conditional on a
consecutive verified interval. Run `lake build Collatz.MinimumStarts`
and `lake env lean CheckMinimumStarts.lean`. See the
[12 checks](minimum_starts_verification.txt) and
[exact hypotheses](../research_directions/unequal-returns-2026-12-13/MINIMUM.md).
The separate [98-landing proof](../research_directions/landing-period-2026-12-13/ACCOUNT.md)
uses the verified interval and finite calculations outside Lean.
The [logarithm estimate](../lean-mathlib/CollatzAnalysis/Gelfond/README.md)
is checked in the optional Mathlib project.

## Growth at fixed time

[FixedTime](Collatz/FixedTime.lean) defines $M(k,t)$ in Chapter 1
and relates it to maximum excursion via integer thresholds.
[WordGrowth](Collatz/WordGrowth.lean) in Chapter 3 proves
the maximum through time $k$. For $n+2\le k$ it establishes the
equivalence at $t=k+3n$ between the endpoint threshold and at most
$n$ even inputs. The additive score keeps the exact state at each cut.
See [the formulas and scope](../research_directions/word-growth-2026-12-13/README.md)
and [axiom checks](word_growth_verification.txt).

[OneFall](Collatz/OneFall.lean) bounds the interval of possible winners
from the least even count and proves the next exact maximum.
[BinaryRoot](Collatz/BinaryRoot.lean) certifies the complete one-fall
search and the winning value at eight bits and ten steps. See the
[proof](../research_directions/word-growth-2026-12-13/FIRST.md) and
[checks](one_fall_verification.txt). Rebuild with `lake build Collatz.BinaryRoot`
and `lake env lean CheckBinaryRoot.lean`.

[DigitCover](Collatz/DigitCover.lean) and [FallLengths](Collatz/FallLengths.lean)
bound exceptions to a simultaneous estimate after the first compulsory
fall. [The asymptotic and Poisson arguments](../research_directions/word-growth-2026-12-13/NEAR.md)
are written proofs. [Checks](fall_lengths_verification.txt) cover
`lake build Collatz.FallLengths` and `lake env lean CheckFallLengths.lean`.

[CleanReturn](Collatz/CleanReturn.lean) compares paths with a common
section endpoint. [GreedyGap](Collatz/GreedyGap.lean) proves arbitrarily
bad greedy inversion at every fixed depth of at least two, even when
all greedy arrows grow with a single fall. See the
[formulas](../research_directions/word-growth-2026-12-13/GREEDY.md) and
[axiom checks](greedy_gap_verification.txt).

## Coordinated climbs

[Coordinated](Collatz/Coordinated.lean) proves growth from counts of
odd inputs, checks the 238-bit example through step 280 and proves that
unbounded hits with $m\le100n$ would give an exponent $46/29$. It also
verifies the wide block variant with exponent $149/94$, a modular stride
and a lower bound on window size for words with a shared parity prefix.
`word_iff` characterizes all starts of a parity word by one divisibility
test. `correction_append` splits its correction across two subwords.
The 280-step example has independent forward and divisibility proofs. The [finite Fourier arguments](../research_report/coordinated_climbs.md)
are written proofs. Reproduce the [eighteen axiom checks](coordinated_verification.txt)
with `lake build Collatz.Coordinated` and `lake env lean CheckCoordinated.lean`.

[Realize](Collatz/Realize.lean) discharges the count hypothesis in two
ways. `count_witness` works at any $m,n$ without a size bound.
`exists_gain` gives the count, the exact $m+17n$ bit length and the
integer gain together for every $n>0$, choosing $m$ in any interval
of $2^{20n-4}$ consecutive nonnegative integers. `prescribe` allows an
arbitrary parity suffix. The linear bound $m\le100n$ remains open for
unbounded $n$ with the required size. Run `lake build Collatz.Realize`
and `lake env lean CheckRealize.lean` for [six axiom checks](realize_verification.txt).

## Two long climbs

[PeakTail](Collatz/PeakTail.lean) proves the shifted exponential
upper bound, the exact rising-prefix test, the residue lift after
an extremal landing, and the existence and size of a second climb.
[Seven axiom checks](peak_tail_verification.txt) use standard axioms.
[The two-return optimality proof](../research_directions/landing-weights-2026-12-13/PEAKS.md)
uses the written minimum theorem and the sharp first-landing bound.

```sh
lake build Collatz.PeakTail
lake env lean CheckPeakTail.lean
python3 -B ../research_directions/landing-weights-2026-12-13/check_peaks.py
```

## Two first returns

[UnequalClocks](Collatz/UnequalClocks.lean) proves a divisibility
obstruction on two affine paths of unequal lengths, the resulting
bound on the shorter path's initial weight and the combined
inequality for two actual first returns.
[ReturnSuffix](Collatz/ReturnSuffix.lean) verifies the exact
suffix identity and odd-count bound used by the
[polynomial-time reconstruction](../research_directions/landing-weights-2026-12-13/RECONSTRUCT.md).
[Five axiom reports](unequal_verification.txt) use standard axioms.
The reconstruction algorithm itself has a written proof.
[The polynomial separation](../research_directions/landing-weights-2026-12-13/TWO.md) has a written proof.

```sh
lake build Collatz.UnequalClocks Collatz.ReturnSuffix
lake env lean CheckUnequal.lean
python3 -B ../research_directions/landing-weights-2026-12-13/check_two.py
```

## Least first predecessors

[The 48-rule formula](../research_directions/landing-weights-2026-12-13/MINIMUM.md) uses
[MinimumTail](Collatz/MinimumTail.lean) for the arbitrary odd run.
[MinimumRules](Collatz/MinimumRules.lean) proves correctness as a
first return for every matching row (`feasible`) and existence of a
matching row (`coverage`). Some row always costs at most $d+11$
steps, with $d=v_3(4f+3)$ (`exists_short_source`). The first match
costs at most $d+22$. [Eight axiom reports](minimum_verification.txt)
use no additional axioms. The first match's **minimality**,
the sharp bound of 11 even inputs and the densities are written
arguments with an exact Python certificate.

```sh
lake build Collatz.MinimumRules
lake env lean CheckMinimum.lean
python3 -B ../research_directions/landing-weights-2026-12-13/check_minimum.py
```

## Visitors to a landing

[The height estimate](../research_directions/landing-weights-2026-12-13/VISITOR.md) controls all even
inputs of a first return. [LandingVisitor](Collatz/LandingVisitor.lean)
proves `short_visitor`, `protected_cost`, `flat_protected`,
`lap_protected` and `twelve`. The last takes the floor and
the numerical merger inequality as hypotheses.
[Ten axiom reports](landing_visitor_verification.txt) use standard axioms.

```sh
lake build Collatz.LandingVisitor
lake env lean CheckLandingVisitor.lean
```

## Landing weights

[One weight controls both clocks](../research_directions/landing-weights-2026-12-13/README.md).
[LandingMarks](Collatz/LandingMarks.lean) bounds every mark in
a shifted landing gap using the ternary digits of the endpoint.
[LandingBalance](Collatz/LandingBalance.lean) proves the exact
balance identity and the bounds on growing segments and cycles.
[All 23 checks](landing_balance_verification.txt) use standard
axioms. The examples attaining both gap bounds are written proofs.

```sh
lake build Collatz.LandingMarks
lake env lean CheckLandingBalance.lean
python3 ../research_directions/landing-weights-2026-12-13/check_single.py
```

## Ranking marked returns

[Comparison with shortcut steps, cycles and landings](../research_directions/optimal-prefixes-2026-12-13/CYCLE_RANKS.md)
continues the argument below. [LandingRanks](Collatz/LandingRanks.lean)
identifies the same missed departures on $T$ and $J$ and proves
that long growing marked jumps cross the mod-27 section.
[CycleMarks](Collatz/CycleMarks.lean) counts marked visits and
isolates the reset at the minimum for a long deadline.
[LapArrivals](Collatz/LapArrivals.lean) bounds landings on constant
arrival intervals of a first lap. [All 19 checks](cycle_ranks_verification.txt)
use only standard Lean axioms.

```sh
lake build Collatz.LandingRanks Collatz.CycleMarks Collatz.LapArrivals
lake env lean CheckCycleRanks.lean
```

[The arithmetic ranking argument](../research_directions/optimal-prefixes-2026-12-13/RANKING.md)
continues Part XIV. [JumpGrowth](Collatz/JumpGrowth.lean) bounds
paths of $r$ jumps ending no lower than their start by $16r-5$ steps.
[FloorRank](Collatz/FloorRank.lean) characterizes all missed decreases
of an executable pair. [Arrivals](Collatz/Arrivals.lean) proves a
second rank never increases, with a repetition witness for short
visitors during a constant interval. [JumpBand](Collatz/JumpBand.lean)
restricts low missed jumps on such intervals to six residues.
The number of high misses per interval remains open.

[The 27 axiom checks](jump_band_verification.txt) use only standard
axioms for 22 results and one additional `native_decide` axiom for the five JumpBand
results. [Two jump examples](CheckJumpBand.lean) use kernel
reduction. Reproduce with Lean 4.37.0-rc1.

```sh
lake build Collatz.JumpBand
lake env lean CheckJumpBand.lean
python3 ../research_directions/optimal-prefixes-2026-12-13/check_jump_band.py
```

## Finite tuples and sparse tests

[Which sequences could need unbounded degree?](../research_directions/optimal-prefixes-2026-12-13/TUPLES.md)
separates the proof of an explicit time bound from its interpretation
using closure of primitive recursion. The finite bounds and the
following reductions were checked in Lean.

| Module | Verified result |
|---|---|
| [ExcursionGain](Collatz/ExcursionGain.lean), [Excursion](Collatz/Excursion.lean) | A prefix before the base through 32 costs at most $32\log_2 x+33V$ steps with $V$ marked inputs |
| [ExcursionRank](Collatz/ExcursionRank.lean), [ExcursionReturn](Collatz/ExcursionReturn.lean) | Executable `Collatz.Excursion.jump` and sufficient well-founded label on the returns |
| [TupleBound](Collatz/TupleBound.lean) | A bound on descent of any fixed-length tuple sequence |
| [Gap](Collatz/Gap.lean), [FirstOverrun](Collatz/FirstOverrun.lean) | A bounded test for smaller visitors transfers a time bound to all starts via `Collatz.Gap.reduce` |
| [Capped](Collatz/Capped.lean), [Valley](Collatz/Valley.lean) | Escape in the absence of nontrivial cycles and extraction of a minimum before a high point |
| [Thin](Collatz/Thin.lean), [ThinReturn](Collatz/ThinReturn.lean) | A decidable family of marked states with prescribed gaps and protected prefixes |
| [FiniteRank](Collatz/FiniteRank.lean), [Resets](Collatz/Resets.lean) | `Collatz.Thin.from_resets` bounds all stopping times from a bound on missed tuple decreases on the selected trajectories, assuming no nontrivial cycle |

Reproduce [12 checks](excursion_verification.txt) and
[28 further checks](thin_verification.txt) using the existing interval build.

```sh
lake build Collatz.ExcursionReturn Collatz.FirstOverrun Collatz.Resets
lean --version
lake env lean CheckExcursion.lean
lake env lean CheckThin.lean
```

Only standard axioms occur. The hydra analogy, typical-trajectory
application, recursion-theoretic conclusions and simultaneous
progression transfer have written arguments. No decreasing ordinal
rank or unconditional upper bound on all stopping times is supplied.

## Optimal prefixes

[Compare endpoints at equal balance](../research_directions/optimal-prefixes-2026-12-13/README.md),
allowing either path to have crossed that balance earlier.
A prefix is optimal if the pair of elapsed time and source index
is lexicographically least. The source is $9n-1$ for index $n$.

| Lean module | What is verified |
|---|---|
| [Optimum](Collatz/Optimum.lean) | Two explicit unequal-time matches (`comparison_examples`), decidable comparison, existence of an optimum, preservation on all prefixes, transfer of failure |
| [Gain](Collatz/Gain.lean) and [Inflation](Collatz/Inflation.lean) | Growth of the winning source, rational block bound |
| [Horizon](Collatz/Horizon.lean) | `Collatz.Optimum.criterion22` reduces Collatz to reaching 1 or losing optimality by $2^{22}$ times the bit length of each positive index. It proves the implication only. |
| [Premerge](Collatz/Premerge.lean) | `Collatz.Premerge.classification` characterizes arms with common bits followed by a 0 versus 1 merger using a signed trajectory to −1 |
| [PowerLift](Collatz/PowerLift.lean) | `Collatz.PowerLift.exists_pow` finds a power of three for every target 3 modulo 8 in any full period at binary precision at least three |

Reproduce the [21 axiom checks](optimum_verification.txt) with
the existing interval build available.

```sh
lake build Collatz.Horizon Collatz.Premerge Collatz.PowerLift
lean --version
lake env lean CheckOptimum.lean
```

Only standard axioms occur. The cycle refinements using Bařina's
bound, the prefix counts, sparse examples, first-entry estimates
and one-mismatch enumeration use written arguments or separate
checks. The new modules use no native decision procedure.

## Inverse competition

For the [record clock on 9n−1](../research_directions/inverse-competition-2026-12-13/README.md)
write K for least sources of positive outputs at a given depth.

| Lean module | What is verified |
|---|---|
| [Competition](Collatz/Competition.lean) | Nested K, the empty-intersection equivalence, powers-of-two families, 52 against 39 |
| [StripOne](Collatz/StripOne.lean) | A balanced meeting and the sharp prefix bound −1 |
| [Deficit](Collatz/Deficit.lean) | Prefix score and first word for a least shortcut failure |
| [PositiveCompetition](Collatz/PositiveCompetition.lean) | A progression beaten at the next depth, for every depth |
| [ValuationGate](Collatz/ValuationGate.lean) | The first valuation exclusion after an even input |
| [Shadow](Collatz/Shadow.lean) | Signed integer inequality and the extremal cycle used in the tail test |
| [ResidueProduct](Collatz/ResidueProduct.lean) | Affine numerator, cancellation and product of two residue codes |

Reproduce the [axiom receipt](competition_verification.txt) with
the following short incremental checks in this directory.

```sh
lake build Collatz.Competition Collatz.StripOne Collatz.Deficit Collatz.PositiveCompetition Collatz.ValuationGate Collatz.Shadow Collatz.ResidueProduct
lean --version
lake env lean CheckCompetition.lean
```

The [full tail test](../research_directions/inverse-competition-2026-12-13/PADDING.md), simple-arc correction,
entropy arguments and exact rates use written proofs. The receipt
lists 21 checks with at most the standard axioms. It requires
neither a rerun of the large interval verification nor native evaluation.

## Prescribed first arrivals

[`Ternary.prescribed`](Collatz/Ternary.lean) fixes a parity prefix
and a ternary residue, then reaches a target coprime to 3 with one
more odd input at every sufficiently late exact time.
[`Replay.terminating`](Collatz/Replay.lean) realizes every finite
expansion word on paths terminating under all five maps.
[Read the precise quantifiers and build instructions](../research_directions/shifted-runs-2026-12-12/PASSAGE.md).

## Sequences and record predecessors

| Module in `Collatz` | Verified statements | Written extensions |
|---|---|---|
| [Subset](Collatz/Subset.lean) | `subset_sum_growth` and `subset_sum_mod` for any sequence of units | [Arbitrary progressions and both clocks](../research_directions/shifted-runs-2026-12-12/COUNTS.md) |
| [WindowRank](Collatz/WindowRank.lean) | `segment`, `profile_eq`, `obstruction`, `no_rank` for an explicit 19-step witness and arbitrary well-founded relations | [All window lengths, polynomial valuations and genuine landings](../research_directions/shifted-runs-2026-12-12/WINDOW_RANK.md) |
| [TwoSided](Collatz/TwoSided.lean) | `two_sided`, `ordered`, `copy_cost` for finite arcs | [Cycle words and their separation](../research_directions/shifted-runs-2026-12-12/MECHANICAL.md) |
| [Double](Collatz/Double.lean) | `Record.double_least`, `doubleCore_path`, `double_image_iff`, `double_conjecture_iff`, `doubleStep_contraction`, `triple_counterexample` | [Counting the three-step image and its least sources](../research_directions/shifted-runs-2026-12-12/TRIPLE.md) |
| [Strip](Collatz/Strip.lean) | `Record.strip_exit`, `strip_growth`, `strip_compare` for the arithmetic of a reverse block | [Uniform path bound and computable densities at every depth](../research_directions/shifted-runs-2026-12-12/STRIP.md) |

Reproduce the [axiom check](transitions_verification.txt) from this
directory with the pinned Lean 4.37.0-rc1. These modules were checked
incrementally using the existing imports. This command does not request
a new interval verification.

```sh
lake build Collatz.Double Collatz.Replay Collatz.Subset Collatz.TwoSided Collatz.WindowRank Collatz.Strip
lake env lean CheckTransitions.lean
```

## Absolute initial interval

For the largest interval in this project see
[Chapter 44](book/Chapter44.html). Both maps reach 1 from every
positive start through $2^{32}$. The latest first drops are
447 shortcut and 729 ordinary steps. The all-time peak on
the shortcut clock is $M(32,189)$, and the [inverse problem](Collatz/DropTable.lean)
for that height reduces to five visits.

```sh
lake build Collatz.DropNative
lake env lean CheckDrop32.lean
```

[DropNative](Collatz/DropNative.lean) contains `DropScan.reaches32`,
`ordinary32`, `deadline32`, `record32`, `gate32`, `least32` and
their ordinary-clock counterparts. See the [axiom receipt](drop32_verification.txt).
One `native_decide` axiom supplies `DropScan.checked32`.
[DropClock](Collatz/DropClock.lean), [DropBlocks](Collatz/DropBlocks.lean),
[DropTree](Collatz/DropTree.lean), [DropPeak](Collatz/DropPeak.lean),
[DropWitness](Collatz/DropWitness.lean), [DropInverse](Collatz/DropInverse.lean),
[DropTable](Collatz/DropTable.lean) and [DropOrdinary](Collatz/DropOrdinary.lean)
are independent of it. Use the Lake build above so the small
[checker library](PrefixScan.lean) is compiled and loaded.

Import [`Collatz.PrefixMerge`](Collatz/PrefixMerge.lean) for the
kernel-only theorems `Collatz.Prefix.reaches22` and `Collatz.Prefix.ordinary22`
on all positive inputs through $2^{22}$. [The comparison with Barina](../research_directions/certified-prefix-2026-12-12/BARINA.md)
includes [the replay](prefix_merge_verification.txt) and a separate
[unequal-time lifting rule](Collatz/PrefixLift.lean).

[`Collatz.Prefix.reaches20`](Collatz/Prefix.lean) proves convergence
of the shortcut map on $1\le x\le2^{20}$, with the ordinary-map
corollary `Collatz.Prefix.ordinary20`. Import `Collatz.Prefix`.
See the [proof, reproduction commands and 64-bit scaling analysis](../research_directions/certified-prefix-2026-12-12/README.md)
and [replay receipt](prefix_verification.txt).

[The optional timing example](CheckPrefixNative.lean) imports the
existing build. Its native axiom is confined to the benchmark.
See [the measured comparison](../research_directions/certified-prefix-2026-12-12/COST.md)
for the two ways of running the same tactic and the C++ control.

## Record steps and shifted runs

The [research log and full build commands](../research_directions/shifted-runs-2026-12-12/README.md#reproduce)
cover the accelerated landing maps and a second sampling rule on
$9n-1$. Use [`Record.step`](Collatz/Record.lean) for the first
odd-excess record, [`Record.first`](Collatz/Inverse.lean) for its
smallest predecessor on the positive range and
[`Record.induced`](Collatz/Induced.lean) for the induced map on
canonical inputs. The [clock comparison](../research_directions/shifted-runs-2026-12-12/CLOCKS.md)
explains the relation to `Nine.step` and the older landing index.
See [CheckShift.lean](CheckShift.lean) and [the kernel receipt](shift_verification.txt).

## Sparse visits

The later [general theorem](Collatz/Sparse.lean) gives nested ternary
tests and an adaptive set of density zero visited infinitely often by
every index orbit avoiding zero. Import `Collatz.Sparse` for the theorem
and `Collatz.Sparse.sparseStep`. See the
[proof outline and examples](../research_directions/sparse-formalization-2026-12-12/README.md).

## Run the project

With Elan installed, from the repository root run

```sh
cd lean
lake build Collatz Collatz.Sparse
lake env lean Check.lean
lake env lean CheckSparse.lean
lake env leanchecker -v Collatz
```

The [toolchain](lean-toolchain) is **Lean 4.37.0-rc1**. Only the bundled standard library is needed. The last command replays the project through the kernel. The [original run](verification.txt) covers the initial six modules. The [sparse run](sparse_verification.txt) covers 32 modules and includes the [new checks](CheckSparse.lean).

## Which map should I call?

Let $S$ be the positive integers $x\equiv20\bmod27$. From $x\in S$, take one shortcut step and then stop at the first visit to $S$ or to 1. Taking one step first prevents the immediate time-zero answer.

* `cycleStep : CycleVisit → CycleVisit` is the requested self-map on visits to $S$ on a nontrivial shortcut cycle. `enter` turns any point on such a cycle into a visit. The input carries proofs of membership and periodicity. Lean erases those proofs. The algorithm never needs the period or a test deciding whether an arbitrary start is periodic.
* `next? : Nat → Option Nat` runs the same search on concrete numbers. Inputs outside $S$ are rejected. On $S$, `none` means there is no later visit, proved by `none_iff_no_return`. A successful return by itself says nothing about periodicity.
* `gap x` counts shortcut steps to the next stop. `jumps i x` computes $i$ successive returns, propagating `none`.

```lean
import Collatz
open Collatz

#eval next? 47     -- some 182
#eval gap 47       -- 6
#eval jumps 3 47   -- some 263
#eval next? 74     -- some 20
#eval next? 20     -- none
```

For instance $47\to71\to107\to161\to242\to121\to182$ has its first positive visit at step six. These are examples of the total evaluator. No nontrivial positive cycle is known.

## Proof in five files

| File | What is proved |
|---|---|
| [Basic](Collatz/Basic.lean) | `ordinary`, `T`, iteration, positive periodic orbits and the two conjectures. `reaches_one_iff` proves pointwise convergence equivalence. |
| [Rank](Collatz/Rank.lean) | `rank_drop` gives a strict natural-number decrease outside $\{1\}\cup S$. The finite certificate `edges` is checked by kernel reduction. |
| [Hit](Collatz/Hit.lean) | `first_hit` proves the bound and minimality. `cycle_hits_20` and `ordinary_cycle_hits_20` treat both conventions. `sufficient` reduces the conjecture to convergence on $S$. |
| [Return](Collatz/Return.lean) | `first_return` proves membership, first positive time, a return within any period and a path back. `all_visits` and `returns_periodic` show that no visits are skipped and periodicity survives. |
| [Loops](Collatz/Loops.lean) | `cycle_iff_return_loop` gives the local equivalence. `exists_cycle_iff` proves that a nontrivial shortcut cycle exists exactly when the executable return map has a positive loop on $S$. |

### Why the search always stops

For most residues use $R(x)=w(x\bmod27)x$ with the following weights.

| Residues | Weight |
|---|---:|
| $1,7,19,25$ | 48 |
| $2,11,14,23$ | 28 |
| $4,8,17,22$ | 16 |
| $5,10,16$ | 64 |
| Multiples of 3 | 128 |
| $13,20,26$ | 4 as an upper bound only |

For the last row take ranks $1,0,2+v_2(x+1)$ respectively. They are at most $4x$ for positive $x$. An input at residue 13 leads to 20. At residue 26 an even input leads to 13, while an odd input stays at 26 and consumes one factor of two from $x+1$.

For every other residue, the 54 parity and residue cases give $w'<2w$ on even steps and $5w'<3w$ on odd steps. Since $T(x)\le5x/3$ for odd $x>1$, the rank drops strictly until a stop. Thus the initial search takes at most $R(x)$ steps and the positive return search at most $1+R(Tx)$. Neither search needs to guess a cutoff.

The rank can increase again when leaving $S$. The construction gives a finite computation for one return. It does not establish convergence of all iterates, decide whether all cycles are trivial, or exclude a divergent orbit.

## Reading a single column

[DigitReading](Collatz/DigitReading.lean) prescribes a bit of
the exact iterates. [DigitShadow](Collatz/DigitShadow.lean)
identifies all finite machine lifts. [DigitStream](Collatz/DigitStream.lean)
builds the class in one pass. [DigitTrace](Collatz/DigitTrace.lean)
detects eventual periodicity. [DigitCycle](Collatz/DigitCycle.lean)
and [DigitSpan](Collatz/DigitSpan.lean) prove a deadline assuming
`Digit.Faithful`. [Examples](Collatz/DigitExamples.lean) include
a sharp coefficient and two finite lifts. The core
[36 queries](readings_verification.txt) use no native evaluation.
The [application at bit 63](../lean-mathlib/CollatzAnalysis/HighDigit.lean)
uses the compiled exact 32-bit interval check via the sign theorem.

```sh
lake build Collatz.DigitExamples Collatz.DigitStream
lake env lean CheckReadings.lean | diff -u readings_verification.txt -
```

## The error on a high simple path

[ScorePrefix](Collatz/ScorePrefix.lean) tests a prefix score
and [ScoreTree](Collatz/ScoreTree.lean) evaluates the
weights by recursion on depth and score. [ScoreClocks](Collatz/ScoreClocks.lean)
assumes a correction below $4/3$ to locate records.
[ScoreSource](Collatz/ScoreSource.lean) assumes a correction
below $30/11$ and a finite interval to bound the size
of rivals. [The 23 checks](score_verification.txt) have
no native dependency. For the discharges see
[the Mathlib proof](../lean-mathlib/CollatzAnalysis/ScoreRecords.lean)
and [the escape corollaries](../lean-mathlib/CollatzAnalysis/ScoreEscape.lean).

```sh
lake build Collatz.ScoreSource
lake env lean CheckScore.lean | diff -u score_verification.txt -
```

## A cost per overflow

[OverflowArc](Collatz/OverflowArc.lean) reduces the proof to
one exact path. [OverflowPiece](Collatz/OverflowPiece.lean)
includes the wrap. [OverflowJoin](Collatz/OverflowJoin.lean)
multiplies the inequalities. [OverflowSign](Collatz/OverflowSign.lean)
and [OverflowBits](Collatz/OverflowBits.lean) apply the result
to the exact orbit. Of [28 core queries](overflow_verification.txt)
only `Overflow.calibrated` uses the compiled exact height check.

```sh
lake build Collatz.OverflowBits
lake env lean CheckOverflow.lean | diff -u overflow_verification.txt -
```

## All binary positions

[ResidueDrop](Collatz/ResidueDrop.lean) extracts a quantitative
drop from the compiled check through $2^{32}$.
[ResidueScan](ResidueScan.lean) computes a rounded budget,
[ResidueBase](Collatz/ResidueBase.lean) proves its correctness
and [ResidueNative](Collatz/ResidueNative.lean) includes the
compiled check through $2^{20}$.
[ResidueConsequences](Collatz/ResidueConsequences.lean)
takes the resulting error bound as a premise. Its discharge
is in [AllWidths](../lean-mathlib/CollatzAnalysis/AllWidths.lean).
See the [14 core queries](residue_verification.txt).

```sh
lake build Collatz.ResidueDrop Collatz.ResidueNative Collatz.ResidueConsequences
lake env lean CheckResidue.lean | diff -u residue_verification.txt -
```

## Inverse paths in a convergence test

[InverseTable](Collatz/InverseTable.lean) defines the
score recursion. [InversePass](Collatz/InversePass.lean)
identifies the profile test. See
[InverseMask](Collatz/InverseMask.lean) and
[InverseCertificate](Collatz/InverseCertificate.lean)
for the interval reduction. [InverseExample](Collatz/InverseExample.lean)
uses kernel reduction at eight odd steps. The concluding
machine theorems in [MachineExtra](Collatz/MachineExtra.lean)
use the existing `DropScan.checked32`. See the
[43 queries](rivals_verification.txt).

```sh
lake build Collatz.MachineExtra Collatz.InverseExample
lake env lean CheckRivals.lean | diff -u rivals_verification.txt -
```

## A high unsigned interval and three bits of exact orbits

[BandScan](BandScan.lean) combines 25 odd-to-odd transitions
with 33 forward steps. [BandRecords](Collatz/BandRecords.lean)
takes the result of the computation as a hypothesis and
checks both witnesses in the kernel.
[BandSharp](Collatz/BandSharp.lean) uses `Band.checked`
to prove uniqueness and the sharp deadlines of 87, 95 and
96. [BandClass](Collatz/BandClass.lean) transfers the
95-value record to **exact** orbits. The explicit 158-bit
representative is a kernel calculation. The lower cutoff
and congruences in [BandLeast](Collatz/BandLeast.lean)
also use the older `DropScan.checked32`.

[BandExactScan](BandExactScan.lean) is a separate forward
test for exact values. [BandExact](Collatz/BandExact.lean)
uses only `Band.checkedExact` as extra evaluation axiom.
The exact maximum is 82 values. See the
[85 queries](band_verification.txt) and the
[reproduction notes](../research_directions/inverse-error-2026-12-15/README.md#35-the-upper-interval).

```sh
lake build Collatz.BandLeast Collatz.BandClass Collatz.BandExact
lake env lean CheckBand.lean | diff -u band_verification.txt -
```

## Counting two columns and unsigned termination

[ExactCharges](Collatz/ExactCharges.lean) proves that
the best constants in the finite and unbounded domains
coincide. [ScoreBridge](Collatz/ScoreBridge.lean) gives
the all-width termination criterion without a native
assumption. [ExactCharges32](Collatz/ExactCharges32.lean)
uses `Digit.checked` for the upper bound of 104 and
kernel reduction for the 184-bit exact witness.
[ExactCharges64](Collatz/ExactCharges64.lean) separately
uses `DropScan.checked32` for the stronger fraction on
all prefixes at bit 63. See the
[36 queries](charge_verification.txt).

```sh
lake build Collatz.ExactCharges32 Collatz.ExactCharges64
lake env lean CheckCharge.lean | diff -u charge_verification.txt -
```

## A first drop or a set digit

[QuietBound](Collatz/QuietBound.lean) and
[QuietPeak](Collatz/QuietPeak.lean) prove the peak and
representative reductions. [QuietPower](Collatz/QuietPower.lean)
and [QuietCriterion](Collatz/QuietCriterion.lean) use
`Overflow.SmallError` for the exponential families.
[QuietTest](Collatz/QuietTest.lean) includes the nine-bit
example by kernel reduction. None of these
[42 queries](quiet_verification.txt) needs native
evaluation. [QuietHeight](../lean-mathlib/CollatzAnalysis/QuietHeight.lean)
supplies the multiplier hypothesis.

```sh
lake build Collatz.QuietTest
lake env lean CheckQuiet.lean | diff -u quiet_verification.txt -
```

## Leading positions in fourteen values

[BitRows](Collatz/BitRows.lean) bounds the effect of
discarded binary digits. [BitViews](Collatz/BitViews.lean)
proves the dynamic program correct. [TopGrid](Collatz/TopGrid.lean)
and [TopTwelve](Collatz/TopTwelve.lean) reduce the theorem
to a single compiled check in [TopTest](Collatz/TopTest.lean).
Both counterexamples are kernel reductions. See the
[17 queries](top_bits_verification.txt).

```sh
lake build Collatz.TopTwelve
lake env lean CheckTopBits.lean | diff -u top_bits_verification.txt -
```

## Which pairs of zero bits limit growth?

[GapGraph](Collatz/GapGraph.lean) through [GapGain](Collatz/GapGain.lean)
prove the least separation of two fixed clear bits permitting
unbounded exact gain. The 64-bit consequence is in
[GapNearby](Collatz/GapNearby.lean). One compiled check
[GapTest](Collatz/GapTest.lean) enters the upper bounds.
The examples at separations six and twelve and the small
table of centers use kernel proofs. See the
[60 queries](gap_verification.txt).

```sh
lake build Collatz.GapGain
lake env lean CheckGap.lean | diff -u gap_verification.txt -
```

## Parity words across machine widths

[WidthDigits](Collatz/WidthDigits.lean) through [WidthTable](Collatz/WidthTable.lean)
give a test by rotation and a period bound for both signs
of the multiplier. [WidthSeven](Collatz/WidthSeven.lean)
through [WidthMany](Collatz/WidthMany.lean) classify the
seven-step family and prove the growth and digit formulas
on exact inputs. Only the spacing corollary in
[WidthCompare](Collatz/WidthCompare.lean) uses the compiled
check from Chapter 60. See the [65 queries](width_verification.txt).

```sh
lake build Collatz.WidthMany Collatz.WidthCompare
lake env lean CheckWidth.lean | diff -u width_verification.txt -
```

## Counting missing bit positions

[FiveTraces](Collatz/FiveTraces.lean) through [FiveSharp](Collatz/FiveSharp.lean)
prove the sharp 59-position result for exact gains.
[FiveBefore](Collatz/FiveBefore.lean) and [LapColumns](Collatz/LapColumns.lean)
include the local 201-input result and at least 60 positions
on a wrapping lap. The two upper bounds on omissions use
compiled checks of the graph and the small starts.
[LapProjection](Collatz/LapProjection.lean) and
[LapTimes](Collatz/LapTimes.lean) prove preservation of overflow
and return times without those checks. See
[FiveIllustration](Collatz/FiveIllustration.lean) for examples
and the [43 queries](five_verification.txt) for dependencies.

```sh
lake build Collatz.FiveIllustration Collatz.LapTimes
lake env lean CheckFive.lean | diff -u five_verification.txt -
```
