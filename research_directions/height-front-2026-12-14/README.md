# High values in a finite table

[Guide](../../guide/fall_clock.md#the-precise-binomial-input) ·
[Proofs](../../research_report/fall_clock.md#what-lean-needs-from-the-binomial-law) ·
[Chapter 13](../../lean/book/Chapter13.html) ·
[Earlier work](../fall-clock-2026-12-14/README.md)

Start with each $0\le x<N$ and take $0$ through $t$ shortcut steps.
Count a value only once even if several paths or several columns
contain it. We want to know how **many** very high states appear and
**when**. See [the separate record problem](../../research_report/fall_clock.md#the-64-bit-example)
for the largest single entry.

## A conditional transfer and an unconditional comparison

The inverse profile gives the limiting count at fixed time and
threshold as $N$ increases. The [finite comparison](../../lean-mathlib/CollatzAnalysis/BinomialBounds.lean)
bounds changes with time using sums of two translated functions.
The [expansion](../../lean-mathlib/CollatzAnalysis/BinomialExpansion.lean)
identifies the exact binomial probabilities. No probabilistic
hypothesis enters either proof.

[Splitting the deadline](../../lean-mathlib/CollatzAnalysis/SplitWindow.lean)
into two parts gives enough room to use the two earlier quadratic
estimates. The [transition](../../lean-mathlib/CollatzAnalysis/Transition.lean)
then uses one external theorem on the binomial distribution. The normal
limit is established mathematics. The reduction to it for overlapping
Collatz paths is the part being checked here. For scope and literature
see [the report](../../research_report/fall_clock.md#which-normal-distribution-is-this).

## The finite answer

[The error bound](../../research_report/fall_clock.md#high-values-in-an-actual-table)
is uniform in the height, even when the initial interval is
shorter than a binary period. [RootPath](../../lean/Collatz/RootPath.lean)
proves the endpoint formula from the permitted residue.
[FiniteLimits](../../lean-mathlib/CollatzAnalysis/FiniteLimits.lean)
covers the case $N=2^t$. See [the Lean inventory](../../lean-mathlib/README.md#estimates-for-the-actual-table)
for the intervening proofs and replay commands.

For the [worked examples](central.txt) run

```sh
python3 -I -S central.py | diff -u central.txt -
```

The [script](central.py) compares direct iteration with
insertion of the affine progression for each word, including
ties and empty samples, for 1,941 choices of cutoff,
threshold and deadline. It then uses direct iteration alone
for the five central tables and two splits by height. The examples test conventions.
They do not establish the limit or estimate its error.

## What changes when we sum the values?

The [midpoint](../../lean-mathlib/CollatzAnalysis/BinomialMidpoint.lean)
no longer needs an external input. A second argument uses
only the estimates away from the middle. The area under
the normalized count determines the sum of the different
values, by [differentiating the capped weight](../../research_report/fall_clock.md#the-second-moment-of-the-best-multiplier).
For $256^n$ starts through step $8n$, [almost all the values
carry half the sum](../../lean-mathlib/CollatzAnalysis/HalfHeight.lean).
The $432^n$ cut is chosen halfway along the log-height interval.
The discarded values have a particularly simple [mean](../../research_report/fall_clock.md#two-different-means).

## First appearances

[DiscoveryHeight](../../lean/Collatz/DiscoveryHeight.lean) gives the
integer rule with $N=16$. The [general theorem](../../research_report/fall_clock.md#height-at-the-moment-of-discovery)
separates the discovery fraction, the weight with a different
cut at each time and the distribution for just a single new
column. See the [Lean modules](../../lean-mathlib/README.md#height-at-the-time-of-first-discovery)
for assumptions and replay commands. The proof of the integer
half-sum rule does not need the central limit theorem.

Reproduce the [comparison](discoveries.txt) for $256$ and
$65{,}536$ starts, including the overlap between the fixed
cutoff and the early columns.

```sh
python3 -B -S discoveries.py | diff -u discoveries.txt -
```

## Which test can the time predict?

[One time cut](../../research_report/fall_clock.md#a-finite-bound-for-the-fixed-test)
predicts a fixed height with vanishing error by weight. [Every prediction](../../research_report/fall_clock.md#any-forecast-for-the-moving-test)
of the moving test using only time misses half the weight in the
limit, even optimizing per table. The [four equal shares](../../lean-mathlib/CollatzAnalysis/TwoTests.lean)
follow. The last lines of [the output](discoveries.txt) give the
four exact sums, the weight of the disagreement between time and
fixed height, and the cost of picking the heavier side of the
moving test at every step. [The more precise leading term](../../research_report/fall_clock.md#the-best-time-rule-for-a-fixed-cut)
for the fixed cut follows from a [two-endpoint formula](../../lean-mathlib/CollatzAnalysis/EndpointPrice.lean).
[The cost and the high mean](../../lean-mathlib/CollatzAnalysis/StirlingCenter.lean)
now have exact constants in Lean without a central limit theorem.

## Near the maximum

[Chapter 14](../../lean/book/Chapter14.html) counts the largest
entries. [The exact top three](../../lean/Collatz/ThreeHigh.lean)
and [the window for every path](../../lean/Collatz/HighWindow.lean)
are core Lean results. [Ballot counting and the binomial bound](../../lean-mathlib/README.md#near-the-maximum-of-the-table)
give matching orders for the number of different values. The
[proof and comparisons](../../research_report/fall_clock.md#near-the-maximum-of-a-finite-table)
explain how this changes the interpretation of the central count.

Check every multiplicity independently with forward paths and
affine progressions, including the strict occurrence window, the
exact top three, the ballot lower bound and the finite cover.

```sh
python3 -B -S near.py | diff -u near.txt -
```

In [the output](near.txt), “guaranteed” is the ballot count
at the second threshold, “earliest” the first column to reach it,
and “new at t” counts high entries that are missing at all earlier
times. Even for $d=2$ the actual counts fluctuate.

## At the boundary

The central count is larger by [a square-root factor](../../lean-mathlib/CollatzAnalysis/CenterCount.lean)
than a direct binomial comparison would suggest. Each fixed
percentile of [first appearances](../../lean-mathlib/CollatzAnalysis/DiscoveryPercentile.lean)
also lies a square-root number of columns from the end.
The [general clock lemma](../../lean-mathlib/CollatzAnalysis/Reindex.lean)
allows reversal and repetition in the observation times.

In a table twice as long as the central time, [the high values
found in the first and second halves](../../research_report/fall_clock.md#equal-counts-with-unequal-sums)
have equal limiting fractions at every fixed multiple of the
cutoff. Their shares of the high sum tend to zero and one.
The extra lines of [the discovery experiment](discoveries.txt)
compare those groups for $n=1,2$. These small examples have
changed substantially by the second observation and still lie
far from their limits.

[Raising the cutoff](../../research_report/fall_clock.md#raising-the-cutoff-in-both-groups)
distinguishes the groups even by count once the displacement
on the log scale exceeds the square-root range. The [means](../../lean-mathlib/CollatzAnalysis/GroupMeans.lean)
divided by $432^n$ have orders $\sqrt n$ and $n$.
An exact [endpoint calculation](../../lean-mathlib/CollatzAnalysis/WalkRamp.lean)
estimates occupation times for the comparison walk, with
a uniform additive error after multiplication by the drift.

## Height and time on the same list

[The ratio of two sums](../../research_report/fall_clock.md#height-and-the-time-left)
compares height in units of the cutoff with the time left at
first discovery. For [the examples](ages.txt) run

```sh
python3 -B -S ages.py | diff -u ages.txt -
```

[The check](ages.py) records first appearances along the rows
and separately accumulates sets by column. It compares total
time with the sum of the earlier counts. The two central tables
at $t=12,16$ give a sense of how slowly the ratio can approach
its limit. The top three entries give an independent check
where the whole ratio can be written down exactly.

## Questions to separate

- Can the same law hold when the deadline exceeds the bit length
  by a fixed fraction?
- Can we remove the extra starts from the one-column law at the
  exact binary deadline?
- Can a rising record control any one of these counts?
  Keep the same starts and the same clock in either comparison.
