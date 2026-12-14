# How many high points survive local comparisons?

[Guide](../../guide/isolated_peaks.md) · [Report and proof](../../research_report/isolated_peaks.md) ·
[Lean test](../../lean/Collatz/PeakValues.lean) · [Mathlib checks](../../lean-mathlib/README.md#distinct-isolated-heights)

## Distinct isolated heights

The preceding [comparison of neighbors](../power-clocks-2026-12-14/README.md)
bounds a sum over starts. It leaves the multiplicities open. We
restrict to a range of heights and inject a subset of the witnesses
into pairs consisting of the value and the rise count modulo three.
The resulting theorem for distinct heights recovers the full entropy
rate of this band for **any fixed** comparison radius and factor.
The comparison concerns the shortcut map at a single time $n$ for
starts $0\le x<2^n$. No replacement of a start or time is used.

## Reproduce the small examples [NoLean]

From this directory run

```sh
python3 -I -S peaks.py | diff -u peaks.txt -
```

[The script](peaks.py) checks the two moment identities and computes
[the table](peaks.txt) by integer arithmetic for square times, so even
the real height band can be checked exactly. `witnesses` counts starts
passing the Lean test. `list` counts different values and `band` counts
different values satisfying the wider height test. `tagged` counts
witnesses with correction at most the chosen radius, and checks
injectivity into pairs. The proof uses a larger radius of $r+100$
and caps the correction at 100. The last column is the sum of squares
over the list, divided by $10^n$. Radius zero makes the comparison
vacuous. Cases with no room for a whole window are skipped.

The tests illustrate the theorem. They do not determine when its
eventual lower bounds start holding. The core Lean examples at times
four and five and the two growth theorems have separate proofs.

## Reassessment

A positive contribution to the sum of squares and the height band
together control the exponential rate. Optimizing the retained
fraction cannot improve that rate. Return to the maximum $3^t-1$
on the same interval. Can we produce a value within a fixed factor
of it which dominates an entire **growing** neighborhood, at every
sufficiently large time? This asks for one witness on a higher
scale. Obtaining exponentially many distinct values in a growing
window at the previous scale remains a different question.

## Two deadlines in the same bit band

[Guide](../../guide/wide_peaks.md) · [Proof](../../research_report/wide_peaks.md) ·
[Computed witness](../../lean/Collatz/WidePeaks.lean)

A single climb can leave a neighbor only a factor of three
behind in shifted height. A fall between two sufficiently long
climbs changes the sign constraint on the discrepancy. This
excludes a nearby start with few falls, regardless of how the
center continues. Choosing one such word and lifting it into
the upper half gives the same center at two fixed deadlines.
The explicit conditions come from an induction on the rival's
fall budget. All checks use the same shortcut clock throughout.

From `lean/` run

```sh
lake build Collatz.WidePeaks
lake env leanchecker -v Collatz.FewFalls Collatz.TwoLongRuns Collatz.WidePeaks
lake env lean CheckFallClock.lean | diff -u fall_clock_verification.txt -
```

**Reassessment.** This answers the question about one witness,
including for a factor and radius that grow simultaneously.
The next step is to count how many parity words already have
the required room for both climbs. A bound for distinct heights
will need the uniqueness statement as well as the local comparison.
No effort to optimize the constants in the length bound is underway.

## Prominent starts among all high starts

[Guide](../../guide/many_peaks.md) · [Proof](../../research_report/many_peaks.md) ·
[Word insertion](../../lean/Collatz/PadClimbs.lean) ·
[Mathlib](../../lean-mathlib/README.md#the-share-of-high-starts)

Take all $(t+1)$-bit starts at shortcut time $t$. The high
starts reach at least $3^{t-d}$. The comparison factor is
$3^g$ and the radius is $2^m$. The [small samples](many.txt)
are finite calculations [NoLean]. Reproduce them here with

```sh
python3 -I -S many.py | diff -u many.txt -
```

The four counts are high starts, distinct heights, heights
with a unique witness in the band and those unique heights
whose witnesses also pass the whole window test. The script
checks the binomial formula, threshold equivalence and
inequalities. The small inputs illustrate the definitions.
The uniform estimates are useful on much larger intervals.

**Reassessment.** We now have a proportion tending to one,
including when the number of falls is allowed to grow.
Improving its numerical constant would still leave the exact
number of coincidences undetermined. Investigate this count
using the affine equations and cumulative fall counts before
successive rises.

## 9. Exact polynomials for a fixed fall count

The [counting theorem](../../research_report/fixed_falls.md) resolves
the question about exact coincidences. Use one digit per rise, the
number of preceding falls. Read from the last rise to the first.
A bounded integer carry tests equality in the given band. For a
constant observed digit there is at most one loop along a path.
The number of witnesses is unchanged by lengthening any block
of at least $(d+1)(d+2)$ copies. Summing over the lists gives
an eventual polynomial for **each** multiplicity.

```sh
python3 -I -S fibers.py | diff -u fibers.txt -
```

The independent program constructs generating functions by
iterating a vector of state counts to stability. It checks all
117 small layers with $d\le8$ and $t\le16$ by direct iteration.
All six Mathlib modules and four core modules passed replay.

**Reassessment.** Counting works uniformly for fixed $d$, even
though the period of starts grows exponentially with $h$. The
proof leaves the coefficients undetermined. Study the first
unequal digit in a colliding pair. Can the two-fall example
explain most repetitions for larger $d$? Keep the question
of maximum multiplicity distinct from counting the lost heights.

## 10. Pascal's rule with a correction

[Split by the last step](../../research_report/last_step_counts.md).
In every layer with at least two falls and one rise there
is a height reached both ways. With two or three falls
there is exactly one. The resulting upper bound has an
exact criterion for equality. Two finite strict examples
account for every strict case by the same recurrence.
The [two-fall histogram](../../lean-mathlib/CollatzAnalysis/DoubleHeights.lean)
is also proved for every length.

**Reassessment.** The main new object is the intersection
of two sets of heights. Common final steps can be removed.
Consider the number of different lengths of constant blocks
that can vary after the two digit lists have diverged.
A bound for the number of independently variable lengths
would give a degree bound for the overlap and hence a way
to compute the first terms of $U_d$ for large $d$ from
small cases.

## 11. One degree per four additional falls

The [new degree theorem](../../research_report/loop_spacing.md)
uses paths of two histories. All cycles are self transitions.
From one such state to the next different one, the smaller
digit must drop by at least four. To prove it, accumulate the
drops in the powers of two, discounted by $2/3$. A loop means
the two accumulated sums agree. The normalized expansions can
be recovered from their values, and if either length is too
short the initial digits must have been equal. The pair
$(5,4,16)$ to $(0,1,-1)$ realizes the gap and can be repeated
after shifting and interchanging the digits. A height has at
most $2^d-1$ witnesses when $d>0$. The transfer to the exact
degree is a written proof.

```sh
python3 -I -S overlap.py | diff -u overlap.txt -
```

The new script reads the generating functions of the earlier
counter, derives the overlap series for $2\le d\le10$ and
checks 99 layers against actual last steps through $t=16$.

**Reassessment.** The overlap has much lower degree than the
total count. Each additional degree needs four more falls.
This is a constraint on the structure of repetitions,
not a refinement of a numerical cutoff. Formalize the
passage to the degree and examine the consequences for
the top coefficients of the total count.

## 12. Formal proof of the exact degree

The [full proof](../../lean-mathlib/CollatzAnalysis/IntersectionDegree.lean)
now checks in Lean. With no loop budget the total over all
lengths is bounded. Each possible extra loop adds one
summation over waiting times. The lower bound uses a
Pascal inequality from two different choices at the
same state. The count transfers to heights by the uniform
multiplicity bound, and a general polynomial comparison
gives the asserted degree and positive leading coefficient.
The independent small calculations remain [NoLean].

**Reassessment.** The gap between the degree for all heights
and the degree for the overlap makes higher differences
particularly useful. For $d\ge5$ the overlap has degree
strictly smaller than $d-4$. Investigate which differences
of the shortfall from the binomial bound this determines,
starting from four falls.

## 13. Same initial time, different fall counts

The [comparison](../../research_report/shortfall.md) is sharp.
At $d\ge m$ and $1\le j\le m$ compare the differences of
orders $d-j$ and $m-j$ at a common starting time. This works
for every sufficiently late comparison exactly when
$4j\le3m$. In particular the leading four terms are determined
by the layer with four falls. To compute its overlap, test
the existence of a two-step continuation. This forces the
next move at every length with at least three digits left.
The [core check](../../lean/Collatz/FourFalls.lean) uses
`decide +kernel`. Two explicit pairs finish the proof.
Thus the shortfall from the earlier upper bound has degree
$d-3$ and leading coefficient $1/(d-3)!$ for $d\ge4$.

**Reassessment.** The leading terms come from comparisons
with very few falls. Combine whole layers at a common time
and return to the upper height threshold. The dependence
on a fixed fall count is now the main restriction. Look for
bounds on overlaps uniform in a growing budget.

## 14. Count all marks above one cutoff

The [loss formula](../../research_report/high_losses.md)
uses the preceding column to predict how many extra copies
occur among heights above a fraction of the maximum. The
correction has relative order $1/t^3$ for fixed $d\ge4$.
[Direct iteration](top.py) and the earlier digit comparison
agree at 108 thresholds.

```sh
python3 -I -S top.py | diff -u top.txt -
```

**Reassessment.** The polynomial comparison fixes the number
of falls before letting the time grow. Its coefficients and
starting threshold depend on that choice. Return to the
actual parity words. Can size and congruence constraints
on the first few falls control the loss uniformly?

## 15. Delete every even start

[The classification](../../research_report/six_exceptions.md)
reduces the image of a full column to that of its odd rows
and at most six explicit entries. For every positive block
there are exactly six from time six onward.
[Direct iteration](odd_only.py) checks the result for five
positive block numbers, plus the replacement rule in block
zero, at each time from one through sixteen.

```sh
python3 -I -S odd_only.py | diff -u odd_only.txt -
```

**Reassessment.** The direction of the comparison matters.
By reading the *first* letter, the binomial estimate from
the last step acquires a concrete meaning. Above four falls,
with two or more rises, there is no extra height at all.
The remaining shortfall beyond one comes from repeated
heights among first-rise words themselves. First determine
what changes in block zero, where different layers can
overlap. Then study repeated heights with an odd witness.

## 16. The first block and the role of parity

[Three positive heights](../../research_report/three_exceptions.md)
remain uncovered when the starts are restricted to odd
numbers below $2^t$ for $t\ge5$. The [same check](odd_only.py)
now includes the initial block. Its [table](odd_only.txt)
lists all the positive exceptions at each tested time.

**Reassessment.** A backward argument distinguished heights
that were missing within one rise count from those missing
in the whole block. Now remove the restriction on the block
and prescribe a target and a number of rises. An odd source
at an exact time is a stricter requirement than a source at
some earlier time. Can we describe the missing times exactly?

## 17. Exact total divisions from odd starts

[The two missing delays](../../research_report/inverse_lengths.md)
follow from the digit test. At each fixed positive number
of rises an odd source exists for every target prime to three.
At two or more rises there are just two classes where a
deadline is possible but the exact time may be impossible.
[Direct inverse search](arrivals.py) tests the classification
on 240 targets and depths in all. Each witness is checked by
ordinary forward iteration of the shortcut map.

```sh
python3 -I -S arrivals.py | diff -u arrivals.txt -
```

**Reassessment.** This shifted the question from a list of
exceptions in one column to an exact law across all times.
The extra restriction on the ancestor in the minimum-cost
literature changes the answer. Bound the delays in that
setting by replacing the prefix through a fixed number
of rises. Look for sharpness at unbounded depths.

## 18. How late can a cost still fail?

[The coprime ancestor theorem](../../research_report/inverse_lengths.md#exact-costs-with-a-coprime-odd-source)
leaves six candidate costs for three or more rises and ten
for two rises. These ranges are sharp. A failed delay of
five after a successful cost forces the same failure along
every prefix. This gives an exact classification at every
depth at least three. Both Lean modules use kernel reduction.
[The independent check](arrivals.py) now also covers 720
coprime cases. Use the command in §17.

**Reassessment.** Replacing a prefix works for all suffixes.
Try to describe the actual sources near the minimum. If the
first fall is followed by a rise, compare $x$ with $2x+1$.
A constructive pairing could explain the shape of the
remaining gaps and let us prescribe more of the source
modulo powers of three.

## 19. Preserving the leading bits

[Append bits](../../research_report/binary_delays.md)
to replay a shortest odd path, including a pair of possible
failures of the coprimality condition. The proof revisits
Hercher's Lemma 9 and uses the minimum time to select the
larger neighboring start. Every strict band record after
the bit length forces that choice as well. At delay six
we can choose any residue modulo three.

The [direct check](record_digits.py) includes 85 winners
of strict records at times at least four. The [inverse
test](arrivals.py) now checks the companion, the possible
gap pairs and six lengths of binary extensions.

```sh
python3 -I -S record_digits.py | diff -u record_digits.txt -
python3 -I -S arrivals.py | diff -u arrivals.txt -
```

**Reassessment.** There is a stronger possible link between
the two problems. At a new height in the forward table
a faster path with the same number of rises would have to
come from outside the table. Can the correction bound on
a simple high path rule that out at every time? Also ask
what residue information can be prescribed while retaining
all the original high bits.

## 20. One multiplier order across all clocks

[The comparison](../../research_report/multiplier_order.md)
uses the high-arc bound without a restriction on the
competing row or the time of the meeting. It gives a
finite proof of the charge comparison from the odd-map
literature. The profile test turns into a test on words.
A rival using extra rises can be shortened. We then have
an endpoint selection as in rStation 167, Lemma 2.
[Chapter 19](../../lean/book/Chapter19.html) gives the
six Lean modules and four exercises.

The [tree calculation](word_selection.py) uses earlier
survivors indexed by their rise counts and target
residues. It verifies the sets of survivors against all
pairs of starts and deadlines through step 12 and
tabulates the counts through step 22.

```sh
python3 -I -S word_selection.py | diff -u word_selection.txt -
```

**Reassessment.** There are survivors at every finite
depth. Their number alone cannot decide whether any one
positive integer survives forever. A different question
has a concrete target. Can the exponential rate for
finite words in rStation 167 be refined to a sharp
order including the polynomial factor? Try a ballot
path with bounded accumulated correction. Split at the
rises discarded by the winning path and bound how many
suffixes can correspond to the same winner. Keep the
record question and prescribed ternary digits in view.

## 21. Survival under biased sampling

A [comparison](../../research_report/surviving_words.md#comparison-with-the-unweighted-count-nolean)
with rStation 178 resolves the earlier question about the
polynomial factor for fair bits if we take its estimates as
given. We moved to a different question. The [threshold theorem](../../research_report/surviving_words.md)
and the limit for actual squared heights are proved in Lean.
The word count needed for the upper bound at 22 steps is
a separate finite calculation.

```sh
python3 -I -S word_selection.py | diff -u word_selection.txt -
python3 -S survival.py | diff -u survival.txt -
```

The second script imports the first. It keeps exact rational
weights until rounding for display, tests distinctness, and
compares with all squared heights through step 12.

**Reassessment.** A positive limiting share makes the size
of the tail a new question. Can we compute the share with
a certified error? Study the first loss, splitting by the time
saved by the winning path. Use the aligned paths from
[rStation 187](https://rstation.ai/problems/collatz/papers/187/v1)
for small savings. Positive drift should constrain what
two different states with a long common parity block can do.
No sequence of refinements of the same constant is in progress.

## 22. First meetings and an effective tail

At a first loss skip the time saved by the winner. The two
remaining paths first meet at their final step. [Three integers](../../lean/Collatz/PairOffset.lean)
predict agreement. In [the proof](../../research_report/late_rivals.md)
a small negative power controls large normalized offsets.
A finite prescribed string works for small offsets. Together
they give a single weight decreasing strictly in either case.
The [pair theorem](../../lean-mathlib/CollatzAnalysis/PairMass.lean)
is proved in Lean, with [one explicit choice](../../lean-mathlib/CollatzAnalysis/SquarePrice.lean)
of constants. The application to first losses is written out
in the report.

```sh
python3 -S first_pairs.py | diff -u first_pairs.txt -
```

The recurrence counts pairs, keeping their multiplicities.
The direct check through length eight uses the actual first
meeting of lifted starts. The recurrence runs to length 16.
Its largest total geometric weight for a single triple at
$p=9/10$ is $3^{2s-3}/10^s$ for $4\le s\le16$.
This observation makes no assertion about larger $s$.

**Reassessment.** The original request for an effective
bound is answered mathematically. The conservative explicit
example is unsuitable for estimating the limit numerically.
Instead of improving that constant, formalize the passage to
first losses and study what happens at the threshold. The
pair estimate could also be relevant to products of neighboring
heights and the enduring question about repeated tall values.

## 23. A total approximation and an analytic function

The [report](../../research_report/late_rivals.md) now links the
formal proofs from first meetings through first losses to the
limiting share. A [sequence lemma](../../lean-mathlib/CollatzAnalysis/GeometricTail.lean)
sums any fixed polynomial times a geometric term. At odds
nine to one the [integer approximation](../../lean/Collatz/WinningMass.lean)
has a [proved absolute error](../../lean-mathlib/CollatzAnalysis/WinningBits.lean)
after division by $2^k$. The independent finite procedure in
[survival.py](survival.py) remains the appropriate check at
small depths. Do not try to run `winningBits` for that purpose.

The first loss at each time has a probability polynomial in
the bias. The [complex extension](../../lean-mathlib/CollatzAnalysis/LossSeries.lean)
uses local uniform convergence of their sum, with the
exponential estimate from the real probability calculation.
The analytic conclusion and obstruction at the threshold
are proved in Lean.

**Reassessment.** A rate need not be numerically useful
to answer another question. The analytic extension uses
only existence of an exponential bound. We leave its
constants alone and turn to the order of vanishing as the
bias decreases to the threshold.

## 24. What happens when the score is centered?

[Checkpoint 23](https://github.com/vkuncak/collatz/commit/1327df1e4fd2f3744de0b554975405352d6c71b9)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49378488422).
The [next theorem](../../research_report/critical_words.md) is
an unconditional inverse square root estimate at the threshold.
Near zero, the expected number of visits weighted by an exponential
in the score stays bounded. This allows the packing proof to
retain the terminal score even at zero drift. See the
[guide](../../guide/critical_words.md) and
[Chapter 20](../../lean/book/Chapter20.html).

**Reassessment.** A probability going to zero can leave a
positive first moment. That moment should be visible in both
the finite probabilities at the threshold and the way the
positive branch leaves zero. Study the first loss as a stopping
time. Its final score is bounded below and has finite first
moment, even if its expected time is infinite. Try an exponential
change of measure stopped there. No sequence of refinements of
the same constant is in progress.

## 25. Exact survival at zero drift

[Checkpoint 24](https://github.com/vkuncak/collatz/commit/1fa983083eb1f614fe53f3d4619f051b25cc691e)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49381929536).
The [exact limit](../../research_report/critical_words.md#the-exact-constant)
now follows from the limiting score $\Lambda$. The
[Tauberian argument](../../lean-mathlib/CollatzAnalysis/RootDensity.lean)
uses the Gaussian integral and polynomial approximation. No
external survival theorem is assumed. A [capped waiting time](../../lean/Collatz/WaitingRows.lean)
has mean asymptotic to twice the contribution from rows that
have yet to lose. The [finite slope](../../lean-mathlib/CollatzAnalysis/WinningSlope.lean)
is also determined by $\Lambda$.

**Reassessment.** Each of the waiting times and the sensitivity to
a change in bias gives information that a survival threshold alone
cannot give. Next recover the distribution of log multipliers
and ask what it says about actual starts and attained heights.
The estimate for individual times should allow a slowly growing
final block of parities to be left free, with relative error
tending to zero even though the total winning mass vanishes.
This changes the endpoint distribution question. There is no
successive improvement of a numerical constant in progress.

## 26. A transition for actual height powers

[Checkpoint 25](https://github.com/vkuncak/collatz/commit/0d463e3b4c26419eed8304b2c83ee009332ef7dd)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49384964812).
An [estimate with a fixed final block](../../lean-mathlib/CollatzAnalysis/LateTest.lean)
gives relative precision even when almost every word loses.
The [height sums](../../research_report/height_powers.md)
now have a transition in the exponent. The positive branch
starts strictly before the square root weight.

**Reassessment.** Freeing the last few letters worked without
a speed of mixing. A different question is how to select from
the winning heights those that are truly new. At four steps
the winners for 16 starts end at 13, 20 and 80. Only 80 is
new. Compare a winner with the strongest strictly earlier
arrival. This may recover the distinct-height sum of Chapter 14
and answer its question about late competitors. No sequence
of improvements to the same constant is under way.

## 27. From winners to first appearances

[Checkpoint 26](https://github.com/vkuncak/collatz/commit/8af94ef87686ed9facf975d58a14a2f159622d75)
passed [Pages checks](https://github.com/vkuncak/collatz/actions/runs/49387122974).
[The comparison](../../research_report/first_winners.md) picks
first rows out of winners exactly. A relative multiplier gap
controls how many periods it takes to make every winner first.
The elementary theorem and the exact minimum of 75 at depth 19
are in core Lean. Mathlib gives a polynomial upper bound under
`RhinTwo`. Both verification receipts and kernel replay passed.

**Reassessment.** The gap is a new observable. On a fixed
infinite word the ratio of the earlier profile to the winning
multiplier can only increase until a loss. Control its increases
to estimate the distinct-height constant instead of looking
for larger examples of the minimum period count.

## 28. Improvements while still winning

[Checkpoint 27](https://github.com/vkuncak/collatz/commit/3cbbd2edc44f3f72ea63024c8d0a8a3278dbc788)
passed [Pages checks](https://github.com/vkuncak/collatz/actions/runs/49389992605).
[The earlier ratio](../../research_report/ratio_law.md)
is always at least two thirds at positive times, so any
improvement brings in a rival close enough to use the
aligned pair and the packing proof. Above threshold late
changes have an exponential bound. The limiting law is
discrete. The proofs through the limit of each bounded
test are in Lean for the finite-word experiments.

**Reassessment.** This controls all bounded functions of
one new observable. First apply it to power sums on the
discovery layer. The good error bound for approximating
the constant still needs a separate uniformity theorem
to identify it with the actual limit. No repeated
refinement of a constant is in progress.

## 29. A negligible strip can contain the record

[Checkpoint 28](https://github.com/vkuncak/collatz/commit/df156efaba0095716e601ec25fa371b202f866c7)
passed [Pages checks](https://github.com/vkuncak/collatz/actions/runs/49392739962).
[The last-row comparison](../../research_report/corner_records.md)
bounds each mistake on the cumulative and dated sets, yet
classifies a predicted all-time record in its least table as
a pure climb. The coordinated climb theorem excludes even this
possibility for almost every bit length. The core and Mathlib
proofs passed their axiom checks and kernel replay.

**Reassessment.** One approximation has opposite consequences
for two questions. Use it for the distinct sums at arbitrary
cutoffs. Retain exact rows near a record. A stronger theorem
excluding the pure climb for every sufficiently large length
would require a step beyond the current density argument.
No constant-refinement sequence is in progress.

## 30. The power sum on a discovery layer

[Checkpoint 29](https://github.com/vkuncak/collatz/commit/aab70c835ce1bf101676949d1e558b5ed3a99aa7)
passed [Pages checks](https://github.com/vkuncak/collatz/actions/runs/49396712332).
The [layer theorem](../../research_report/discovery_mean.md)
counts predicted integers exactly by a word and a copy. The
bound for a shifted grid is uniform in the cutoff and the
positive exponent. With a fixed exponent it gives the limit
for actual discoveries from the ratio law and the narrow
strip estimate. The proof works for any sequence containing
at least a fixed positive fraction of a binary period.
[Chapter 22](../../lean/book/Chapter22.html) begins with
40 starts. The core and analysis receipts and kernel replay
passed.

**Closing reassessment.** Isolation and multiplicity concern
one column. Minimal time and multiplier comparison relate
columns, and a ratio with a discrete limiting law measures
which of the winners contribute new heights. The same
comparison can miss a record at every deadline. Use the
limit for sums, exact witnesses for maxima and the fixed-start
criterion for boundedness. [The continuation](../../CONTINUATION.md#next-investigation)
gives the next test. Move it to a new PR. No successive
refinement of one constant is in progress.
