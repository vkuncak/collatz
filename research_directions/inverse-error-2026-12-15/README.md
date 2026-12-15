# Which deadlines can have a large inverse error?

[Guide](../../guide/fall_charges.md) ·
[Proofs](../../research_report/fall_charges.md) ·
[Chapter 27](../../lean/book/Chapter27.html) ·
[Research priorities](../../CONTINUATION.md#what-changes-in-the-research-plan)

This branch starts at [the reviewed head](https://github.com/vkuncak/collatz/commit/6a43562db18058f755ddbf1967f30b4426d0d2d8)
of [PR #74](https://github.com/vkuncak/collatz/pull/74).
The [Pages check](https://github.com/vkuncak/collatz/actions/runs/49434891833)
passed. At that point the print fallback covered Chapters 1–26 from
[the reviewed HTML](https://github.com/vkuncak/collatz/commit/514440ced497f80f1dfc0f4258d76a52ae157369).
It had 687 pages and 449 bookmarks. All 8,823 pinned
line links passed the source check. The HTML and Lean
sources remain authoritative. For the current edition see
[the closing review](#43-edition-for-review).

## 1. From a fall budget to an exact worst case

The [quarter bound](../../research_report/fall_charges.md#the-quarter-bound)
answers the first question in the closing review. More
specifically, through the latest date with a budget of
$b$ falls the inverse test plus visits from the last $b$
starting rows recovers every running maximum. The theorem
does not price the inverse search itself.

The [order comparison](../../lean/Collatz/LastRise.lean)
then suggests one word at each deadline. At deadline 51,
[the exact maximum](../../lean/Collatz/RowReturn.lean) is
eight over all targets. The example persists arbitrarily
far out. The proof uses the same fall estimate as the
[first-drop comparison](../../lean/Collatz/WordComparison.lean).
The [much longer upper bound](../../lean-mathlib/CollatzAnalysis/ErrorRange.lean)
specifies its external input. The receipts cover 1,422 core
and 1,967 Mathlib axiom queries.

**Reassessment.** The central question has changed.
We have the best possible order under a prefix constraint.
We need to compare it with all other arrivals at the
same target. Try synchronizing a shortest rival with a
suffix, using the narrow range of multipliers on the
candidate's own prefixes. A finite search should test the
structure of that comparison. A family of words can have
large errors without coming from one ordinary integer.
Keep the problem of a permanent winning row in a single
component separate. No constant refinement is in progress.

## 2. How short can a winning rival be?

[First checkpoint](https://github.com/vkuncak/collatz/commit/738d38e44441e2dad582db5406947f8a49574b00) ·
[Chapter 28](../../lean/book/Chapter28.html) ·
[Guide](../../guide/error_sweep.md) · [Full proof](../../research_report/error_sweep.md)

The restriction to a shortest rival gives a strict window
of width $3/2$ in the ratio of multipliers. A greedy prefix
stays between one and three. Together these force the extra
rise and then force it to disappear. This gives a short
kernel proof of the example at 19, where the last rise
improves the tag from two to three.

The [order check](../../lean/Collatz/AllCuts.lean)
and [return check](../../lean/Collatz/BracketTime.lean)
prove the reduction. The cumulative core receipt has 1,475
queries without native axioms. The Mathlib count stays at
1,967. In the [separate native receipt](../../lean/order_verification.txt)
three checks establish the formula at every deadline
$0\le n\le8192$. A fourth computes $F_{8192}=1243$.
On the existing build the native module took under
ten seconds. See [the commands](../../lean/README.md).

An independent [Node.js program](verify.mjs) with no
dependencies uses signed gaps, no interior count restriction
except the ballot test, and a different cutoff for returns.
Reproduce [its output](verify.txt) with Node.js 24 from here.

```sh
node verify.mjs | diff -u verify.txt -
```

The program also checks the transition on ordinary input
pairs and enumerates all targets in the first period through
step 11. The final rise improves the integer answer 403
times through step 8,192.

**Reassessment.** Further finite checks would tell us
little about unbounded growth. Try distributing the cost
of the rises by their positions in a rotation. For a lower
bound, consider many near-minimal orders, allowing some
extra rises to keep other visitors away. Keep the question
of the winning prefixes of an ordinary integer separate.
No series of constant refinements is in progress.

## 3. A universal upper rate

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/794464847dd36a9d379c66a5f90ef5889a4bddac) ·
[Chapter 29](../../lean/book/Chapter29.html) ·
[Guide](../../guide/error_law.md) · [Proofs](../../research_report/error_law.md)

Use $4x+1$, as in the [complex extension](../../research_report/sections/complex_extensions.tex),
to add one before multiplying on either branch.
The ratio of the actual multiplier to the best one
shifts the phase in an irrational rotation. Its average
gives an unconditional upper rate $1/(6\ln3)$ for
the error and the exact limit for the two word costs.
The two-sided proof characterizes near equality. A
fixed starting value can only give bounded errors.

[Core Lean](../../lean/Collatz/WorstRow.lean) proves the
integer results. [Mathlib](../../lean-mathlib/README.md#the-rotation-bound-for-inverse-errors)
proves the rotation estimate directly. The cumulative
receipts cover 1,494 core and 2,041 Mathlib checks.
These arguments use no native computation and no
external mathematical assumptions.

**Reassessment.** A first-return theorem is no longer
needed for this upper rate. The central lower-bound
issue is constructing winning words, even when the
start can change with the deadline. In the other
direction the mechanical-word line suggests an
additional restriction on starting size. Near equality
gives a small density of edits. A long word from a
small start has to supply many distinct local factors.
Use the arithmetic of a first visit before considering
any more finite checks. No constant refinement is active.

## 4. Which tables could approach the upper rate?

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/d6a944b476f1b91b65b5b2751bd5a7f4085e8d2c) ·
[Chapter 30](../../lean/book/Chapter30.html) ·
[Guide](../../guide/table_margin.md) · [Proofs](../../research_report/table_margin.md)

If the inverse error per step approaches $1/(6\ln 3)$, the
least possible inputs eventually exceed every fixed power
of the deadline. A [count of changes](../../lean-mathlib/CollatzAnalysis/EditWeights.lean)
from the mechanical line controls the number of distinct
local factors. A first visit needs a different factor at
each good position. The single-deadline bound extends to a
[single set of extra rows](../../lean-mathlib/CollatzAnalysis/FiniteMargin.lean)
for all earlier times. The separate [finite search](../../lean/Collatz/RowMargin.lean)
for the running worst error needs just the first binary
period at each time. This uses the binary minimum theorem
from the previous branch. Kernel replay passed for all
eight new modules. Receipts now include 1,511 core and
2,093 Mathlib queries, no new native checks.

**Reassessment.** The gap on polynomial tables does not
bound the height of a fixed orbit. For the worst case,
we now know where to seek witnesses and why a search
through small starts alone might miss them. Try many
infinite strings of winning prefixes with slow growth
of the multiplier. Even a construction on one such
string gives a sequence of finite problems with changing
inputs. For one positive integer the relevant test
remains eventual defeat. No constant tuning is active.

## 5. Keeping all prefix multipliers bounded

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/3a9083f0af78d98cd00026a7d16d32f812734f39) ·
[Chapter 31](../../lean/book/Chapter31.html) ·
[Guide](../../guide/bounded_winners.md) · [Argument](../../research_report/bounded_winners.md)

A winning word can end with no winning child.
[The example](../../lean/Collatz/ClosedWinner.lean) has
length seventeen. The infinite construction instead
samples blocks with deterministic totals and excludes
first losses using the Lovász local lemma. The key to
the dependence bound is to leave some blocks entirely
uninspected. At unequal counts the exit label fixes a
common block up to its tag. At equal counts the
divisibility of the offset can permit skipping a block.

**Proof status.** [NoLean] for the probabilistic existence
theorem, the dimension and unconditional linear lower rate.
[Core Lean](../../lean/Collatz/BoundedCredit.lean) checks the
implication from a cap to arbitrary large errors and an
obstruction for each fixed input. [ManyMisses](../../lean/Collatz/ManyMisses.lean)
checks a stronger conclusion about one row at many times.
The [inventory](../../research_report/bounded_winners.md#proof-status)
identifies the comparison and finite probability lemmas.
The cumulative receipts cover 1,546 core and 2,099 Mathlib
queries. No new native checks.

**Reassessment.** This changes the order question from
a finite observation to a general result, subject to
review of the written proof. The size of the positive
constant is secondary. It leaves us with two different
questions. What does an escaping component force for
ordinary representatives, where bounded winners cannot
occur indefinitely? And how much of this effect can
occur in one dyadic table, or for actual height records?
No constant tuning is active.

## 6. Returning to the odd clock

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/f0cdd688209514f8bd60ba7287191bdac06afff4) ·
[Chapter 32](../../lean/book/Chapter32.html) · [Guide](../../guide/visitor_sum.md) ·
[Proof](../../research_report/visitor_sum.md)

The new [duration bound](../../lean/Collatz/FallDuration.lean)
applies to every start. The upper base $5/3$ for successive
fall budgets makes a qualitative difference. Combined with
the [visitor bound](../../lean/Collatz/VisitorGap.lean)
it allows a sum over all odd depths. We count possible
heights of the column using the old cutoff and possible
starts at each height using the new one. The resulting
geometric base is $15/16$.

[VisitorSeries](../../lean-mathlib/CollatzAnalysis/VisitorSeries.lean)
proves summability and the limit for both counts without
an external assumption. The polynomial cutoff is separate.
The cumulative checks cover 1,555 core and 2,113 Mathlib
queries with kernel replay of the four new modules.
No new native checks.

**Reassessment.** A finite sum cannot exclude even one
exception at every depth. The proof does also give a
local test for an individual. Apply the fall charge
in both directions to compare a deadline, a rise limit
and winning on one actual row. Then return to one
escaping component across ranges of starts. No sequence
of improvements to a constant is under way.

## 7. Testing the original row

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/4e9cd1809741bf1edfab2887ccd956d187eda352) ·
[Chapter 33](../../lean/book/Chapter33.html) ·
[Guide](../../guide/clock_agreement.md) ·
[Proof](../../research_report/clock_agreement.md)

The two possible directions of disagreement both require
a second start at distance strictly smaller than the fall
count. A certificate using two pairs of powers bounds
the search. The [finite input](../../lean/Collatz/VisitorNative.lean)
gives agreement for all positive starts through 1,024
steps or 341 falls, and for all times below row $2^{20}$.
The strict and eventual odd tests agree through depth 646.

The [independent check](check_visits.py) reproduces the
finite input in [visits.txt](visits.txt). It does not
participate in the proof. The native axiom is visible in
[its own receipt](../../lean/visitor_verification.txt).
The cumulative core and Mathlib checks cover 1,599 and
2,113 queries, with kernel replay of the new modules.

**Reassessment.** The [equivalence of the binary and
ternary periods](../../lean/Collatz/PeriodLink.lean)
uses no finite inputs. Failure in either problem would
lead to a pair of very close visitors to one target.
Agreement still permits large errors from additions,
and tells us nothing about when a winning word must
end. Return to the [single component question](../../CONTINUATION.md#where-this-leaves-the-three-questions).
No series of constant refinements is in progress.

## 8. One escaping component across bit lengths

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/83b3cb411a5a30c7bc05d52ddb8ea1c1c1bc6982) ·
[Chapter 34](../../lean/book/Chapter34.html) ·
[Guide](../../guide/escape_windows.md) · [Proof](../../research_report/escape_windows.md)

A first visit from a lower table fixes the lower end
of the interval for a winning replacement. Chapter 24
fixes the upper end. The same argument on a hypothetical
escaping trajectory forces a permanent multiplier winner
in every sufficiently large interval of any fixed ratio
above three halves. Five disjoint intervals fit into
three bit lengths. The deadline in this comparison is
essential. Only one unrestricted winner per component
is possible.

The [finite version](../../lean/Collatz/WindowHeights.lean)
also addresses the relation between height and time.
A count of winning visits gives a bound on the last
new value and a separate time bound for repetition.
The five new modules passed kernel replay. The cumulative
receipts cover 1,639 core and 2,113 Mathlib queries.

**Reassessment.** A density result leaves room for all
five winners, indeed for many more. The [pair at each
cutoff](../../lean/Collatz/WindowPair.lean) has more
structure than the count. If it consists of different
rows, the first is just below the edge and the second
just above. Vary the cutoff while retaining one component.
No constant refinement is in progress.

## 9. Reversals at a common height

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/9d5cd7307ee2a53152ffe5c23b66c8695cd25fab) ·
[Chapter 35](../../lean/book/Chapter35.html) ·
[Guide](../../guide/shared_dates.md) · [Proof](../../research_report/shared_dates.md)

If there is no joint winner in one bit length of a
fixed escaping component, varying the cutoff forces
many pairs of different rows. Their arrival times
interleave at every sufficiently late common height.
The [error then drops under a shift](../../lean/Collatz/SharedDates.lean)
at many distinct deadlines there. No disjointness of
trajectory segments is assumed. The lead bound needs
a power gap only up to the proposed difference of dates.

The four core modules and [LongLeads](../../lean-mathlib/CollatzAnalysis/LongLeads.lean)
passed kernel replay. The cumulative checks cover 1,673
core and 2,117 Mathlib queries. The result at arbitrarily
large scales does not use the two-logarithm hypothesis.

**Reassessment.** A theorem ruling out every reversal
would still leave the possibility of a joint winner.
The inverse error itself is the next object to study.
Test whether being exactly right on one fixed path
can force small height or a short cycle. No constant
refinement is active.

## 10. A finite run detects convergence

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/8de04f4b343baee1740b3421b90a70c81bf2a6d8) ·
[Chapter 36](../../lean/book/Chapter36.html) ·
[Guide](../../guide/exact_inverse.md) · [Proof](../../research_report/exact_inverse.md)

Only two parity patterns admit an exact inverse on the
least row. This puts a sharp upper limit of $3^k-1$ on
the corresponding heights from rows below $2^k$, over
all deadlines. Count the correct estimates in a window.
The least row only falls. A binary digit sum bounds the
sum of the cost of each fall. The earlier cycle estimates
give enough distinct heights per piece. The result is a
criterion for convergence from **one** run of $5x+1$
correct estimates, with its starting date still unknown.

All six elementary modules and [CycleSpacing](../../lean-mathlib/CollatzAnalysis/CycleSpacing.lean)
passed kernel replay. The cumulative checks cover 1,743
core and 2,132 Mathlib queries. The cycle argument uses
the kernel prefix through $2^{20}$ and no external premise.

**Reassessment.** The new height bound rules out an exact
estimate for every new record after the first $k$ steps.
It leaves open whether a record is missed by the table.
For a fixed trajectory, study stability of the error itself
before returning to that question. No constant refinement
is in progress.

## 11. The error eventually repeats on every fixed path

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/2790ccb18abdeef183f804761a81eaee025cae2d) ·
[Chapter 37](../../lean/book/Chapter37.html) ·
[Guide](../../guide/repeating_error.md) · [Proof](../../research_report/repeating_error.md)

The finite set of eligible winners eventually extends together
on an escape. The moving estimate then increases weakly to
a fixed integer. Together with the cases of repeated targets
this proves eventual periodicity, with one period even for
every ternary shift. At any fixed table size the ordered
list of errors on **new heights** is eventually constant.
The four core files passed kernel replay. The cumulative
receipts cover 1,788 core and 2,132 Mathlib queries.

**Reassessment.** These are the errors at discovery, with
no added time. Test whether every escaping component has
one eventual delay to first prediction or misses all late
discoveries permanently. A rate for the cumulative count of
distinct missed heights would distinguish these cases.
No constant refinement is in progress.

## 12. A fixed delay or no prediction

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/88957ecc07d7d226b971bd53fe64e4191fca09cd) ·
[Chapter 38](../../lean/book/Chapter38.html) ·
[Guide](../../guide/miss_schedule.md) · [Proof](../../research_report/miss_schedule.md)

For a fixed table, count distinct heights seen but still
missing from the prediction. This count eventually grows
by one per escaping component with no active row. All
sufficiently late discoveries in each visible escaping
component have the same finite delay. No conjectural
premise enters these conditional statements. Cutoffs
28 and 32 illustrate the distinction on a finite path.
We know the complete counts for both at every deadline,
including the fate of the five-bit peak. The five core
modules passed kernel replay. The cumulative receipts
cover 1,841 core and 2,132 Mathlib queries.

**Reassessment.** Count components as $N$ varies.
The question now is why each component has two
different thresholds and what this means for
boundedness. Try the absolute best source and the
least escaping row. No constant refinement is active.

## 13. The extra rows needed for unbounded predictions

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/b9c4aea3713e1206f94908367de65e97bbf44ed8) ·
[Chapter 39](../../lean/book/Chapter39.html) ·
[Guide](../../guide/component_thresholds.md) · [Proof](../../research_report/component_thresholds.md)

The least source and the best unrestricted multiplier
give two separate thresholds for one escaping component.
There is a table with unbounded heights and eventually
constant predictions exactly if any trajectory escapes.
A second argument enlarges the table at the same deadline.
Combining it with the earlier volume estimate gives
[one check bounding all future heights](../../lean/Collatz/PeakCertificate.lean).
Each of the six core files passed kernel replay and the
receipts cover 1,901 core and 2,132 Mathlib queries.

**Reassessment.** The cost of covering all visits may
exceed the cost for new records. Study the difference
at actual table boundaries. The relative bound on the
cost does not settle it. No constant refinement is active.

## 14. How many rows buy the missing heights?

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/5372de9bda3b007510392f773f348294d6af9bbc) ·
[Chapter 40](../../lean/book/Chapter40.html) ·
[Guide](../../guide/extra_rows.md) · [Proof](../../research_report/extra_rows.md)

Every early maximum is known even when the table ends
partway through a block. Covering all visits can still
take eight extra rows through step 51. The cost has a
period in the cutoff. At the first sustained failure
of any allowance the least period is the full binary
block size. The binary starting threshold uses Mathlib.
The [native checks](../../lean/order_verification.txt)
locate the first such failure for 1,242 at 8,190.
Core and Mathlib receipts now cover 1,970 and 2,141 queries.

**Reassessment.** The performance on ordinary heights can
be much worse than on records. Look for consecutive
missed records and for a structural reason a period must
be large even after the first failure. No constant
refinement is active.

## 15. A run of records on the last row

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/5f7783377f80e4a424afc553379877eabef8865c) ·
[Chapter 41](../../lean/book/Chapter41.html) ·
[Guide](../../guide/missed_runs.md) · [Proof](../../research_report/missed_runs.md)

The first possible record miss is at step $k+2$ for a
table with $2^k\le N<2^{k+1}$. The exact test prescribes
runs of any length there. From three dates on, a single
column test on the last row detects the entire run.
Taking the maximum recovers an equivalence for $M$.
Both fixed-length densities are formalized in Mathlib.
Receipts cover 2,021 core and 2,150 Mathlib queries.
The growing-length deduction still uses a written bound.

Run `python3 check_runs.py` here for [the independent
checks](runs.txt). These cover the record comparison
for 32,766 cutoffs, 393,192 single-column tests and the
two successful cutoffs for 23-bit starts at time 26.
The large example is separately checked by the Lean kernel.

**Reassessment.** The connection to $M$ changes the
question. The main limitation is now the first break
in the run, when the earlier record may no longer
exclude two-fall paths. Revisit the all-heights period
question using the very same inverse formula first.
No constant refinement is active.

## 16. One bit of information needs the full period

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/b7aa4a011c74325f166627e7a561c7a374fd20b1) ·
[Chapter 42](../../lean/book/Chapter42.html) ·
[Guide](../../guide/discovery_period.md) · [Proof](../../research_report/discovery_period.md)

The final three steps in a complete-block table give one
possible miss. Its one-fall witness forces the full period
$2^n$ even for the test that any extra row is needed at
all. This holds at every horizon from five on. It answers
the earlier question between successive first failures.
Both the exact exception and the period use core Lean.
Receipts cover 2,038 core and 2,150 Mathlib queries.

**Reassessment.** Stop the period calculation here. The
connection between fixed-time growth and the first run
of missed records is stronger for the original dynamics.
Revisit what happens when the second fall becomes competitive.
No constant refinement is active.

## 17. Recheck one row per eight permitted falls

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/33fb0285e9acb1b1edb00a381c9a9f8754357c15) ·
[Chapter 43](../../lean/book/Chapter43.html) ·
[Guide](../../guide/outside_cost.md) · [Proof](../../research_report/outside_cost.md)

The comparison between the first and sixteenth
checkpoints changes the correction algorithm. A fall
leaving the walk outside the starting table costs at
most half a row up to the stated allowance. The last
exit gives a sufficient source among just one residue
modulo four. This reduces the additional forward work
to at most $\lceil b/8\rceil$ rows for the running
maximum through $S_b(k)$. The inverse optimization
is still required. The first visitor wins on multiplier
whenever $f\le2(N-x)$, with ties explicitly separated.
All five modules passed core checking and replay.
The receipts cover 2,063 core and 2,150 Mathlib queries.

**Reassessment.** The record test now covers two falls
after any interruption. It still asks for a record as
input. Look for a way to check this assumption from
one-fall competitors. A long list of constant refinements
would be secondary to such a change in the search.
No constant refinement is active.

## 18. A drop deadline and an all-time record

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/3a8eeffc45d3acb3a9e262f04e3c9c2561019467) ·
[Chapter 44](../../lean/book/Chapter44.html) ·
[Guide](../../guide/drop_scan.md) · [Proofs and attribution](../../research_report/drop_scan.md)

After the merge of [#74](https://github.com/vkuncak/collatz/pull/74),
the [Pages run](https://github.com/vkuncak/collatz/actions/runs/49478582812)
published the 26-chapter edition. All 34 deployed files matched the
locally staged copies byte for byte.

Use the shifted growth bound inside a block and the first-arrival
rule across blocks. One successful search through $2^{32}$ proves
convergence, sharp first-drop deadlines 447 and 729, and the peak
on both clocks. This is a factor of 1,024 in interval size relative
to the kernel-only computation through $2^{22}$.
On the shortcut clock $H=M(32,189)$ is final for the running
maximum. Every trajectory from this interval that reaches $H$
shares a final 189-step path. The five eligible visits before
a drop also suffice to minimize the source and maximize the
multiplier for every deadline at least 189, without a size
restriction on rivals.

From `lean/` with Lean 4.37.0-rc1 run the following.

```sh
lake build Collatz.DropNative
lake env lean CheckDrop32.lean | diff -u drop32_verification.txt -
lake env leanchecker -v PrefixScan Collatz.DropClock Collatz.DropBlocks Collatz.DropTree Collatz.DropPeak Collatz.DropWitness Collatz.DropInverse Collatz.DropTable Collatz.DropOrdinary Collatz.DropNative
```

Lake precompiles the standalone `PrefixScan` library when it builds
a client. In a run here the `Collatz.DropNative` module took 3.1 s
with dependencies present. Times depend on the machine. Only the
single `native_decide` equality and its consequences in
[the axiom receipt](../../lean/drop32_verification.txt) require
trust in compiled evaluation. Replaying proofs with `leanchecker`
does not remove that assumption.

The independent [discovery scan](drop32.cpp) uses fixed low
representatives through bit 23, then a single-step tail and
replay from a potential record holder. It gives
[these witnesses](drop32.txt). Lean does not read the results.
From this directory run the following to compare.

```sh
g++ -O3 -std=c++17 -Wall -Wextra drop32.cpp -o /tmp/collatz-drop32
/tmp/collatz-drop32 | diff -u drop32.txt -
```

**Reassessment.** This uses the early height bound as a guard,
the drop bound to stop the table, and the multiplier estimate
to exclude starts beyond it. The distinct measures now interact
in one argument. A much larger cutoff still needs coverage of
every surviving high-bit lift. Do not spend the next checkpoint
raising this number by brute force. Study whether a family of
returns can be proved without giving all its rows the same drop
time. The two-fall record question in checkpoint 17 remains live.
No sequence of constant refinements is in progress.

## 19. Using the absolute interval twice

[Previous checkpoint](https://github.com/vkuncak/collatz/commit/719afc3afcaefaa8050bbaa38cc36544de597959) ·
[Guards and cycles](../../guide/short_periods.md) ·
[Comparisons](../../research_report/local_periods.md) ·
[Mathlib checks](../../lean-mathlib/README.md#bounds-without-an-external-interval)

A cycle minimum is now above $2^{32}$. Two fractions and the suffix
estimate give at least 125,743 shortcut steps, 79,335 odd inputs
and 205,078 ordinary steps. On the return clock, two thresholds
for the cuts give at least 33 visits to $20\bmod27$ and the
same bound on the length of every positive cycle of $F$. Both
implications at a minimum use the standard axioms. The
[unconditional applications](../../lean-mathlib/from_drop32_verification.txt)
use just the `DropScan.checked32` native-evaluation axiom from
checkpoint 18. The previous receipts for the earlier alternatives
also reproduce.

**Reassessment.** This shows two different ways a local interval
can improve absolute bounds without another orbit scan. Neither
argument will give a contradiction for all cycle lengths by
increasing one threshold. Return to the structural question in
checkpoint 17 about checking a proposed record from its rivals,
and ask which survivors of a drop test require individual work.
There is no active sequence of constant improvements.

## 20. From a two-fall record to an exact run length

[Chapter 45](../../lean/book/Chapter45.html) ·
[Guide](../../guide/record_window.md) · [Proof](../../research_report/record_window.md)

At a missed record, all later rises give further missed
records. With at most two falls on the first path the
converse holds. Preventing a switch of rows was essential.
For two falls, we can check the premise itself at any date
using three columns of at most $k+2$ one-fall rivals.
In the 112-row example, none of them even belongs to the table.
The proof and example use only core Lean with kernel reduction.

**Reassessment.** The invariant is the cost of a rival with
fewer falls, measured in columns it can give up. One saved
fall buys less than three columns for a sufficiently large
table. Look for a test for arbitrary fall counts with a
shared list of starts. Such an estimate would accelerate
a height calculation. An absolute convergence proof still
needs a descent argument on the other rows.

## 21. How much time can a rival give up?

[Chapter 46](../../lean/book/Chapter46.html) · [Guide](../../guide/fall_lag.md) ·
[Proofs](../../research_report/fall_lag.md)

The earlier restriction to two falls can be removed. With
$2b\le N$ and $8(b-1)\le N$ only the last $3r$ dates
matter for a rival saving $r$ falls. At any fixed positive
$b$ the number of rows needed is polynomial in bit length.
The proof turns an exponential additive correction into a
linear one while a rival stays outside. A six-fall example at
cutoff 105 has its missed record on the penultimate row.

**Reassessment.** The more useful version of the proof separates
the actual table size $N$ from the inverse cutoff $D$. A winner
very near the top can certify a record in a whole range of
larger tables. Try this for the 64-bit record, which has only
two falls. Compare the actual cost of kernel reduction for
the parity list and a sum of residues for the fall positions.

## 22. A kernel proof of the 64-bit peak and both endpoints

[Chapter 47](../../lean/book/Chapter47.html) · [Guide](../../guide/peak_interval.md) ·
[Proof](../../research_report/peak_interval.md) · [Axioms](../../lean/record64_kernel_verification.txt)

The two-cutoff version of the comparison pays off. Applying
the low-bit list directly required recomputing many paths.
A short bounded attempt did not finish. We switched to
the sum for two fall positions. With shifted input $x+1$ the
formula is a sum of two residues modulo $2^{71}$. One check
at 71 rules out all rivals through step 73. The new proof
uses kernel reduction in place of the original 37,694 native
suffix checks. It also proves uniqueness throughout the exact
interval of winning cutoffs and identifies the change of
inverse estimate at step 22.

**Reassessment.** The relevant parameter is the number of
exceptions to the most favorable parity. The estimate helps when testing against
a known high path. A late first drop can have many falls.
Compare the relevant fall counts for first descent with the
ones that determine a tight maximum. Check whether the
same type of search can work without assuming near-maximal
growth.

## 23. How much can parity predict about first drops?

[Chapter 48](../../lean/book/Chapter48.html) · [Guide](../../guide/drop_scores.md) ·
[Proof](../../research_report/drop_scores.md) · [Axioms](../../lean/drop_scores_verification.txt)

An exact first drop through 447 for every start at least
two suffices to get agreement of the coefficient search
on the compiled interval for all budgets. This lets us
apply a wider gap estimate outside the interval and extend
the uniform result. The rule with increments $+27767,-47468$
works exactly through 125,742 steps. The same score now
covers running maxima on every band with long blocks.

**Reassessment.** This explains both the reach and the
limit of the method of checkpoint 22. We can size a 64-bit
sieve entirely in the kernel, but the number of remaining
starts after 64 steps still exceeds $2.75\cdot10^{16}$.
Use the additive score to share work **past** the available
precision. Compare a modular rotation of an entire group
of starts with the cost of checking each one. Keep the
convergence-only comparison separate from the deadline
and maximum in checkpoint 18. No constant refinement is active.

## 24. Modular screening and first-drop dates

[Chapter 49](../../lean/book/Chapter49.html) · [Guide](../../guide/modular_screen.md) ·
[Proof and timings](../../research_report/modular_screen.md)

Low bits force all lifts to drop, all to wait, or allow
both outcomes, with the small-start qualifications in the
report. For the actual range of lifts use Angeltveit's cyclic
ordering. Splitting this lookup itself gives an exact smaller
representation. All six Lean modules use only standard axioms.

For the [separate experiment](screen.cpp) run here with GCC
or a compatible compiler. Leave assertions enabled.

~~~sh
g++ -O3 -march=native -std=c++17 -Wall -Wextra screen.cpp -o screen
./screen 22 20 6
./screen 22 20 11 -1 1
python3 bench.py
~~~

Arguments are input bits, lookahead bits, second part length,
mode and optional smaller-source tests. Modes 0 through 3 are
no lookup, direct, packed, and factored. Mode -1 runs all.
Input bits range from 9 to 40, lookahead from 12 to 24 and
second part from 6 to 12 with at least six bits in the first
part. The mode argument defaults to -1. Smaller-source tests
are off by default. The first two calls cross-check the
bits at surviving leaves with direct orbits. The same comparison
passed under GCC's undefined-behavior sanitizer at 9, 14, 17,
19 and 22 bits for lookaheads 12 and 18, using the portable
bit deposit. The [32-bit run](screen_results.txt) compares
counts and sums of surviving starts modulo $2^{64}$. These
are regression checks. No benchmark is a Lean premise.

**Reassessment.** The lookup saves time, the factored
representation saves table bytes. Neither alters the
exponential number of families for a fixed number of lifts.
Split the word further and count modular sums on the
actual interval instead. Test the result **past** 64 steps
where the full-period count no longer applies. Compare
the work of counting with that of actually reporting and
settling every remaining start.

## 25. Counts beyond one period

[Guide](../../guide/count_dates.md) · [Report](../../research_report/count_dates.md) ·
[Chapter 50](../../lean/book/Chapter50.html) · [Measurements](count_results.txt)

We counted first drops instead of extending individual
orbits. At 65, 67, 69, 70, 72 and 73 steps, rank queries
on partial periods cut the number waiting below $2^{64}$
from 27,542,195,013,871,668 to 16,277,367,199,623,761.
The other dates in between have zero first drops.
The modular identities, counting theorem, subtraction
and worked example are in Lean. The measurements after
time 64 are C++ only. To repeat from this directory use

~~~sh
g++ -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp count.cpp -o count
OMP_NUM_THREADS=3 python3 table.py
~~~

The optional `screen` executable from checkpoint 24 supplies
an independent check at time 46 for 32-bit starts. The
first four parameters after the program name are the
input width, date, length of the first half and bucket
width in bits. No arguments runs small comparisons.
Repeated all small comparisons, `32 46 25 6` and
`64 65 35 9` under `-fsanitize=undefined -fno-sanitize-recover=all`.

**Assessment.** A count can be much cheaper than a list.
The remaining question is how to build a list at a longer
deadline with a cost comparable to its size. The
[Schroeppel–Shamir method](https://doi.org/10.1137/0210033)
suggests streaming pair sums. The 64-bit maximum through
73 and the first drops through 73 now describe the same
starts up to the same step. We need additional control
of the later trajectory. No cutoff refinement is active.

## 26. Stream the survivors at a longer cutoff

[Chapter 51](../../lean/book/Chapter51.html) ·
[Guide](../../guide/stream_search.md) ·
[Argument](../../research_report/stream_search.md) ·
[Tests](stream_results.txt)

Counting and writing a list have different costs. For
$N=2^k$ the new implementation generates sorted sums of
pairs from four short lists, cut at equal budgets of
one unit per rise and two per fall. The list capacities,
unique cuts, matching criterion, memory needed for the
current window and exact output states have Lean proofs.
The complexity of the heap implementation is a written
argument. The [correction](../../lean/Collatz/SmallCorrection.lean)
turns the count into an exact result for actual waiting at
**every** $t\ge k\ge2$. The [Mathlib argument](../../lean-mathlib/CollatzAnalysis/StreamBound.lean)
uses the earlier power separation to put this correction
within the time budget for $t\le2k$. It takes no outside
logarithm hypothesis.

At $\lfloor1.5k\rfloor$ the counting time and working
space exponents are $0.7162,0.3581$ or $0.925,0.254$.
At $\lfloor1.91k\rfloor$ they are $0.912,0.456$.
Add the output length for a listing, omitting polynomial
factors throughout. Taking [Jha, Theorem 1](https://doi.org/10.5281/zenodo.25202943)
as an input gives $0.9288$ or $0.9229$ for checking any
polynomial deadline at least as long. We independently
regenerated the four numerical certificates from version
2 and ran the supplied checks. The analytic estimate
remains an explicit assumption. See also
[Nashida §17](https://doi.org/10.5281/zenodo.23019994)
and the [four-list method](https://doi.org/10.1137/0210033).

Reproduce these small end-to-end runs from this directory
with Python 3.10 or later. No third-party packages are needed.

~~~sh
python3 -IB streams.py
python3 -IB streams.py 18 --rate 150
python3 -IB streams.py 18 --rate 150 --outer
python3 -IB streams.py 18
python3 -IB streams.py 18 --paid
python3 -IB streams.py 18 --extra 0
~~~

**Assessment.** The size of an exceptional set is useful
when we can generate the set in comparable time. The
earlier height comparison controls where a strict
parity test might fail. The new search connects these
two arguments. It does not give practical constants
at 64 bits. Measure the outputting version against
the bitmap, including the cost of actually finding
lower iterates. Keep direct descent and merging with
a smaller start separate. No constant refinement is active.

## 27. Unsigned arithmetic

[Chapter 1A](../../lean/book/Chapter01A.html) ·
[Report](../../research_report/machine_words.md) ·
[Guide](../../guide/machine_words.md)

We study a different loop in which the odd numerator is
reduced modulo $2^w$ before division. It has a complete
32-bit termination check, a seven-step cycle in infinitely
many widths and two exact zero basins. The 64-bit period
search is an experiment with proved filters. It gives no
all-input answer for that width.

From this directory, on a 64-bit Linux host with GCC and OpenMP,
run the following. Keep assertions on. The log is independent of
thread scheduling when no witness occurs. Use one worker for
a lower peak memory footprint.

```sh
g++ -O2 -std=c++17 -Wall -Wextra -fopenmp -fsanitize=undefined -fno-sanitize-recover=all cyclic.cpp -o /tmp/test-cyclic
python3 check_cyclic.py /tmp/test-cyclic
g++ -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp cyclic.cpp -o /tmp/cyclic
OMP_NUM_THREADS=3 /tmp/cyclic 64 2 64 > /tmp/cyclic.log
cmp /tmp/cyclic.log checked64.txt
cd ../../lean
lake build Collatz.WrapFamily Collatz.WrapZero Collatz.WrapNative Collatz.WrapBudget Collatz.WrapCut
lake env lean CheckWrap.lean > /tmp/word-check.txt
cmp /tmp/word-check.txt wrap_verification.txt
```

The small regression checked 18 functional graphs and 382
replay counts. The full search took approximately 132 seconds
here with three workers. Period one fails the proved odd-count
condition. For periods 2 through 64 there were no hits.
The 45 Lean dependency queries distinguish the two native checks.
The existing checks on exact orbits do not import this detour.

The fresh idea is to view the lower-half machine as the graph
left after forbidding one bit of an exact trajectory. This
suggests a test of the frequency of that bit on **ordinary**
paths. The literature comparison is in the
[report](../../research_report/machine_words.md#literature-and-the-choice-of-representatives).

## 28. Visits to one binary digit

[Chapter 52](../../lean/book/Chapter52.html) ·
[Report](../../research_report/digit_frequency.md) ·
[Guide](../../guide/digit_frequency.md)

A separate score scan bounds $5h-3t$ on every lower-half
32-bit machine segment by 104. Its application to the
**exact** map counts interruptions of the predicted low
bits. The result for a cycle is $31t\le20852H$ with $H$
the number of inputs having bit 31 set. For the 64-bit
machine, each block of 1306 inputs after the first step
must have a hit if the loop never exits.

```sh
cd ../../lean
lake build Collatz.WrapDigit
lake env lean CheckDigits.lean > /tmp/bit-check.txt
cmp /tmp/bit-check.txt digit_verification.txt
```

The compiled check took about 10 seconds here. Of the 45
queries the exact numerical results depend on `Digit.checked`.
The machine corollaries use the earlier `DropScan.checked32`
as well. None uses `Wrap.checked32`.

**Assessment.** The source of the gain is an estimate of
the transient score. Knowing that all lower states eventually
exit would not supply that estimate directly. Next distinguish
the arbitrary length of a finite path with a given digit from
the existence of a single infinite trajectory. Compare
[Nashida, Lemma 2.4](https://doi.org/10.5281/zenodo.23081448)
on lifting finite paths. No constant refinement is active.

## 29. A test for every period

[Proof and sources](../../research_report/wrap_multiplier.md) ·
[Guide](../../guide/machine_words.md#what-the-parities-can-tell-us) ·
[Book](../../lean/book/Chapter01A.html)

For a putative 64-bit cycle above 1 with any wrap, one
least-period lap has $3^h/2^t>11/10$. The lookup at 32
steps needs just a binomial count. A sum of reciprocals
over the distinct odd inputs is below 3. The arithmetic
uses the band $2^{32}<x<2^{63}$.

```sh
cd ../../lean
lake build Collatz.WrapFamily Collatz.WrapZero Collatz.WrapNative Collatz.WrapBudget Collatz.WrapSign
lake env lean CheckWrap.lean | diff -u wrap_verification.txt -
cd ../lean-mathlib
lake build CollatzAnalysis.WrapSeparation
lake env lean CheckMachine.lean | diff -u machine_verification.txt -
lake env leanchecker -v CollatzAnalysis.WrapResidues CollatzAnalysis.WrapHarmonic CollatzAnalysis.WrapPacking CollatzAnalysis.WrapRotation CollatzAnalysis.WrapWeights CollatzAnalysis.WrapLog CollatzAnalysis.WrapSeparation
```

There are now 55 core queries for the machine and 31
for this Mathlib proof. All seven Mathlib modules replayed.
The sign argument depends only on the ordinary
`DropScan.checked32` computation among the native scans.

**Assessment.** This changes the high-level question.
A wrapping lap would be a negative rational periodic
point in the 2-adic description. Investigate whether
this forces a large exact trajectory to meet bit 63
within a finite time. The issue is the difference between
lifting every finite path and lifting the infinite path
from a fixed positive integer. No constant refinement is
active.

## 30. Reading a single bit

[Chapter 53](../../lean/book/Chapter53.html) ·
[Report](../../research_report/bit_readings.md) ·
[Guide](../../guide/bit_readings.md)

For one fixed bit and fixed lower digits, each reading
specifies one bit of the exact start. The general finite
path lifting observation is already in Nashida, Lemma 2.4.
We give a four-register procedure, prove that a single
eventually periodic column detects an actual repeat, and
use checkpoint 29 to prove that bit 63 must be seen on any
exact path starting at or above $2^{63}$.

```sh
cd lean
lake build Collatz.DigitExamples Collatz.DigitStream
lake env lean CheckReadings.lean | diff -u readings_verification.txt -
cd ../lean-mathlib
lake build CollatzAnalysis.HighDigit
lake env lean CheckHighDigit.lean | diff -u high_digit_verification.txt -
lake env leanchecker -v CollatzAnalysis.HighDigit
```

The 36 core results have no native dependency. The six
Mathlib queries use the native computation at checkpoint 18.
The module replayed. No scan of the 64-bit state space is
needed.

**Assessment.** The bit-63 result controls what can happen
after a large value has been attained. To remove the fixed
width, try bounding the total correction on a simple exact
arc, uniformly in its maximum. That would compare every
wrap with the entire preceding arc. No sequence of constant
refinements is active.

## 31. Error on a simple exact path

[Chapter 54](../../lean/book/Chapter54.html) ·
[Report](../../research_report/score_paths.md) ·
[Guide](../../guide/score_paths.md)

The score of Chapter 11 and Nadir's inverse potential can
be used together. Counting by depth and score gives a bound
on all later depths. No ceiling, expected behavior or interval
verification enters the high-segment proof. It gives a factor
below $e$ above $2^{32}$, below $4/3$ above $2^{63}$ and
below $10/9$ above $2^{96}$, including the floor in each case.
The second gives simultaneous minima at all budgets for
$k\ge64$ and the third gives two possible times for a new
peak for $k\ge96$. With checkpoint 18, the first bounds
all rivals of an escaping trajectory relative to its
initial value.

```sh
cd lean
lake build Collatz.ScoreSource
lake env lean CheckScore.lean | diff -u score_verification.txt -
cd ../lean-mathlib
lake build CollatzAnalysis.ScoreEscape
lake env lean CheckHighPaths.lean | diff -u high_paths_verification.txt -
lake env leanchecker -v CollatzAnalysis.ScoreMass CollatzAnalysis.ScoreBand CollatzAnalysis.ScorePack CollatzAnalysis.ScorePotential CollatzAnalysis.ScorePay CollatzAnalysis.ScoreTail CollatzAnalysis.ScoreCharge CollatzAnalysis.ScoreLog CollatzAnalysis.ScoreRecords CollatzAnalysis.ScoreEscape
```

There are 23 core and 56 Mathlib queries. All ten
Mathlib modules replayed. Only the last three queries
need `DropScan.checked32`.

**Assessment.** A width-independent estimate on a simple
arc is the structural change here. Apply the first row
between wraps. A wrap loses a factor of at least three
and an exact piece can compensate by less than $e$.
Then return to the fixed-bit result. The choice of
four upper bits and three example floors took less than
20 minutes of the two-hour budget. Pause further numerical
refinement to pursue these consequences.

## 32. Each overflow

[Report](../../research_report/overflow_count.md) ·
[Guide](../../guide/machine_words.md#counting-every-overflow)

At widths $w\ge63$ a lap with $q>0$ overflows has
multiplier above $(11/10)^q$. The exact pieces are
automatically simple before the crossing. This gives
a bitwise OR result from column 62 upward on exact orbits.

```sh
cd lean
lake build Collatz.OverflowBits
lake env lean CheckOverflow.lean | diff -u overflow_verification.txt -
cd ../lean-mathlib
lake build CollatzAnalysis.WideSign
lake env lean CheckWideSign.lean | diff -u wide_sign_verification.txt -
lake env leanchecker -v CollatzAnalysis.WideSign
```

There are 28 core queries and six Mathlib queries.
The only native input is the earlier exact height result.
The Mathlib module replayed.

**Assessment.** To reach all word widths, ask whether
the correction stays below 3 on **any** simple segment
before 1. Split at the first entrance to the checked
interval. Noninitial odd inputs are units modulo 3.
This reduces the exceptional reciprocal sum. Inside
the interval, combine the 447-step first drop with its
power gap, leaving a small finite table. This would also
give a bound for the residue on a whole terminating path.
The size thresholds in the previous checkpoint are
unchanged.

## 33. Every column

[Report](../../research_report/global_residue.md) ·
[Guide](../../guide/global_residue.md) ·
[Chapter 55](../../lean/book/Chapter55.html)

For a simple segment with every input above 1, the
correction from the omitted ones stays below $e$.
We use [Nadir's potential](https://doi.org/10.5281/zenodo.24989605)
with the preceding score count, saving a residue class
modulo three. Below $2^{32}$ we need a quantitative first
drop and a separate small calculation through $2^{20}$.
No published delay record enters the theorem.

This removes the width condition of checkpoint 32.
For exact $T$ and $n\ge x>0$, the OR of all rows through
step $n$ has no gaps. On a cycle, one lap suffices.

```sh
cd lean
lake build Collatz.ResidueDrop Collatz.ResidueNative Collatz.ResidueConsequences
lake env lean CheckResidue.lean | diff -u residue_verification.txt -
cd ../lean-mathlib
lake build CollatzAnalysis.AllWidths
lake env lean CheckWhole.lean | diff -u whole_verification.txt -
lake env leanchecker -v CollatzAnalysis.UnitBand CollatzAnalysis.UnitPack CollatzAnalysis.UnitArc CollatzAnalysis.UnitCost CollatzAnalysis.SmallCost CollatzAnalysis.MiddleCost CollatzAnalysis.WholeCost CollatzAnalysis.AllWidths
```

There are 14 core and 35 Mathlib queries. All eight
Mathlib modules replayed. The only compiled assertions
in the final theorems are `DropScan.checked32` and
`ResidueBound.checked20`.

**Assessment.** This answers the question about the
whole path and all widths. The next question for the
machine is what a **long** wrapping cycle would need
to do, since the new theorem tests the sign and does
not give a period bound. For exact arithmetic, revisit
the prefix computation with several inverse competitors
at once. Distinguish candidates that survive a sieve
from actual runtime including table construction.
Keep numerical tuning of the score estimates paused.

## 34. Many paths to a single state

[Report](../../research_report/inverse_sieve.md) ·
[Guide](../../guide/inverse_sieve.md) ·
[Chapter 56](../../lean/book/Chapter56.html)

A table indexed by the endpoint modulo $3^j$ maximizes
the integer score for at most $j$ odd steps, regardless
of time. Limiting the table to the odd count since a
cut allows just one cyclic lookup. Exact paths and the
64-bit machine use different hypotheses. In particular
the unsigned test follows an actual unwrapped rival to
a possibly wrapped reference path.

```sh
cd lean
lake build Collatz.MachineExtra Collatz.InverseExample
lake env lean CheckRivals.lean | diff -u rivals_verification.txt -
```

There are 43 queries. The only extra axiom, in six
machine queries, comes from the native exact interval
check. From this directory the following reproduce the
bounded comparison. Use an x86-64 Linux host with
GCC and Python 3. The timings will vary.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror -march=native inverse.cpp -o /tmp/inverse
python3 bench_inverse.py 9 /tmp/inverse
g++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all inverse.cpp -o /tmp/inverse_check
python3 check_inverse.py /tmp/inverse_check
```

All 40 whole-list comparisons against explicit reverse
enumeration agreed. There are $2,5,15,44,132,394,1174,3522$
zero entries in the tables through depth eight.
[Raw medians](inverse_times.txt) include initialization.
The first comparison holds both the initial mod-9 test
and the initial $1^k00$ test fixed. The internal comparison
alone reduced the calls from 7,593,087 to 5,570,347 at
$j=8$ and cut total time from 221.4 to 174.8 milliseconds.

**Assessment.** The reset resolves a difference in
information across a cut. The timing gain is limited.
No further table tuning is planned. For the machine,
instead of testing a longer list of periods, use
intervals of starts sharing overflow decisions to ask
how long **any** trajectory can stay high. This is
also a question about exact arcs between overflows.

## 35. The upper interval

[Report and literature](../../research_report/high_band.md) ·
[Guide](../../guide/high_band.md) ·
[Chapter 1A](../../lean/book/Chapter01A.html) ·
[Chapter 53](../../lean/book/Chapter53.html)

From $[2^{61},2^{63})$, the 64-bit loop has unique records
of 87 steps to drop and 95 to leave. The exact map has a
unique 82-step exit, upwards. The **low words** of the exact
map can stay in the interval for 95 consecutive values.
Every exact start attaining this belongs to one specified
class modulo $2^{158}$, with no upper bound on the other
digits. The lifting principle is prior work. Determining
the path, its length and its unique first word is the new
calculation. We have no full classification at 64 bits.

From `lean/`, use the pinned Lean 4.37.0-rc1.

```sh
lake build Collatz.BandLeast Collatz.BandClass Collatz.BandExact
lake env lean CheckBand.lean | diff -u band_verification.txt -
```

The [85 queries](../../lean/band_verification.txt) isolate
the two new native checks `Band.checked` and `Band.checkedExact`.
The witnesses and the construction of the 158-bit representative
use kernel reduction. The least-failure statement also uses
the earlier exact height check. The stand-alone binary of the
two-sided Lean check used 95,952 KiB peak RSS and took 6.4 s in
one x86-64 Linux run. To measure this separately from building
the proofs, run from `lean/` with the toolchain on PATH.

```sh
tmp=$(mktemp -d)
cp BandScan.lean "$tmp/Bench.lean"
echo 'def main (args : List String) : IO Unit := IO.println (Collatz.Band.run ((args.headD "25").toNat!))' >> "$tmp/Bench.lean"
(cd "$tmp" && lean -c Bench.c Bench.lean && leanc -O3 -o bench Bench.c)
python3 -c 'import resource,subprocess,sys,time; t=time.monotonic(); subprocess.run([sys.argv[1],"25"],check=True); print(time.monotonic()-t,resource.getrusage(-1).ru_maxrss)' "$tmp/bench"
```

Two C++ implementations give different checks, neither
an input to Lean. From this directory, use GCC with
unsigned 128-bit support.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror band_join.cpp -o /tmp/band_join
/tmp/band_join
g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror band.cpp -o /tmp/band
for mode in drop leave exact; do
    echo "# $mode"
    /tmp/band 64 "$mode" || exit 1
done > /tmp/band64.txt
diff -u band64.txt /tmp/band64.txt
g++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all band.cpp -o /tmp/band_check
python3 check_band.py /tmp/band_check
```

[Two-sided implementation](band_join.cpp). The instrumented
run took 2.1 s here. The same counts held under the undefined
behavior sanitizer. The table stores 2,646,571 keys. The
2,720,099 forward groups cover 2,490,933,124,793 odd midpoint
candidates. The lookup produces 7,776,208 matches, of which
5,669,866 exit in the next three steps. The inverse rejects
false matches and leaves 256,964 reconstructions for replay.
One start attains each deadline.

[Forward-only implementation](band.cpp). No inverse table.
The small stack and histogram suffice. A 160-step safety cap
returns a nonzero status if any singleton is unresolved.
The exact, unsigned drop and unsigned exit runs took about
0.11, 1.6 and 93 seconds respectively. [The output](band64.txt)
gives first time, number of starts and least start at this
time for each task. No 64-bit case hit the cap. The
[Python comparison](check_band.py) independently checks all
51 whole distributions at widths 3 through 19, including
the unresolved cases, and all 264 recorded witnesses at 64.
It also replays the exact 158-bit representative.
The histograms and timings are experimental. The sharp
deadlines and the uniqueness of the maximizers have
separate proofs in Lean.

**Assessment.** This was a structural choice of interval.
Two even steps force departure and a single trit gives
the odd predecessor. Expanding to a larger interval would
lose that property. There is no series of constant
refinements in progress. Keep the earlier high-path
numerical tuning paused. Look instead for a width-independent
explanation of high runs, and for which statements about
the finite graph transfer both ways to exact trajectories.

## 36. Two bit counts

[Report and literature](../../research_report/machine_criterion.md) ·
[Guide](../../guide/machine_criterion.md) ·
[Chapter 57](../../lean/book/Chapter57.html)

All-input termination at word width $b+1$ is equivalent to
a uniform upper bound on $5h-3t$ on **exact** segments
missing bit $b$. This uses both the transfer from checkpoint
28 and lifting from checkpoint 30. The least failure, if
there is one, forces excess at least $\lceil i/53\rceil$
at every prefix $i$. At bit 31 we prove optimality of 104
even on the exact problem. At bit 63 a single length with
$401h<253t$ on all such segments would suffice.

From `lean/` the [36 queries](../../lean/charge_verification.txt)
include the basic equivalence at 64 bits with no native
assumption and two distinct applications of old checks.

```sh
lake build Collatz.ExactCharges32 Collatz.ExactCharges64
lake env lean CheckCharge.lean | diff -u charge_verification.txt -
```

**Assessment.** The transfer loses nothing on the constant.
Improving that constant at a smaller width cannot by itself
resolve the next width. The main new question concerns
**height**. If we allow arbitrary exact starts while a
fixed bit stays clear, is unbounded relative gain equivalent
to a machine cycle that actually wraps? Compare the sign
theorem and look at the arithmetic of the explicit seven-step
family. The numerical refinements remain paused.

## 37. Height and first drops

[Report](../../research_report/missing_height.md) ·
[Guide](../../guide/missing_height.md) ·
[Chapter 58](../../lean/book/Chapter58.html)

There is no intermediate growth case. With bit $b$
clear, either all peak times can be brought below
$2^b$ on their own paths, or there are classes
growing exponentially at every prefix up to any
prescribed time. The latter occurs exactly when a
cycle overflows. A small nontrivial exact cycle would
also prevent unsigned termination. A common deadline
for a first drop or a set bit characterizes termination
without either possibility left out.

From `lean/` the [42 queries](../../lean/quiet_verification.txt)
have no native dependence.

```sh
lake build Collatz.QuietTest
lake env lean CheckQuiet.lean | diff -u quiet_verification.txt -
```

From `lean-mathlib/` the [11 queries](../../lean-mathlib/quiet_height_verification.txt)
instantiate the exact error input with the two earlier
computations for the general statement and the exact
height through $2^{32}$ alone for bit 63.

```sh
lake build CollatzAnalysis.QuietHeight
lake env lean CheckQuietHeight.lean | diff -u quiet_height_verification.txt -
lake env leanchecker -v CollatzAnalysis.QuietHeight
```

**Assessment.** A single growing return is a compact
negative certificate. The large finite bounds on a
positive certificate are not a computational strategy
for 64 bits. Next, exploit **width** as the variable
instead of the time cutoff. Read simultaneous zero
digits in the 2-adic lifts. No series of numerical
threshold improvements is active.

## 38. Fourteen values

[Report](../../research_report/top_bits.md) ·
[Guide](../../guide/top_bits.md) ·
[Chapter 59](../../lean/book/Chapter59.html)

For any fourteen consecutive **exact** values the
bitwise OR has a one in each of the leading twelve
positions of the maximum. The counterexamples to
both improvements are kernel calculations. The
general result uses the compiled check `Gap.checkedTop`.

```sh
python3 check_top.py
cd ../../lean
lake build Collatz.TopTwelve
lake env lean CheckTopBits.lean | diff -u top_bits_verification.txt -
```

[The independent script](check_top.py) checks all
131,072 rows of the large-position graph in both
directions. At length 12 there are 38 possible
starts and 89 possible ends. At length 13 neither
direction finds a path. It checks 126,976 small
cases, both witnesses and 1,000 additional windows
on positive starts of up to 4,096 bits. The extra
counts and samples are diagnostics. See the
[17 queries](../../lean/top_bits_verification.txt)
for the Lean results.

**Assessment.** We obtained a short statement about
ordinary orbits by deliberately retaining multiple
possible steps. A surviving graph cycle might be
spurious. Next return to missing columns in a machine
word. Unlike the case of leading digits, the top
boundary there admits a wrap. The question is which
gaps between zeros can actually persist. There is no
sequence of constant refinements in progress.

## 39. Two missing bits

[Report](../../research_report/two_missing.md) ·
[Guide](../../guide/two_missing.md) ·
[Chapter 60](../../lean/book/Chapter60.html)

At gaps 1 through 11 the final remainder is forced
below the lower threshold after a wait bounded in
terms of the lower position. Only gap six needs
that dependence. The pair 25 and 37 permits
arbitrarily large **relative** gain. Also a
wrapping 64-bit lap has all bits 52 through 62
set in its OR.

```sh
python3 check_gap.py
cd ../../lean
lake build Collatz.GapGain
lake env lean CheckGap.lean | diff -u gap_verification.txt -
```

The [60 queries](../../lean/gap_verification.txt)
distinguish a single compiled check from the kernel
proofs of the examples. The [script](check_gap.py)
independently checks the graphs, the 28,658 direct
cases and the gap-six centers. It constructs exact
trajectories through 200 steps for the gap-six
lower bound and copies up to 100 laps at gap twelve.

**Assessment.** The obstruction at twelve comes from
a real cycle with six odd inputs in seven, already
familiar from the width family in Chapter 1A.
The next question is about all widths at once.
Use the 2-adic periodic point of this word to decide
when it fits and what that means for an exact lift.
The numerical refinements remain paused.

## 40. Widths of a given word

[Report](../../research_report/widths.md) ·
[Guide](../../guide/widths.md) ·
[Chapter 61](../../lean/book/Chapter61.html)

Each fixed parity word has an eventually periodic set
of machine widths. The seven-step family gives two
progressions. Its exact copies can have many zero
bits simultaneously, including five below position
64. Admissible widths of any fixed expanding word
are at least twelve apart.

```sh
python3 check_width.py
cd ../../lean
lake build Collatz.WidthMany Collatz.WidthCompare
lake env lean CheckWidth.lean | diff -u width_verification.txt -
```

The [65 queries](../../lean/width_verification.txt) use
no compiled decision axiom except for the spacing
corollary. The [independent script](check_width.py)
compares 8,190 words with full state enumeration at
widths 2–16 and replay at width 64. It checks the
seven-step answer through width 1,000 and 40 exact
starts up to 1,006 steps. The general proofs do not
use the script. The [literature updates](../../research_report/machine_words.md#three-meanings-of-overflow-in-the-literature)
also distinguish hardware overflow guards, saturation
and host recomputation.

**Assessment.** Varying the width produces an exact
example simultaneously missing bits 12, 25, 37, 50
and 62 with large gain. Are five best possible among
the low 64, and is that set unique? A set of five
separated by twelve has a member below 16. Classify
the possible low traces there and use extra readings
of the low bit to determine the other positions.
There is no ongoing series of constant refinements.

## 41. Five missing positions

[Report](../../research_report/five.md) ·
[Guide](../../guide/five.md) ·
[Chapter 62](../../lean/book/Chapter62.html)

For a gain above $2^{128}$ at least 59 low bits
appear among the first 64. The only five omissions
are $12,25,37,50,62$. An unsigned 64-bit lap with
an overflow would have to show 60 positions. A
projection to a missing bit gives another wrapping
lap of the same period. This last implication
uses no estimates on the size of the exact orbit.

```sh
python3 check_five.py
cd ../../lean
lake build Collatz.FiveIllustration Collatz.LapTimes
lake env lean CheckFive.lean | diff -u five_verification.txt -
```

The [43 queries](../../lean/five_verification.txt)
separate the two compiled tests from projection
and explicit kernel computations. The [script](check_five.py)
checks the direct cases and obtains five independent
samples by modular inversion. It tests exact examples
through 5,600 steps. Ten selected terminating 64-bit
paths have thirteen overflow inputs late enough for
both local tests. These examples measure no frequency.

**Assessment.** The upper and lower bounds meet
on one fixed set of positions. To go further it is
more useful to understand the first possible gap
than to decrease the sufficient gain threshold.
Which periodic paths can keep two bits twelve
apart clear? Does this determine the density of
missing bits on larger exact trajectories? Keep
the original height refinements paused.

## 42. Common words

[Report](../../research_report/twelve.md) ·
[Guide](../../guide/twelve.md) ·
[Chapter 63](../../lean/book/Chapter63.html)

Arbitrarily large exact gains missing any prescribed
finite list of positions are decidable from the
smallest machine. Test its expanding laps on the other
widths. At distance twelve the only possible pattern
is six odd inputs and one even, up to phase and
repetition. The least maximum position allowing
$n\ge2$ omissions is $\lfloor25n/2\rfloor$. On a
64-bit lap with overflow every two missing positions
must now be at least thirteen apart.

```sh
python3 check_twelve.py
cd ../../lean
lake build Collatz.TwelveRank
lake env lean CheckTwelve.lean | diff -u twelve_verification.txt -
```

The [48 queries](../../lean/twelve_verification.txt)
show that the general test needs no compiled decision
axiom. The sharp count uses three. The independent
[script](check_twelve.py) verifies both finite graph
properties, the small cycles through width 18, the
corresponding admissions through width 256 and 99
exact examples through the hundredth missing bit.

**Assessment.** The common word test isolates a
case in which the computation can genuinely start small.
With only bit 63 prescribed we do not have that advantage.
Test the method on real width pairs with a streaming
search. Can we classify the possible higher partners
of a fixed small position for all widths at once?
Do not interpret repeated improvements to a width
cutoff as a solution of the 64-bit problem. The
earlier high-path constant work remains paused.

## 43. Edition for review

[Chapter 1A](../../lean/book/Chapter01A.html) ·
[Comparison](../../research_report/machine_words.md) ·
[Examples](../../guide/machine_words.md) ·
[Continued goals](../../CONTINUATION.md)

Taking the least representative after exact division gives
$R_k=W_{k+1}$. All-input termination is equivalent across
the two domains. The zero count depends on which inputs we
allow. There are 52 for the unsigned 64-bit program, 26 for
$R_{63}$, and only zero itself for $R_{64}$. More generally
even $k$ preserves positivity, while odd $k$ admits a
positive preimage of zero.

* For the first disagreement use the [ordinary maximum](../../lean/Collatz/WrapMaximum.lean).
  On an unsigned 64-bit machine every 40-bit input gives
  exact outputs through step 39. The largest first differs
  at step 40.
* In the other direction an [expanding return](../../lean/Collatz/WrapConnection.lean)
  is equivalent to unbounded exact gains with a specified
  bit clear. The nine-bit lap from 47 is the short example.
  This leads into Chapters 52–53 and 58–63.
* For a limit on this reasoning see [703](../../lean/Collatz/WrapMod.lean).
  It reaches 20 modulo 27 after eight exact steps. The cycle
  from the same start under $R_{12}$ never visits this class.

```sh
cd ../../lean
lake build Collatz.WrapConnection
lake env lean CheckWrapMod.lean | diff -u wrap_mod_verification.txt -
```

All [18 queries](../../lean/wrap_mod_verification.txt)
for this comparison are free of native computation axioms.
For this edition we built both Lean projects at 4.37.0-rc1.
All 22 changed core check files and eight changed Mathlib
check files reproduced their recorded outputs, with
3,065 and 2,312 axiom queries respectively. The earlier
compiled scans and written arguments retain their stated
dependencies.

The [source snapshot](https://github.com/vkuncak/collatz/commit/ccdc51c9439274078afb11ee8f5d953a2a0ea459)
passed the [Pages workflow](https://github.com/vkuncak/collatz/actions/runs/49569577236).
The book contains 711 results and 1,316 entries in the
statement register. We checked 70 pages, 54,923 local link
targets, 141,615 previews and 625 complete Lean sources.
Reader tests at widths of 320, 360, 768 and 1,100 pixels
covered the tables, the definition preview, opening the
source, and the links between Chapters 1A, 2 and 63.

The [print edition](../../lean/book/Collatz-in-Lean.pdf)
uses that same snapshot. Chapter 1A occupies pages 12–29.
The [generator](../../lean/scripts/print_book.py) now fills
the page numbers from the links after a single layout.
Two consecutive layouts of this book disagreed on 11
destinations. The new check detected all 11 differences
in the old output. All 161 printed references to page numbers
in the contents, short tour and register agree with the
saved links in this edition. We checked 1,011 pages, 848
bookmarks and 5,971 internal links.

The [64-bit search](#27-unsigned-arithmetic) was repeated
with two workers. Its output matched the complete log
byte for byte, with 15,695,395 candidate replays and
peak memory use of about 1.76 GiB on this host. The
sanitized small tests reproduced all 382 comparisons.
The [C++ enumeration](cyclic.cpp) is outside Lean
**[NoLean]**. The period cutoff remains 64.

**Assessment.** The two directions answer different questions.
The maximum controls how long one can trust an entire table
of machine results. The repeating word gives exact examples
whose starts vary with the desired gain. Neither proves that
all 64-bit inputs exit. The next investigations belong to
separate PRs. Keep the search for witnesses and dates of
exact peaks separate from the finite machine experiment.
