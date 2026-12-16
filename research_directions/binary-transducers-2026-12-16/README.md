# Sequences of binary Collatz transducers

## 1. Two clocks, 16 December 2026

The [report](../../research_report/binary_transducers.md) proves the
exact state count in the least-significant-bit-first deterministic
model with final output. The [guide](../../guide/binary_transducers.md)
works through an example. The terminal word is part of the machine.
Excluding it, changing direction or switching to a synchronous
automaton on pairs changes the problem.

Run from this directory with Python 3.12, assertions enabled.

~~~sh
python3 -I -S machines.py
~~~

[The script](machines.py) compares raw composition of elementary
transducers with the arithmetic construction by traversing all
reachable pairs, including both outgoing transitions and the end
output. It refines partitions of the raw product by output and
successor class, through 8 shortcut or 12 ordinary steps. This is
a check of the construction. The proof allowing arbitrary delays is
in the report. Independently check every positive input below 1024
through 16 steps of each clock against integer iteration.

| Clock and horizon | Reachable product | Refined | Formula |
|---|---:|---:|---:|
| Shortcut 4 | 271 | 135 | 135 |
| Shortcut 8 | 65,791 | 9,995 | 9,995 |
| Ordinary 4 | 47 | 20 | 20 |
| Ordinary 12 | 33,065 | 1,261 | 1,261 |

## Prior work and the two models

* [Klaedtke](https://arxiv.org/abs/cs/0506008), §3, studies automata
  for Presburger formulas on aligned tuples. The graph of one step
  and that of each fixed power are Presburger-definable. A recognizer
  checks a supplied answer. To stream the answer from a single input
  we give the actual carry transitions.
* [Caucal and Rispal, On the Powers of the Collatz Function](https://doi.org/10.1007/978-3-031-81202-6_8)
  give explicit transducers for powers. Their
  [author manuscript](https://www-igm.univ-mlv.fr/~caucal/Accepte.pdf)
  §2, especially pp. 5–7, shows the five-state binary ordinary
  machine and illustrates the difficulty of describing the reverse
  binary products uniformly, including for the shortcut. Read that
  discussion as motivation for their change of representation.
  Their Theorem 1 uses direct base 3 for the shortcut and Theorem 2
  includes direct base 6 for the ordinary clock. See also
  [Synchronizable functions on integers](https://arxiv.org/abs/2205.14018).
  Here we keep reverse binary, allow delayed output and a final
  word, and identify every distinct remaining function. We make no
  claim to the first transducer for Collatz or to bibliographic priority.
* [Esparza, Raskin and Welzel-Mohr](https://arxiv.org/abs/2205.03060)
  consider **length-preserving** transitions and regular initial sets.
  Their Theorem 10 and Corollary 11 in the extended version compute
  regular overapproximations by intersecting inductive invariants.
  The bound counts clauses per invariant at each length, not literals.
  This suggests a separate question. How many clauses are needed to
  rule out a chosen bad pattern at every width? One must explicitly
  track escape from a padded width or specify a wrapping machine.
  Dropping all overflowing transitions can lose a path that later returns.
* [Shallit and Wilson and Stérin](../sequence-existence-literature-2026-12-08/INVERSE_AND_SUFFICIENT_SETS.md#sw92-jeffrey-shallit-and-david-wilson)
  concern inverse languages. Their fixed odd-step budgets allow varying
  numbers of falls. Here we prescribe the total clock and vary the target.

## What to keep

The part before the last clock tick measures collisions in the
[height problem](../../lean/book/Chapter16.html). Adding $2^d$ to
each residue moves it to the $(d+1)$-bit band and translates every
endpoint at fixed $h$ by $3^h$. Thus the counts there are exactly
$D_{d,h}$, with the fall count $d-h$. The expensive part after the
last tick is present even on a single long climb. Next separate
that cost from recognition of a graph, a safety property, or an
unbounded first return. No run of constant improvements is active.

## 2. A minimal list in Lean

[PR #76](https://github.com/vkuncak/collatz/pull/76) opened at
`f2a1f32f663bc5012e5cf9b64ce3dc764e08c352`. From `lean/` run

~~~sh
lake build Collatz.StreamMinimum
lake env lean CheckStream.lean
lake env leanchecker -v Collatz.StreamStep Collatz.StreamRun Collatz.StreamSlope Collatz.StreamUnique Collatz.StreamStates Collatz.StreamList Collatz.StreamCarry Collatz.StreamSize Collatz.StreamMinimum
~~~

All nine modules replayed. [Axiom receipt](../../lean/stream_verification.txt).
The book and reader checks passed with 634 modules, 713 results
and 1,318 register entries. The minimum concerns input-deterministic
machines. A graph recognizer or a nondeterministic transducer calls
for a separate argument.

## 3. A single jump and a regular input family

After the [fixed-clock Lean checkpoint](https://github.com/vkuncak/collatz/commit/3c9edb15e2206340d8f2c1c1da0e99569136a4c2),
we tested the clock change with the most restrictive elementary
source family from S40–S42. [Chapter 65](../../lean/book/Chapter65.html)
uses `(10)^n1010011` in conventional order, with the original index
function. The [proof](../../research_report/landing_transducers.md)
includes the normalized state lower bound even with nondeterministic
transducers. The path argument for nondeterminism is written.

Run `python3 -I -S landing.py` here. This checks 486 first visits,
320 other progression instances, and finds exactly the predicted
length-parity factors through length 64 among the first 12,000
observations. These finite tests are separate from the general proofs.
From `lean/` run

~~~sh
lake build Collatz.StreamCut
lake env lean CheckStreamReturn.lean
lake env leanchecker -v Collatz.StreamLanding Collatz.StreamLength Collatz.StreamObserver Collatz.StreamScales Collatz.StreamCut
~~~

All five modules replayed. The [receipt](../../lean/stream_return_verification.txt)
records the hypotheses. The count of length-parity factors is proved
on paper using irrational rotation. Distinguish this regularity
question from the [fixed-target inverse languages](../sequence-existence-literature-2026-12-08/INVERSE_AND_SUFFICIENT_SETS.md).
The image of the entire sufficient class omitting residue one modulo
three is regular. Its map can nevertheless fail to preserve regularity
on a subfamily.

## Bounded clauses and representation

[Exact intersection and two DFA sizes](../../research_report/regular_invariants.md).
Run `python3 -B -I -S clauses.py` here. It checks 14,896 candidate
unions at widths zero through five, powers one through seven. It
also minimizes the two recognizers for each product through 64 and
tests them on all words through width ten. From `lean/` run

~~~sh
lake build Collatz.StreamInvariant
lake env lean CheckStreamSafety.lean
lake env leanchecker -v Collatz.StreamClause Collatz.StreamAncestors Collatz.StreamInvariant
~~~

The [receipt](../../lean/stream_safety_verification.txt) includes
the exact survivor theorem, threshold and equal-budget law.

## Synchronous graph recognizers

[Exact state counts and exponential rates](../../research_report/paired_transducers.md).
Run `python3 -B -I -S pairs.py` here. States are equations on high
parts. The executable keeps **every** low word in the initial phase,
then minimizes by ordinary partition refinement, independently of
the characterization of equal equations. It compares with the exact
formula through powers 9 and 13 for the shortcut and ordinary clocks,
respectively. It also checks every pair through width seven.
From `lean/` run

~~~sh
lake build Collatz.StreamPairSize
lake env lean CheckStreamPairs.lean
lake env leanchecker -v Collatz.StreamPairs Collatz.StreamExtremes Collatz.StreamIdentify Collatz.StreamWindows Collatz.StreamPairList Collatz.StreamPairCover Collatz.StreamPairSize
~~~

The shortcut [receipt](../../lean/stream_pairs_verification.txt)
includes the full minimization over lists of continuation tests.
The rates use the [fixed count calculation](../inverse-competition-2026-12-13/ENTROPY.md)
and are written.

## Boolean networks

See [the circuit guide](hardware/README.md) for generation, pin
conventions, counts and independent testing. For the lower bound
and the arithmetic of the grouped circuit run from `lean/`

~~~sh
lake build Collatz.StreamClock
lake env lean CheckStreamHardware.lean
lake env leanchecker -v Collatz.StreamCircuit Collatz.StreamGates Collatz.StreamBlocks Collatz.StreamClock
~~~

See [the receipt](../../lean/stream_hardware_verification.txt) and
[complexity proof](../../research_report/sequential_circuits.md).
The AIG and Verilog generation are tested separately.

## Exact abstractions

[Bouajjani, Habermehl and Vojnar, CAV 2004](https://doi.org/10.1007/978-3-540-27813-9_29),
§4.1 and §5, motivate the [calculation](../../research_report/carry_abstractions.md).
Run `python3 -B -I -S abstraction.py`. It tests every partition
and Boolean observation through nine carries, every threshold through
243, every pair of adjacent carries against every threshold through
81, and both transformation sets through 81. From `lean/` run

~~~sh
lake build Collatz.StreamLevels
lake env lean CheckStreamObservations.lean
lake env leanchecker -v Collatz.StreamThreshold Collatz.StreamRotation Collatz.StreamQuotient Collatz.StreamLevels
~~~

See the [receipt](../../lean/stream_observations_verification.txt).
The count of congruences and the transformation monoids are written
deductions, separate from the formal classification theorem.

## A decision about actual heights

[Chapter 70](../../lean/book/Chapter70.html) · [Proof](../../research_report/height_automata.md) ·
[One-bit hardware](hardware/README.md#a-circuit-returning-one-bit)

~~~sh
python3 -B -I -S bands.py
~~~

Check the equivalence of keys and suffix truth tables for **every**
length through 12, threshold and input. Simulate the generated Boolean
circuits on the same inputs. For the no-drop threshold also test a
second, larger lift of every input. Generate layer sizes up to 32
bits, test longer circuits on selected inputs through 128 bits and
count gates on designs through 1,024. From `lean/` run

~~~sh
lake build Collatz.StreamWidth
lake env lean CheckStreamBands.lean
lake env leanchecker -v Collatz.StreamBand Collatz.StreamForce Collatz.StreamPeriod Collatz.StreamBandTest Collatz.StreamDescent Collatz.StreamWidth
cd ../lean-mathlib
lake build CollatzAnalysis.StreamDrop
lake env lean CheckStreamDrop.lean
lake env leanchecker -v CollatzAnalysis.StreamDrop
~~~

The [core](../../lean/stream_bands_verification.txt) uses an explicit
power gap premise for actual descent. The
[Mathlib](../../lean-mathlib/stream_drop_verification.txt) result
has no such premise.

## Building powers by squaring

[Proof and measurements](../../research_report/squaring_circuits.md) ·
[Hardware checks](hardware/README.md#two-implementations-of-squaring)

Keep $n$, the input width of a combinational circuit, separate
from $k$, the number of shortcut steps. For a streaming machine
the input has no prescribed length. Run from `lean/`.

~~~sh
lake build Collatz.StreamSensitive
lake env lean CheckStreamComposition.lean
lake env leanchecker -v Collatz.StreamUnique Collatz.StreamFusion Collatz.StreamBatch Collatz.StreamDelay Collatz.StreamSquaring Collatz.StreamSensitive
~~~

[Proof receipt](../../lean/stream_composition_verification.txt).
The only change to the earlier modules is to expose the width
comparison `Stream.maximal` used again in the composition proof.

## Arithmetic progressions and infinite paths

[Chapter 72](../../lean/book/Chapter72.html) and
[the report](../../research_report/regular_escape.md) separate
one fixed regular cover from families of tests. From `lean/` run

~~~sh
lake build Collatz.StreamFalsePath
lake env lean CheckStreamCoverage.lean
lake env leanchecker -v Collatz.StreamProgression Collatz.StreamPostpone Collatz.StreamCover Collatz.StreamRegular Collatz.StreamMistakes Collatz.StreamEscape Collatz.StreamPadding Collatz.StreamFalsePath
cd ../lean-mathlib
lake build CollatzAnalysis.StreamCoverage
lake env lean CheckStreamCoverage.lean
lake env leanchecker -v CollatzAnalysis.StreamCoverage
~~~

The [core receipt](../../lean/stream_coverage_verification.txt)
covers the escape equivalence and the regular obstruction directly.
The [Mathlib receipt](../../lean-mathlib/stream_coverage_verification.txt)
removes the gap hypothesis from the stronger progression result.
No numerical cutoff or conjecture about orbits is assumed.

## The context-free separator

From `lean/` check [Chapter 73](../../lean/book/Chapter73.html) with

~~~sh
lake build Collatz.StreamSeparation
lake env lean CheckStreamSeparation.lean
lake env leanchecker -v Collatz.StreamSeparator Collatz.StreamGrammar Collatz.StreamPump Collatz.StreamPumpBound Collatz.StreamStack Collatz.StreamSeparation
~~~

The [receipt](../../lean/stream_separation_verification.txt)
covers a grammar in Greibach normal form, the common extension,
and the construction for the converse. The
[report](../../research_report/grammar_escape.md) identifies
the external normal-form theorem and distinguishes existence
of a separator from its verification.

## Peak and settling deadlines

[Chapter 74](../../lean/book/Chapter74.html) gives an elementary
test on two scales for the all-time peak. Run these commands in
`lean/` and then in the separate Mathlib project.

~~~sh
lake build Collatz.StreamSmall
lake env lean CheckStreamSettle.lean
lake env leanchecker -v Collatz.StreamOvershoot Collatz.StreamRestart Collatz.StreamPeakBound Collatz.StreamPeakScale Collatz.StreamBandExit Collatz.StreamSettle Collatz.StreamSmall
cd ../lean-mathlib
lake build CollatzAnalysis.StreamSettle
lake env lean CheckStreamSettle.lean
lake env leanchecker -v CollatzAnalysis.StreamSettle
~~~

The [core receipt](../../lean/stream_settle_verification.txt)
includes an example with 3,334 small inputs by kernel reduction.
The [Mathlib receipt](../../lean-mathlib/stream_settle_verification.txt)
covers the separate implication for repetition with both the time
hypothesis and the external logarithm bound explicit.

## Counting high continuations

[Chapter 75](../../lean/book/Chapter75.html) and the
[report](../../research_report/continuation_counts.md) distinguish
ordinary input bits from the parity of the next shortcut step.

~~~sh
python3 -B -I -S stairs.py
~~~

The program checks the count table against the recursive count
through 32 more bits. It compares all jumps with every parity word
through 13 and tests four affine inputs directly through 8. Larger
sample rows use the decomposition at the minimum. The rows above
128 use only the exact size formula.

From `lean/` run

~~~sh
lake build Collatz.StreamStairs
lake env lean CheckStreamCounts.lean
lake env leanchecker -v Collatz.StreamSurvival Collatz.StreamMass Collatz.StreamProfile Collatz.StreamLevel Collatz.StreamParityState Collatz.StreamStairs
cd ../lean-mathlib
lake build CollatzAnalysis.StreamCounts
lake env lean CheckStreamCounts.lean
lake env leanchecker -v CollatzAnalysis.StreamScores CollatzAnalysis.StreamCuts CollatzAnalysis.StreamCounts
~~~

The [core receipt](../../lean/stream_counts_verification.txt)
covers the recurrence and the exact equivalence on parity words.
The [Mathlib receipt](../../lean-mathlib/stream_counts_verification.txt)
covers the number of distinct answers as the earlier prefix varies.

## One decision through a deadline

[Chapter 76](../../lean/book/Chapter76.html) ·
[Proof and measurements](../../research_report/survival_machines.md) ·
[Four circuits](hardware/README.md)

Run here. The first command checks every binary suffix partition
against exact iteration for deadlines through 16. It also evaluates
the separate state lower bound through 1,024, without enumerating
those automata.

~~~sh
python3 -B -I -S survival.py
g++ -O3 -std=c++20 survival_size.cpp -o /tmp/survival_size
g++ -O3 -std=c++20 survival_direct.cpp -o /tmp/survival_direct
/tmp/survival_size 64 30 verbose >/tmp/normalized.txt
/tmp/survival_direct 64 >/tmp/direct.txt
diff -u /tmp/direct.txt /tmp/normalized.txt
tail -1 /tmp/direct.txt
~~~

Both C++ programs count the actual states with at least one
successful suffix, layer by layer. Use a 64-bit host with several
GiB of available memory for the largest example. Both programs
support $1\le k\le64$. The first uses the normalized coordinate,
merging pairs of sorted banks, then folding and rotating bit sets
at small moduli. The second works with the ordinary carries by
directly computing both successors. The two switches to a dense
representation occur at different depths. The summary line gives
$k,s$, total states including a single sink, largest live layer,
its first depth and minimum register bits with external clock
including rejection. At 64 it is `64 64 2411472709 487802019 37 29`.

We compared the implementations at every layer through $k=40$
and at multiples of four from 44 to 64. Through 40 we also checked
the Python set count and a second run with the dense cutoff set
to zero. Keep the default cutoff for large deadlines.

From `lean/` run

~~~sh
lake build Collatz.StreamHalves
lake env lean CheckStreamApply.lean | diff -u stream_apply_verification.txt -
lake env leanchecker -v Collatz.StreamLastDate Collatz.StreamFlip Collatz.StreamDigits Collatz.StreamDecision Collatz.StreamPrice Collatz.StreamPrices Collatz.StreamCounter Collatz.StreamApply Collatz.StreamTags Collatz.StreamSlots Collatz.StreamStorage Collatz.StreamWires Collatz.StreamNormalize Collatz.StreamHalves
cd ../lean-mathlib
lake build CollatzAnalysis.StreamApply
lake env lean CheckStreamApply.lean | diff -u stream_apply_verification.txt -
lake env leanchecker -v CollatzAnalysis.StreamApply
~~~

The [core](../../lean/stream_apply_verification.txt) covers the
mathematical state classification, counter, register lower bound
and transition formulas. The [Mathlib checks](../../lean-mathlib/stream_apply_verification.txt)
give the corresponding results for actual descent without a
separate power-gap premise. Neither state enumeration is a Lean proof.

## Ranks and times

Run `python3 -I -S time_rank.py` here. The program compares the
signed counter, partner and full rise-conditioned matrix with
actual heights for every depth from 0 through 12 on an aligned
block and a progression of stride 27. It checks the product rule
through 256 at selected horizons and computes the matrix for
every final rise count at 64 using large integer arithmetic.

From `lean/` run

~~~sh
lake build Collatz.StreamCountWords
lake env lean CheckStreamOrder.lean | diff -u stream_order_verification.txt -
lake env leanchecker -v Collatz.StreamSign Collatz.StreamMerge Collatz.StreamExchange Collatz.StreamOrder Collatz.StreamRank Collatz.StreamPartner Collatz.StreamSymmetry Collatz.StreamStride Collatz.StreamMinimumWord Collatz.StreamFactor Collatz.StreamJump Collatz.StreamCountWords
cd ../lean-mathlib
lake build CollatzAnalysis.StreamOrder
lake env lean CheckStreamOrder.lean | diff -u stream_order_verification.txt -
lake env leanchecker -v CollatzAnalysis.StreamOrder
~~~

The [core](../../lean/stream_order_verification.txt) and
[Mathlib](../../lean-mathlib/stream_order_verification.txt) checks
cover the symmetry, peak product and the earlier survivor count
formula. See the [report](../../research_report/time_rank.md)
for the full polynomial formula and its proof on paper.

## Exact time and first visits to 1

Run `python3 -I -S backward.py 64 --check --layers`. The default
horizon is 32. The optional check enumerates the actual sets and
every residual through 32 and compares the final two exact counts
(capped at steps 63 and 64) with a separate inverse tree using a
periodic table for the final twelve levels. To reproduce the first
jumps beyond 27, use 71 in place of 64. This bigger run has several
million nodes. The state counts, least missing values and difference
between padded words and values are in the
[report](../../research_report/backward_languages.md).

From `lean/` run

~~~sh
lake build Collatz.StreamFirstGap
lake env lean CheckStreamBasin.lean | diff -u stream_basin_verification.txt -
lake env leanchecker -v Collatz.StreamBasin Collatz.StreamPadded Collatz.StreamLanguages Collatz.StreamPreimage Collatz.StreamTrim Collatz.StreamFirstGap
~~~

## Exponential state lower bound

The [proof](../../research_report/backward_states.md) is independent of
the state enumeration. It applies to deterministic and nondeterministic
readers with either digit order. The transfer from the pruned tree is
also verified. The asymptotic estimates use external published counts.

From `lean/` run

~~~sh
lake build Collatz.StreamExponential
lake env lean CheckStreamExponential.lean | diff -u stream_exponential_verification.txt -
lake env leanchecker -v Collatz.StreamColumns Collatz.StreamBasinWidth Collatz.StreamBranches Collatz.StreamIsolation Collatz.StreamCross Collatz.StreamCoverCut Collatz.StreamNFA Collatz.StreamExponential
~~~

## Regularity of the union

[Chapter 80](../../lean/book/Chapter80.html) and the
[proof](../../research_report/regular_limit.md) include the
binary and ternary case of Cobham's theorem. The hypothesis
that the union is regular is still open.

From `lean/` run

~~~sh
lake build Collatz.StreamRigidity
lake env lean CheckStreamRigidity.lean | diff -u stream_rigidity_verification.txt -
lake env leanchecker -v Collatz.StreamKernels Collatz.StreamNearPowers Collatz.StreamColors Collatz.StreamRecurrent Collatz.StreamLocalPeriod Collatz.StreamCobham Collatz.StreamBreakPeriod Collatz.StreamConstant Collatz.StreamRigidity
~~~

## Fixing the low bits

For the [two orders of limits](../../research_report/fixed_cut.md)
in [Chapter 81](../../lean/book/Chapter81.html) run this in the
current directory.

~~~sh
python3 fixed_cut.py
~~~

This compares the canonical graphs with arithmetic columns at
each depth through 16, for dates from one after the cut through
64. The table on four low bits is checked against direct walks
with at most eight high bits. The large table entries are empirical.

From `lean/` run

~~~sh
lake build Collatz.StreamCutSize
lake env lean CheckStreamCutSize.lean | diff -u stream_cut_size_verification.txt -
lake env leanchecker -v Collatz.StreamPlateau Collatz.StreamWindowLimit Collatz.StreamSmallTables Collatz.StreamTargetPower Collatz.StreamDistinguish Collatz.StreamFullCut Collatz.StreamCutSize
~~~

## The parity of a visit

[Chapter 82](../../lean/book/Chapter82.html) classifies
[arbitrary observation dates](../../research_report/arrival_phase.md).
The formal proof includes both phases, their disjointness
and the extension to any fixed block length.

From `lean/` run

~~~sh
lake build Collatz.StreamPhaseRows
lake env lean CheckStreamPhaseRows.lean | diff -u stream_phase_verification.txt -
lake env leanchecker -v Collatz.StreamFixedSteps Collatz.StreamStridePeriod Collatz.StreamDoubleQuestion Collatz.StreamStrideConstant Collatz.StreamStrideRigidity Collatz.StreamPhase Collatz.StreamFiniteChange Collatz.StreamDates Collatz.StreamPhaseRows
~~~

## First visits on selected dates

[Chapter 83](../../lean/book/Chapter83.html) and
[the first-visit theorem](../../research_report/first_dates.md)
allow any set of dates, including noncomputable ones.

From `lean/` run

~~~sh
lake build Collatz.StreamSquareDates
lake env lean CheckStreamSquareDates.lean | diff -u stream_first_dates_verification.txt -
lake env leanchecker -v Collatz.StreamTailStep Collatz.StreamAffineTest Collatz.StreamTailPeriod Collatz.StreamTailRigid Collatz.StreamFirstVisit Collatz.StreamFirstSchedule Collatz.StreamFirstClass Collatz.StreamSquareDates
~~~

## OBDDs and images of the remaining heights

The [report](../../research_report/decision_diagrams.md) separates
ordinary bit orders, parities as inputs and symbolic propagation
of heights. The following run reproduces the order table from
this directory. It also tests the image algorithm against actual
sets after each step for small bands. Timing in the last field
is only a local measurement.

~~~sh
g++ -std=c++20 -O3 -Wall -Wextra decision/orders.cpp -o /tmp/orders
/tmp/orders 8 12 14 16 20 24 26 | diff -u decision/orders.txt -
python3 -I -S decision/images.py 4 8 12 16 --credit 0 4 8 --test
python3 -I -S decision/images.py 18 20 22 --credit 0 4 8
~~~

The fields in the tuples are width, credit, first empty time,
preparation size, peak pending OBDD, its last peak time, maximum
and sum of pre-compaction graph lengths during updates, the
pair (heights, OBDD nodes) at the width, and seconds.
The 64-bit number uses the two earlier `survival` counts above
minus one sink and 24 all-accepting layers. The C++ and Python
runs are independent of the [core replay](../../lean/stream_obdd_verification.txt).

From `lean/` run

~~~sh
lake build Collatz.StreamOrders
lake env lean CheckStreamOrders.lean | diff -u stream_obdd_verification.txt -
lake env leanchecker -v Collatz.StreamNode Collatz.StreamRobdd Collatz.StreamImages Collatz.StreamOrders
~~~

## Diagrams on parity words

[Chapter 85](../../lean/book/Chapter85.html) gives the proof
for the Boolean function, the memory bound and the size formula
with no rival rises. For the [larger computations](../../research_report/parity_diagrams.md)
compare the reduced diagram with a forward dynamic program using
exact multipliers, with assertions enabled. At width 18 the first
program also checks the answers for each integer separately.
Timings from the diagram generator are omitted in the receipt.

~~~sh
g++ -std=c++20 -O3 -Wall -Wextra decision/parity_obdd.cpp -o /tmp/parity
g++ -std=c++20 -O3 -Wall -Wextra decision/parity_dp.cpp -o /tmp/prefixes
for k in 18 64; do /tmp/parity "$k" {0..12}; done | cut -d' ' -f1-6 | diff -u decision/parity.txt -
for k in 18 64; do /tmp/prefixes "$k" {0..12}; done > /tmp/parity-prefixes
grep -E '^(18|64) ' decision/parity.txt | cut -d' ' -f1-3 | diff -u /tmp/parity-prefixes -
~~~

Both use GCC with 128-bit integers. Brace expansion in the
commands uses Bash. See the [kernel receipt](../../lean/stream_parity_obdd_verification.txt).

From `lean/` run

~~~sh
lake build Collatz.StreamParityCount
lake env lean CheckStreamParityCount.lean | diff -u stream_parity_obdd_verification.txt -
lake env leanchecker -v Collatz.StreamTrit Collatz.StreamSieve Collatz.StreamParityBox Collatz.StreamParityNodes Collatz.StreamParityLimits Collatz.StreamParityCount
~~~

## Both clocks and arbitrary high parts

See [Chapter 86](../../lean/book/Chapter86.html) and
[the report](../../research_report/isolated_starts.md).
From this directory run

~~~sh
python3 -B decision/all_tails.py | diff -u decision/all_tails.txt -
~~~

The last column uses actual meetings on five small bands.
Larger cases use the earlier winning-word enumeration.

From `lean/` run

~~~sh
lake build Collatz.StreamSoloSize
lake env lean CheckStreamSoloSize.lean | diff -u stream_solo_verification.txt -
lake env leanchecker -v Collatz.StreamSolo Collatz.StreamUniversal Collatz.StreamSoloClock Collatz.StreamSoloGrowth Collatz.StreamSoloSize
~~~

From `lean-mathlib/` run

~~~sh
lake build CollatzAnalysis.StreamSoloLimit
lake env lean CheckStreamSolo.lean | diff -u stream_solo_verification.txt -
lake env leanchecker -v CollatzAnalysis.StreamAllTails CollatzAnalysis.StreamLinearTails CollatzAnalysis.StreamOdds CollatzAnalysis.StreamEntropy CollatzAnalysis.StreamSoloBlock CollatzAnalysis.StreamBlockRate CollatzAnalysis.StreamSoloStride CollatzAnalysis.StreamSoloLimit
~~~

## Parity diagrams on partial periods

[Chapter 87](../../lean/book/Chapter87.html) uses
[a circular window](../../research_report/window_diagrams.md).
Reproduce the rows from this directory using GCC with 128-bit
integers. Arguments are pairs of width and date.

~~~sh
g++ -std=c++20 -Wall -Wextra -O3 decision/windows.cpp -o /tmp/windows
/tmp/windows 8 8 8 9 8 12 8 16 8 32 12 12 12 13 12 18 12 24 14 14 14 15 14 21 14 28 16 16 16 17 16 24 16 32 20 20 20 21 20 30 20 40 24 24 24 25 24 36 26 26 26 27 26 39 28 29 30 31 32 32 32 33 32 34 32 35 32 36 32 37 32 38 32 39 32 40 32 41 32 42 36 37 40 40 40 41 40 42 42 43 | diff -u decision/windows.txt -
~~~

The first graph hides the last variables, the second retains
them. Columns give the number of displayed variables, full
period passing words, actual accepted count, sum of the
per-group limits, sectors computed, dictionary hits, distinct
internal nodes, and maximum internal layer. Each run compares
membership with exact iteration, on the whole displayed cube
through 18 inputs or a sample of 262,144 for larger instances.
The 27 common rows with `orders.txt` also agree for both the
count and the parity node column.

From `lean/` run

~~~sh
lake build Collatz.StreamOffsets
lake env lean CheckStreamOffsets.lean | diff -u stream_windows_verification.txt -
lake env leanchecker -v Collatz.StreamEvents Collatz.StreamSectors Collatz.StreamRectangle Collatz.StreamRowCount Collatz.StreamCauchy Collatz.StreamLayer Collatz.StreamProjection Collatz.StreamOffsets
~~~

## A program for positive lifts

Check `StreamInspect` for the common search and `StreamCompile` for the compiler. The example returns `some (10,1007)`. The proof of `Credit.six_first` refers to a calculation on two small inverse trees.

From `lean/` run

~~~sh
lake build Collatz.StreamCompile
lake env lean CheckStreamCompile.lean | diff -u stream_credit_verification.txt -
lake env leanchecker -v Collatz.StreamAllowance Collatz.StreamTritCredit Collatz.StreamCreditGap Collatz.StreamTicket Collatz.StreamIssue Collatz.StreamNoTicket Collatz.StreamCreditTest Collatz.StreamSix Collatz.StreamInspect Collatz.StreamCompile
~~~

From `lean-mathlib/` run

~~~sh
lake build CollatzAnalysis.StreamCreditExact
lake env lean CheckStreamCredit.lean | diff -u stream_credit_verification.txt -
lake env leanchecker -v CollatzAnalysis.StreamCreditExact
~~~

## Replacing a winner and counting the survivors

The core counts changes of clocks and digits along an improvement. Mathlib transfers the weights and compares full periods. See `Extra.ledger`, `fixed_share`, `real_rate` and `fair_tail`.

From `lean/` run

~~~sh
lake build Collatz.StreamLastRise
lake env lean CheckStreamLastRise.lean | diff -u stream_credit_rate_verification.txt -
lake env leanchecker -v Collatz.StreamBudgetChoice Collatz.StreamResizing Collatz.StreamDigitsBudget Collatz.StreamCreditRate Collatz.StreamLastRise
~~~

From `lean-mathlib/` run

~~~sh
lake build CollatzAnalysis.StreamCountTail
lake env lean CheckStreamVisitPeriod.lean | diff -u stream_credit_rate_verification.txt -
lake env leanchecker -v CollatzAnalysis.StreamQuota CollatzAnalysis.StreamQuotaStep CollatzAnalysis.StreamPayments CollatzAnalysis.StreamPaymentBound CollatzAnalysis.StreamBudgetBand CollatzAnalysis.StreamBandOdds CollatzAnalysis.StreamWeightedCount CollatzAnalysis.StreamVisitPeriod CollatzAnalysis.StreamAllowanceStep CollatzAnalysis.StreamAllowanceTail CollatzAnalysis.StreamCountTail
~~~

## Incoming edges and first removals

[Chapter 90](../../lean/book/Chapter90.html) indexes winning visits by the low ternary digits of the target. The [tree report](../../research_report/record_tree.md) distinguishes ordinary records from actual smaller visitors. In core Lean check lookup, the possible gaps between records and the earlier multiplier. In Mathlib check the count by incoming edges.

From `lean/` run

~~~sh
lake build Collatz.StreamRecordCount
lake env lean CheckStreamRecordCount.lean | diff -u stream_records_verification.txt -
lake env leanchecker -v Collatz.StreamCalendar Collatz.StreamOccupancy Collatz.StreamNewDigit Collatz.StreamExtraFalls Collatz.StreamTritVisit Collatz.StreamTritLookup Collatz.StreamPredecessor Collatz.StreamRecordGap Collatz.StreamNotice Collatz.StreamEdgeProfile Collatz.StreamRecordCount
~~~

From `lean-mathlib/` run

~~~sh
lake build CollatzAnalysis.StreamEdges
lake env lean CheckStreamEdges.lean | diff -u stream_records_verification.txt -
lake env leanchecker -v CollatzAnalysis.StreamEdges
~~~

From this directory check the one-pass count against direct searches and the stored table.

~~~sh
python3 -I -S -B decision/edges.py | diff -u decision/edges.txt -
~~~

The [closing assessment](../../research_report/binary_review.md) compares the six lines of work, states the main open question for short intervals, and lists connections to earlier chapters. The reductions for counters with bounded updates are written arguments [NoLean].
