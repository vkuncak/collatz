# Research continuation checkpoint

## Standing priorities for every continuation

Understanding the maps, their iterates and their bounds is a research
goal in its own right. In particular, study how the maximum value
reached depends on iteration depth, and how much time a high value
requires. Continue investigating universal convergence as a separate
goal. Keep the starting set, the clock and the witnesses explicit.

**Two-hour pause.** When successive improvements to the same constant
reach two hours, pause before going further. The sequence spans
commits, PRs and sessions. Read the [report and supplements](research_report/README.md)
across all findings, reassess the research priorities, and record the
comparison and decision here. If a handoff interrupts such a sequence,
pass on the accumulated time. See [the project instructions](AGENTS.md#research-goals-and-the-two-hour-rule).

## 16 December 2026 · Closing review of PR #76

Start with the [closing assessment](research_report/binary_review.md)
for the contributions of Chapters 64–90, their limits and the
next questions. The [guide](guide/binary_transducers.md) and
[checks](research_directions/binary-transducers-2026-12-16/README.md)
give the mathematical and reproducibility details. This review
ends the research on this branch. After merge, verify the merge
tree before starting any further work on a fresh branch.

The [reviewed HTML and Lean](https://github.com/vkuncak/collatz/commit/1de4a35faf68f13c4f46c00c4d89c65528ca32bb)
are authoritative. The 1172-page PDF fallback links to that revision.
It includes Chapter 90 on pages 551–555. The print check compares
all 1121 bookmark labels and their nesting with the source.
All 27 core and 10 Mathlib verification records reproduced exactly.
The 192 core and 29 Mathlib proof modules changed here passed
kernel replay in batches.

The sole research branch `research/binary-transducers-2026-12-16`
starts at main `7251623a8a2281197fccdfa8d8f6a86c2c6f9dd7`, the merge
of [#75](https://github.com/vkuncak/collatz/pull/75). The tree matches
the reviewed head `73aa036baad212a964ff82ed0d334c853911ed7e`.
The lead owns the mathematics, experiments, proofs and book.
No imports. See the [registry](research_directions/BRANCHES.md).

[PR #76](https://github.com/vkuncak/collatz/pull/76) opened at
`f2a1f32f663bc5012e5cf9b64ce3dc764e08c352`.
[Chapter 64](lean/book/Chapter64.html) verifies the count via
`Stream.exact_size`. The lower bound even lets a competitor
choose its output delay independently at every prefix.

[First result](research_report/binary_transducers.md) and
[checks](research_directions/binary-transducers-2026-12-16/README.md).
For both clocks, the exponential cost in the minimal reverse-binary
machine comes from the final multiplication. The other states are
counted by Chapter 16. Preserve the output convention in comparisons.
[Chapter 65](lean/book/Chapter65.html) and the
[first-return proof](research_report/landing_transducers.md)
show that even on $83\bmod128$ a single step of $F$ is beyond
finite transducers on ordinary integer digits. This concerns $F$ itself,
not the further accelerated map on retained indices. The rise-capped
and time-capped versions both have exponential state cost.

[Chapter 66](lean/book/Chapter66.html) applies the suggested regular
model checking paper to the exact graph on padded words. For starts
prime to three and unsafe multiples of three the strongest bounded
invariant depends just on the product of the step and clause budgets.
The [report](research_report/regular_invariants.md) gives both minimal
automata. Keep the fixed binary width separate from the exact orbit.

[Chapter 67](lean/book/Chapter67.html) gives the exact minimum list
of tests on pairs for the shortcut graph. The [report](research_report/paired_transducers.md)
also addresses the ordinary clock. The fixed-count entropy theorem
sets the growth rates of the checkers and of the transient states of
the computers. The concentration concerns states, not typical orbits.
[Chapter 68](lean/book/Chapter68.html) separates Boolean gates from
state count. The [circuit proof](research_report/sequential_circuits.md)
and [generator](research_directions/binary-transducers-2026-12-16/hardware/README.md)
give near-optimal storage, linear shared logic and logarithmic depth.
The gate lower bound assumes one code per state. It applies even to
arbitrary Boolean gates of one output. The gate net is tested, while
Lean proves the lower bound and grouped arithmetic.
[Chapter 69](lean/book/Chapter69.html) and the
[abstraction report](research_report/carry_abstractions.md)
use Bouajjani, Habermehl and Vojnar. For a fixed carry multiplier
all exact transition congruences are indexed by subsets of the
ternary levels of the changes. Prescribing the input and prescribing
the output give very different actions.
[Chapter 70](lean/book/Chapter70.html) applies exact abstraction to
[height and descent](research_report/height_automata.md). For every
start at least $2^k$ only its low $k$ bits matter to the descent
test at time $k$, even after earlier drops. Power separation supplied
by Mathlib removes the core premise. The state cost follows from
the fixed-count height theorem, the arithmetic from a shrinking
number of relevant carry bits.
[Chapter 71](lean/book/Chapter71.html) compares
[squaring on three measures](research_report/squaring_circuits.md).
We can fuse two prefix states without enumerating their product.
Distinguish a hierarchy of definitions, shared gates on the stream
and the circuit receiving a parameterized width all at once.
The latter has a quasi-linear size upper bound via fast multiplication.
All $k$ low wires can matter even for the Boolean height question.
[Chapter 72](lean/book/Chapter72.html) and
[the escape report](research_report/regular_escape.md) give an
exact test for a uniform drop on progression tails. If a single
positive integer survives after arbitrarily many padded zeros,
it escapes. Conversely every escaping orbit has such a suffix.
Every finite automaton covering all surviving words accepts
every continuation after enough low ones, including all the
prefixes of explicit paths to one. Keep cycles separate.
[Chapter 73](lean/book/Chapter73.html) and the
[grammar theorem](research_report/grammar_escape.md) characterize
context-free separators. A fixed multiple of bit length must
suffice for first coefficient contraction. One counter would then
suffice. Lean proves the normal-form case including zero extension.
The time bound remains open.
[Chapter 74](lean/book/Chapter74.html) and the
[recursive peak test](research_report/recursive_peaks.md) use
only the small overshoot above a band at first contraction.
Under a linear coefficient deadline the all-time peak occurs
strictly before that deadline on sufficiently large bands.
No power gap is assumed there. Polynomial time to a repeated
state uses the extra external premise `RhinTwo`.
[Chapter 75](lean/book/Chapter75.html) and the
[count theorem](research_report/continuation_counts.md)
give the minimal state for future parities. One count determines
the entire test and there are quadratically many different counts
at a given horizon across all earlier lengths.
[Chapter 76](lean/book/Chapter76.html) and the
[through-deadline test](research_report/survival_machines.md)
show exactly what has to be kept on ordinary input bits.
Two integer increments suffice on supplied parities. For ordinary
digits a first drop through step 64 needs at least 23 bits by
the kernel proof and exactly 29 by two state enumerations,
allowing a free clock. Normalizing each carry by its odd multiplier
makes the two successors roundings followed by a cyclic shift.
[Chapter 77](lean/book/Chapter77.html) and the
[time and rank theorem](research_report/time_rank.md)
show how to pair actual trajectories marked at one time.
Rank becomes time, time becomes rank and the final rise count
is unchanged. An optimal signed counter for the full horizon
orders the heights with ties decided in favor of the earlier time.
The product for each jump in Chapter 75 is now proved.
[Chapter 78](lean/book/Chapter78.html) and the
[backward languages](research_report/backward_languages.md)
distinguish exact time from a cumulative visit. Allow arbitrary
leading zeros. The previous graph is the 0 child of the new root.
At 64 steps 861,962 states represent the cumulative set. The first
gap is still 27, verified through 69. Keep the issue of the limit
separate from the complexity at individual dates.
[Chapter 79](lean/book/Chapter79.html) and the
[lower bound](research_report/backward_states.md)
turn all the unit ancestors at step $r$ into an identity submatrix
at any deadline of at least $9r$, at a suitable split.
Every unit restriction modulo $3^h$ occurs at each binary depth
from $4h$ onwards. Even nondeterministic readers need
exponentially many states for each finite-time question.
[Chapter 80](lean/book/Chapter80.html) and the
[regularity argument](research_report/regular_limit.md) show that
the union is regular iff Collatz holds. Any invariant regular
question is constant on positives. The key input is the restriction
to 1 modulo 3, for which both kernels are inside the binary kernel.
The needed case of Cobham's theorem is proved in core Lean.
[Chapter 81](lean/book/Chapter81.html) compares the
[two orders of limits](research_report/fixed_cut.md).
At fixed low depth $d$, arbitrarily large finite tables with at
most $d$ distinct rows would imply Collatz. With unrestricted
high parts first, all late dates recover the forward columns
even for the cumulative question. [Chapter 82](lean/book/Chapter82.html) proves
[nonregularity of each phase](research_report/arrival_phase.md)
and rigidity for every block length. Arbitrary observation dates
are classified. [Chapter 83](lean/book/Chapter83.html) classifies
[first visits](research_report/first_dates.md) using rigidity
outside a finite set. A first visit to a unit target at a date
in $A$ is nonregular whenever both $A$ and its complement are
infinite. [Chapter 84](lean/book/Chapter84.html) and the
[order experiments](research_report/decision_diagrams.md)
start the decision diagram investigation. Low-first survival
needs a test at every undecided node. We proved the separate
iteration on sets of unresolved heights, which safely merges
orbits. [Chapter 85](lean/book/Chapter85.html) and the
[parity construction](research_report/parity_diagrams.md)
give 501 tests on chronological parities at 64 steps.
Twelve rival rises leave 15,107,022,683,661,712 candidates
in 385,190 nodes. Two separate algorithms agree.
[Chapter 86](lean/book/Chapter86.html) combines late losses
and the power gap. Even testing all smaller starts at both
clocks (time OR odd count) and merging equal heights leaves
the full exponent of simple no-drop for n+o(n) dates per
block of 2^n high starts. See [isolation](research_report/isolated_starts.md)
for common residues, height and odd strides. Lean with
Mathlib proves the limit. A credit for arbitrary early
visitors can exceed both budgets and is a separate question.

[Chapter 87](lean/book/Chapter87.html) proves the
[parity diagram layer bound](research_report/window_diagrams.md),
including projection to k inputs. The interval cache
constructs it in time polynomial in t times the square root
of the number of passing words before the address restriction.
It can take much more work than the reduced diagram size.
[Chapter 88](lean/book/Chapter88.html) compiles a query
on an inverse tree to [one progression instruction](research_report/credit_programs.md)
for smaller visitors with extra time. Both successful and
failed searches have uniform meaning on positive lifts.
[Chapter 89](lean/book/Chapter89.html) proves a positive
[biased share and uniform count exponent](research_report/credit_density.md)
for all extra allowances on full periods. It bounds
the mass that can be removed by any further increase.
The sharper fair-bit natural density order follows from
Weaver 178. Keep the biased comparison separate.
[Chapter 90](lean/book/Chapter90.html) indexes winners by
the low ternary digits of their target. The [tree report](research_report/record_tree.md)
gives the affine formula at an occupied node, the possible time
and rise gaps, and the identity counting removals by incoming
edges. The parent gives the previous multiplier of Chapter 21.
The separate bounded-counter reductions for inverse and meeting
languages are written arguments [NoLean].

**Open question.** For $X$ in $[2^n,2^{n+1})$, $d=n+m$ and
$m+c=o(n)$, do $2^{(\eta+o(1))n}$ starts have no smaller
positive visitor to $T^d(X)$ by $d+c$, where $\eta=H_2(\log_3 2)$?
Try fixed positive $c$ first. Start Chapter 89 on a shorter
prefix with room for the trits. Use the gaps in Chapter 90,
align the first loss as in Chapter 19, then try to handle all
the unused bits as in Chapter 86. The move from a complete
period to actual starts and the change of clock both need proofs.
See the [closing assessment](research_report/binary_review.md)
for the four steps and separate leads on peaks, interval
verification and inverse reachability. No sequence of constant
refinements is active.

Deferred questions include other targets (compare Bell and
Lagarias, Theorem 1.2), a single progression using §82 of the
report, the odd clock, the time and rank boundary counts 40
and 41 and streaming the order from nearby heights.

## 15 December 2026 · Closing review of PR #75

[PR #75](https://github.com/vkuncak/collatz/pull/75) on
`research/inverse-error-2026-12-15` targets `main` at
`f3d8995a464222764714f3f74123f040a14944d9`. The tree
matches our base, the reviewed head of #74 at
`6a43562db18058f755ddbf1967f30b4426d0d2d8`.
The lead owns the proofs and publication. There were
no other imports. See the [branch registry](research_directions/BRANCHES.md).
The [reviewed HTML and Lean](https://github.com/vkuncak/collatz/commit/ccdc51c9439274078afb11ee8f5d953a2a0ea459)
are authoritative. The print edition uses these same sources.

[Chapter 1A](lean/book/Chapter01A.html) is optional. Keeping
$k$ bits after exact division gives the same step as wrapping
the numerator at $k+1$ bits. The starting domains differ.
The [comparison with exact arithmetic](research_report/machine_words.md)
uses $M(n,i)$ for the first possible overflow and gives a
criterion for arbitrarily large exact gains with bit $k$
missing. The starting integer can depend on the requested
gain. The reduced map modulo $2^{12}$ cycles from 703
without ever visiting 20 modulo 27. Keep the exact
arithmetic assumption in Chapter 2. The 64-bit termination
question remains open.
[Checks and reading paths](research_directions/inverse-error-2026-12-15/README.md#43-edition-for-review).

**Use a fresh PR for subsequent work.** Keep the primary
questions about exact trajectories visible. Can a few
first-drop dates certify whole families of peaks? When
does the [inverse estimate](research_report/exact_inverse.md)
become accurate on the same trajectory that sets a record?
Record the start and the clock, including the time cost
whenever a segment is compressed.

For a separate machine follow-up, test whether a 64-bit
cycle with overflow must use every bit below position 63.
Combine the [smaller machine test](research_report/twelve.md)
with a search on leading bits that preserves every possible
cycle. Distinguish a wrapping cycle, a cycle already present
in exact arithmetic and a computation covering only bounded
periods. Keep the earlier high-path constant work paused.
No new sequence of constant refinements is in progress.

## 15 December 2026 · A common word test

[Chapter 63](lean/book/Chapter63.html) and the
[proofs](research_report/twelve.md) give a necessary
and sufficient condition for unbounded ordinary gains
with a fixed list of zero bits. An expanding word must
return at all the requested widths. Only cycles of the
smallest machine need be tested. A pair twelve apart
forces the seven-step cycle. For $n\ge2$ missing bits
the least possible top position is $\lfloor25n/2\rfloor$.

[Checks and assessment](research_directions/inverse-error-2026-12-15/README.md#42-common-words).
Study actual width pairs at low memory cost. Preserve
the distinction between pairs and the single remaining
bit 63. The high-path constant work remains paused.

## 15 December 2026 · The five missing positions

[Chapter 62](lean/book/Chapter62.html) and the
[proofs](research_report/five.md) settle the question
on the low 64 positions for very large exact gains.
Any 64-bit wrapping cycle has to show 60 usable bits.
A missing bit projects a lap to a smaller width
without shortening its period or losing all overflows.

[Checks and assessment](research_directions/inverse-error-2026-12-15/README.md#41-five-missing-positions).
Look at the first possible gap, twelve. Determine
whether the seven-step family is forced at equality.
This would explain why the same positions appear
in several different problems. The high-path
constant refinements remain paused.

## 15 December 2026 · Widths for a fixed word

[Chapter 61](lean/book/Chapter61.html) and the
[proofs](research_report/widths.md) give a test
by rotations and an eventual period. Six odd
inputs then an even one work at widths congruent
to 1 or 13 modulo 25, starting at 13. There is
a corresponding exact growth family with five
specific zero positions below 64.

[Checks and assessment](research_directions/inverse-error-2026-12-15/README.md#40-widths-of-a-given-word).
Try to classify simultaneous absences under large
gain using the smallest position and the spacing
bound. This concerns exact growth, not an exhaustive
64-bit computation. Tuning of high-path constants
remains paused.

## 15 December 2026 · Two missing bits

[Chapter 60](lean/book/Chapter60.html) and the
[proofs](research_report/two_missing.md) give a
sharp separation threshold of twelve for two
missing bits to permit unbounded growth. The
[calculation](research_directions/inverse-error-2026-12-15/README.md#39-two-missing-bits)
also forces eleven positions before 64-bit overflow.

Study the periodic point of the seven-step word
and classify its widths. Look for a general
criterion for expanding words. Keep the question
of all 64-bit starts separate. Tuning higher
thresholds on the main height problem remains
paused.

## 15 December 2026 · Fourteen values

[Chapter 59](lean/book/Chapter59.html) proves a
[leading-digit theorem](research_report/top_bits.md)
on exact trajectories of unrestricted size. Every
fourteen values cover the top twelve positions of
their maximum. The [check](research_directions/inverse-error-2026-12-15/README.md#38-fourteen-values)
uses a graph of possible high digits, without trying
to recover the low bits. Both constants are sharp.

Return to the machine question. Watch two missing
digits in exact arithmetic. Keep the upper remainder
in the graph and determine when every intervening
bit must clear. Investigate any exceptional paths,
including the family of seven-step cycles. Tuning of
the high-path estimates remains paused.

## 15 December 2026 · Exact height and a missing bit

[Chapter 58](lean/book/Chapter58.html) and the
[comparison with prior work](research_report/missing_height.md)
answer the question from the preceding checkpoint.
Unbounded relative gains with bit $b$ clear are
equivalent to an overflowing cycle at width $b+1$.
A first drop or a set bit by a common deadline for
all exact starts above 1 is equivalent to unsigned
termination. The [checks](research_directions/inverse-error-2026-12-15/README.md#37-height-and-first-drops)
separate the analytic input from the arithmetic.
There is still no decision here at 64 bits.

Use the actual seven-step family to study the dependence
on width. Which **other** bits disappear simultaneously
from the same growing exact trajectories? Look for a
general test using the 2-adic periodic point of a
fixed parity word. The numerical refinements on the
main exact-height question remain paused.

## 15 December 2026 · Two columns of an exact trajectory

The [exact criterion](research_report/machine_criterion.md)
and [Chapter 57](lean/book/Chapter57.html) prove equality
of the best score bounds on both sides. All unsigned words
terminate at width $b+1$ iff $5h-3t$ is uniformly bounded
on exact paths missing bit $b$. The [proof record](research_directions/inverse-error-2026-12-15/README.md#36-two-bit-counts)
separates the general statement from the two compiled
applications. This leaves the 64-bit question open.

Next compare actual gains, using the all-width sign result.
Aim to distinguish a genuinely wrapping cycle from an
exact cycle in the lower half. Test the generalization on
the explicit seven-step family. Keep constant tuning paused.

## 15 December 2026 · An exact record from an unsigned search

[Checkpoint 35](research_directions/inverse-error-2026-12-15/README.md#35-the-upper-interval)
settles the two high-interval deadlines from checkpoint 34
in Lean. The [guide](guide/high_band.md) and
[report](research_report/high_band.md) distinguish the
unsigned state, the exact integer and its low 64 bits.
The last interpretation gives a sharp theorem for every
positive integer. Exactly one class modulo $2^{158}$ has
95 successive values with bits 63 through 61 in 001, 010,
011. The maximum for full values in the same band is 82.
The least-failure restriction still leaves many candidates.
Do not claim termination at 64 bits or a longer ordinary
convergence prefix from these results.

The machine remains an optional detour. Prefer a general
transfer or a width-independent explanation of what makes
the search small over moving the lower edge or checking
more periods. Return to the exact height and time questions
when this no longer gives structural information. The earlier
high-path constant chase remains paused. No new constant
sequence is running.

## 15 December 2026 · Inverse paths in a binary sieve

[Chapter 56](lean/book/Chapter56.html) and the
[report](research_report/inverse_sieve.md) prove the
inverse table, the restriction at a cut and a necessary
condition on the least nonterminating 64-bit input.
The timing comparison, including table construction,
is in [checkpoint 34](research_directions/inverse-error-2026-12-15/README.md#34-many-paths-to-a-single-state).
No further tuning of the comparison is planned.

Next investigate the high interval $[2^{61},2^{63})$
for the unsigned 64-bit loop. A preliminary C++ split
at each overflow found a first drop by 87 and exit from
the entire interval by 95. Verify independently before
using these numbers. See whether the proof can use
a short native check. Record the distinction between
a high exit and actual program termination. This is
separate from the paused exact high-path constants.

## 15 December 2026 · Every column

[Chapter 55](lean/book/Chapter55.html) and the
[proof](research_report/global_residue.md) cover
arbitrary simple paths before 1. The ratio to the parity
prediction stays below $e$. Now every column up to the
leading bit of the maximum is set by at least one exact
value through step $n\ge x>0$. See [checkpoint 33](research_directions/inverse-error-2026-12-15/README.md#33-every-column).
The width restriction on the sign test is gone. The
64-bit termination question remains open here.

Return to inverse competition for the exact interval
algorithm. Compare cost including initialization as
well as the survivor count. For the machine look for
a constraint on long wrapping cycles. Numerical tuning
of the high-path floors remains paused.

## 15 December 2026 · One loss per overflow

[The count theorem](research_report/overflow_count.md)
uses the previous error bound for widths at least 63.
The [exact application](guide/bit_readings.md#combining-the-columns)
is a gap-free bitwise OR above position 61. Next try
to remove the high floor completely for simple paths
before their first visit to 1. See [checkpoint 32](research_directions/inverse-error-2026-12-15/README.md#32-each-overflow).
This asks a different question from improving a floor.
Keep the numerical tuning paused.

## 15 December 2026 · A whole path between wraps

[Chapter 54](lean/book/Chapter54.html) and the
[score proof](research_report/score_paths.md) give a
correction below $e$ on every simple exact segment with
inputs at least $2^{32}$. This is independent of length
and maximum. The other two rows give record results for
$k\ge64$ and $k\ge96$. Next use the first row on the
exact pieces between wraps for any width at least 64,
then revisit the digit argument. Keep the [initial
interval agenda](#15-december-2026--finding-the-survivors)
distinct. The choice of test depth and floors took less
than 20 minutes. Further refinement of the numerical
constants is paused.

## 15 December 2026 · One column and the whole trajectory

[The exact bit theorem](research_report/bit_readings.md)
now uses the 64-bit sign result. Any exact start at least
$2^{63}$ shows bit 63 eventually. A period in just one
column detects an actual repeat. See [checkpoint 30](research_directions/inverse-error-2026-12-15/README.md#30-reading-a-single-bit).
Next ask whether the reciprocal sum can be bounded on
any simple high exact arc independently of its length
and maximum, then apply this to the stretches between
wraps. No sequence of constant refinements is active.

## 15 December 2026 · Sign of the 64-bit parity multiplier

[The sign proof](research_report/wrap_multiplier.md)
applies to a cycle of any period at width 64. A wrapped
lap must have multiplier above one. The proof uses a
packing argument and two rotations, with the one earlier
exact height check. Apply this to bit 63 on a fixed
exact trajectory next. [The separate agenda](#15-december-2026--finding-the-survivors)
for initial intervals remains in place. No constant
refinement is active.

## 15 December 2026 · Bit 31 on exact trajectories

[Chapter 52](lean/book/Chapter52.html) and its
[report](research_report/digit_frequency.md) use a
separate counter on the 32-bit machine. The transfer
gives a positive lower frequency on any exact
counterexample and a bounded first-hit search. The
[64-bit consequence](lean/Collatz/WrapDigit.lean)
is a gap restriction. The full classification of
64-bit loops remains unresolved. Compare finite
lifting and infinite periodicity next, without
assuming that the positive integer start stays the
same as the time horizon changes. Keep this separate
from the search algorithms below. No constant
refinement is active.

## 15 December 2026 · Separate detour on unsigned words

[Chapter 1A](lean/book/Chapter01A.html) and the
[report](research_report/machine_words.md) concern wraparound
**before** division. The 32-bit check proves termination at
0 or 1. A complete answer at 64 bits is still missing.
[Reproduction](research_directions/inverse-error-2026-12-15/README.md#27-unsigned-arithmetic)
separates the search by period from the Lean statements.
Do not transfer a machine trajectory to exact arithmetic without
a proof. In the other direction a bounded height avoids overflow.
For a possible link to the main project, a run with one fixed
digit absent can be projected onto a smaller machine graph.
Test quantitative restrictions on that digit. This does not
change the priorities for ordinary maps below.

## 15 December 2026 · Finding the survivors

Read [Chapter 51](lean/book/Chapter51.html), the
[algorithm and estimates](research_report/stream_search.md)
and the [reference program](research_directions/inverse-error-2026-12-15/streams.py).
The search can now **count** the starts still waiting
at a chosen time and **report** them with their exact
states. The [Mathlib proof](lean-mathlib/CollatzAnalysis/StreamBound.lean)
uses our earlier logarithm bound to control the small
correction. The estimate from Jha bounds the output and
is an explicit hypothesis only. Do not infer a sufficient
drop deadline. The 64-bit prefix still lacks a local proof.

Next compare the cost of producing actual survivors and
continuing their paths to the earlier modular bitmap on
the same machine. Consider sharing the extra work across
reports of a common future. Preserve both the date and
the height at which each future is reached. No constant
refinement is active.

## 15 December 2026 · Counting beyond a period

The [rank identities](research_report/count_dates.md) in
[Chapter 50](lean/book/Chapter50.html) work on any initial
piece of a period. The separate [program](research_directions/inverse-error-2026-12-15/count.cpp)
counts first drops for 64-bit starts through step 73.
The next question is how to **produce** the waiting
starts when there are fewer of them than there are
surviving low parts. Compare to analytic stopping-time
bounds with explicit deadlines. No constant refinement
is active.

## 15 December 2026 · Modular lookahead

[Chapter 49](lean/book/Chapter49.html) determines which
low bits force waiting and exactly when later first drops
are possible. The [two-level screen](research_report/modular_screen.md)
preserves the full test with much smaller tables. For
convergence alone, the direct bitmap roughly halves time
in the [32-bit benchmark](research_directions/inverse-error-2026-12-15/README.md#24-modular-screening-and-first-drop-dates).
The previous interval proof also establishes both
extremal clocks. Compare exact counts on **partial**
periods next. No constant refinement is active.

## 15 December 2026 · First drops from a parity word

[Chapter 48](lean/book/Chapter48.html) gives the
[exact range of the counter](research_report/drop_scores.md)
$+27767,-47468$. The rule tests the first nonpositive
score after time zero. The kernel proof through 447
gives a 64-bit count. The compiled interval extends
the range to 125,742 and yields a longer block theorem
for running maxima on every band. The first date of
failure and optimal increments have kernel proofs.
See [the checkpoint](research_directions/inverse-error-2026-12-15/README.md#23-how-much-can-parity-predict-about-first-drops)
for the plan to screen whole groups by modular arithmetic.

## 15 December 2026 · A kernel proof at 64 bits

[Chapter 47](lean/book/Chapter47.html) certifies the 64-bit
maximum through 73 steps by a [pair of residues](research_report/peak_interval.md).
See [both axiom checks](lean/README.md#checking-the-64-bit-record).
The new statement includes the full interval of table sizes
and the inverse estimates along the winner. The convergence
bound is separate. The [research log](research_directions/inverse-error-2026-12-15/README.md#22-a-kernel-proof-of-the-64-bit-peak-and-both-endpoints)
explains which kind of compression made this feasible.

## 15 December 2026 · Three dates per saved fall

[Chapter 46](lean/book/Chapter46.html) proves a [general test](research_report/fall_lag.md)
for missed records with a fixed number of falls. Two cutoffs
enable a comparison with a wider table. Try the 64-bit peak
next. See [the reassessment](research_directions/inverse-error-2026-12-15/README.md#21-how-much-time-can-a-rival-give-up).

## 15 December 2026 · A later run of records

[Chapter 45](lean/book/Chapter45.html) gives an exact
[three-column test](research_report/record_window.md) for
two-fall records at any date. It works after a break in
the first run. The number of further misses is exactly $\nu_2(y+1)$.
Try to remove the restriction to two falls. Compare rival
dates before enumerating rival starts. See
[the research log](research_directions/inverse-error-2026-12-15/README.md#20-from-a-two-fall-record-to-an-exact-run-length).

## 15 December 2026 · Consequences of the same check for cycles

The new [period results](research_report/local_periods.md)
use the very same compiled evaluation. Every nontrivial
positive cycle has at least 125,743 shortcut steps, 79,335
odd inputs and 205,078 ordinary steps. Comparing two counts
of small cuts also gives at least 33 visits to $20\bmod27$
and the same minimum positive period for $F$. The
[Mathlib implications](lean-mathlib/README.md#bounds-without-an-external-interval)
at a minimum of $2^{32}$ use only the standard axioms.
The stronger external conclusions retain their explicit inputs.

**Reassessment.** Stop tuning the thresholds. The main questions
are how the growth and first-drop bounds can work together
on families of starts, and whether we can certify two-fall
records using only a few dates of the simpler competitors.
See [the checkpoint](research_directions/inverse-error-2026-12-15/README.md#19-using-the-absolute-interval-twice).

## 15 December 2026 · An absolute interval and both extremal clocks

The [drop certificate](research_report/drop_scan.md) in
[Chapter 44](lean/book/Chapter44.html) proves convergence through
$2^{32}$ using one native evaluation axiom. The kernel-only
interval remains $2^{22}$. The 64-bit result is about heights
through step 73. The $2^{71}$ interval is external.

On the shortcut clock the last first drop takes 447 steps, but
the peak is $M(32,189)$. Five visits before a drop determine the
least source and best multiplier of that peak at every deadline
from 189 onwards. All successful starts through $2^{32}$ share
the last 189 steps. The [ordinary-clock translation](guide/drop_scan.md)
gives 729 and 326. See [reproduction and priorities](research_directions/inverse-error-2026-12-15/README.md#18-a-drop-deadline-and-an-all-time-record).

**Reassessment.** The useful change is to certify a row only to
its first drop, bound skipped peaks by a shifted growth inequality,
then use the same certificate to solve an unrestricted inverse
problem. Average descent alone can leave one exception. Seek
family certificates for the rows that survive a binary sieve
and separate mere return from strict descent. Keep the unresolved
two-fall record question below. No constant refinement is active.

## 15 December 2026 · First visits charge half a row per fall

[Chapter 43](lean/book/Chapter43.html) combines
[first visits](guide/outside_cost.md) with the
[fall clock](guide/fall_clock.md). From the last exit
$x<N$, a missed visit needs at least $3d+1$ rises
and $2d-1$ falls with $d=N-x$. It also needs
$x\equiv3\bmod4$. At most $\lceil b/8\rceil$
extra forward paths recover the running maximum
through $S_b(k)$ at cutoff $2^k$. The inverse search
is additional. At most $\lfloor(n+15)/20\rfloor$
extra paths suffice for **all** discoveries at deadline $n$.

At a first date with at most $2d$ falls the actual
multiplier is best, even in a partial block. With
one or two falls a running record is missed exactly
when its source is $N-1$. See [proofs](research_report/outside_cost.md).
The revised [book](lean/book/README.md) offers a short tour
above the broader highlights and the complete index.

**Reassessment.** This answers the question about
two falls **given** the record. Can we certify the
record by testing fewer-fall rivals at only a few
dates? Use the strong lower bound from the last row
against the charged upper bound on others. The new
search width uses a different source after a restart.
It does not replace the bound on the error at the
least source. No constant refinement is active.

## 15 December 2026 · The least period is settled for all horizons

[Chapter 42](lean/book/Chapter42.html) uses the one-fall
inverse again, now on **all** heights. For $N=2^r m$,
$r\ge2$, no visit through $r+2$ is missed. In one further
step only $8y=3^{r+2}m+1$ can be missed and this happens
exactly when $3^r m\equiv7\bmod8$. The [least eventual
period](research_report/discovery_period.md) in $N$ of
the cost and even of its positivity is exactly $2^n$
at every $n\ge5$. [Guide example](guide/discovery_period.md).

**Reassessment.** This closes the zero-allowance problem.
Higher allowances are a distinct question. The priority
remains height versus time and the transition from
one-fall record runs to later records. Full periods
do not prove that search is expensive or that an
individual trajectory grows. No constant refinement is active.

## 15 December 2026 · The fixed-time maximum detects missed records

[Chapter 41](lean/book/Chapter41.html) answers the question
about 27 in the previous checkpoint. With $2^k\le N<2^{k+1}$
the earliest possible record miss is at $k+2$. For $k\ge1$
and $L\ge2$, some such table misses consecutive strict
records through $k+2+L$ starting at that first date iff
$$
       2^L(M(k+1,k+2+L)+1)>3^{k+L}.
$$
There are [arbitrarily long runs](guide/missed_runs.md).
The last row is the only visitor by each date and its
estimate is one too high. [The search](lean/Collatz/RunSearch.lean)
gives $M(23,26)=96499056779$. The cutoffs have density zero
but the bit lengths with a qualifying cutoff have density one
for fixed $L\ge2$. See [both Mathlib proofs](lean-mathlib/CollatzAnalysis/RunDensity.lean).
The [growing range](research_report/missed_runs.md#growing-lengths-nolean)
uses a written result.

**Reassessment.** This links a fixed-time extremum to
first visits, without identifying a changed table with a
single orbit. The argument uses the upper bound for paths
with two falls. Ask what happens after that comparison
expires. Keep the original cutoff for any claim about
permanent misses. Before extending the search, settle
how the same one-fall comparison affects the period
question from Chapter 40. No constant refinement is active.

## 15 December 2026 · All discoveries versus running records

At time $t$ with $2^t\le N$ the column and running
maxima agree. They equal $3^t\lfloor N/2^t\rfloor-1$
and the inverse gets the least start exactly. The next
column after this regime cannot make a new record.
For every horizon $n$, [Chapter 40](lean/book/Chapter40.html)
counts [the extra rows](guide/extra_rows.md) needed for
**all** discoveries. That cost is periodic in $N$ from
$2^n$ on. The first failure of each allowance on arbitrarily
large tables forces the full period. See the
[proof and status](research_report/extra_rows.md).

**Reassessment.** We have a separation even on arbitrarily
large tables. Some need eight rows through step 51 while
their records need none. The next test is at the first
date a record can fail. Does the family starting at 27
explain more than the example at cutoff 28? Keep the
records, the fixed-time maxima and the first dates of
ordinary heights distinct. No constant refinement is active.

## 15 December 2026 · A finite observation about all future heights

[Chapter 39](lean/book/Chapter39.html) locates the
[two thresholds](guide/component_thresholds.md) for every
hypothetical escaping component. The smallest table with
unbounded actual heights would eventually add one new
height per step while its prediction stops changing.
[Only the records](research_report/component_thresholds.md#boundedness-from-misses-and-records)
suffice to test boundedness, still with unbounded time.

Now give the prediction extra rows. For $k\ge500$ and
every $t$ the largest predicted height $P$ and the
running maximum $R$ satisfy
$P(k,t)\le R(k,t)\le P(k+1,t)$. If $P(k+1,t)<32^m$
at any $t>29^m+2\cdot27^m$, **every** height from below
$2^k$ is below $3^{5m}$ forever. See
[PeakCertificate](lean/Collatz/PeakCertificate.lean).
Whether every large bit length has such a certificate
is equivalent to boundedness. Cycles remain a separate
issue.

**Reassessment.** This brings the investigation of
inverse errors back to actual maxima. The escape
intervals $a<N\le D$ may miss all powers of two.
For a question with concrete finite data, compare the
cost in extra rows of recovering **all** visits and of
recovering only the running records, at the original
deadline. Keep fixed-time maxima $M(k,t)$ separate.
A larger table may introduce new maxima of its own.
No constant refinement is active.

## 15 December 2026 · How long can a miss last?

[Chapter 38](lean/book/Chapter38.html) separates late
predictions from permanent misses. At fixed cutoff $N$,
the [number of outstanding misses](research_report/miss_schedule.md)
eventually grows by one per escaping component in the
table without an active row. An active row is one whose
height divided by its path multiplier stays below $N$.
If such a row is present in the component there is one
fixed delay on all sufficiently late discoveries.
[The two small tables](guide/miss_schedule.md) have the
same eventual rate of zero, yet leave respectively
54 and zero heights undetected.

**Reassessment.** Ask how the rate changes with the
cutoff. The [absolute best representative](lean/Collatz/BestSource.lean)
of an escaping component competes even with later
arrivals. Connect its eventual estimate to the
**least table size** at which its component is visible.
Start at the opposite end with the least escaping
row, if there is one. Its component must appear in
the true table before the inverse calculation can
detect arbitrarily large heights. This returns to
[boundedness and actual records](#where-this-leaves-the-three-questions).
No constant refinement is in progress.

## 15 December 2026 · Fixed starts and changing targets

[Chapter 37](lean/book/Chapter37.html) proves [eventual
periodicity of the inverse error](guide/repeating_error.md)
for **every** start. On a hypothetical escape the whole
set of maximizing visits eventually just appends a common
suffix. The error becomes constant even though the target
height escapes to infinity. The [stable list of triples](research_report/repeating_error.md#a-stable-list-for-each-finite-table)
at a fixed cutoff records one error and one shifted error
per escaping component. A newly discovered height can have
zero error only during a short initial interval.

**Reassessment.** A positive error on a first arrival
may leave the answer inside the table. A miss at that
deadline can also be repaired later. Make the distinction
precise. For a fixed cutoff, a row stops supplying
predictions forever as soon as its normalized cost reaches
the cutoff (`Multiplier.Over.later`). For a permanent
first source, compare every late discovery with the
surviving rows in its component. Determine what happens
to the number of distinct heights still missed by each
date. Keep [height, time, convergence](#where-this-leaves-the-three-questions)
separate. No constant refinement is in progress.

## 15 December 2026 · When a correct estimate detects convergence

[Chapter 36](lean/book/Chapter36.html) joins the
[height and convergence questions](#where-this-leaves-the-three-questions).
The [least source](guide/exact_inverse.md) of $T^n(x)$
by time $n$ is nonincreasing. If it is below $2^k$,
an exact estimate forces the height below $3^k$,
at every deadline. Bounds on nontrivial cycles and a
count of trailing binary ones give [a theorem for every
block](research_report/exact_inverse.md#paying-for-a-change-of-row).
On a path from $x>0$, a run of $5x+1$ exact estimates
contains a visit to one. The [Lean equivalence](lean-mathlib/CollatzAnalysis/CycleSpacing.lean)
also works with arbitrarily long runs or eventual exactness.
There is no bound on when such a run starts. Computing
the inverse is expensive.

**Reassessment.** An error of one suffices to defeat
exactness but may leave the prediction within the
original table. Keep those questions apart. Next study
the **entire error sequence** on a fixed path. On a
hypothetical escape the least row settles. Does the best
multiplier eventually come from a fixed row too? If so,
follow its actual visits and bound the resulting estimate.
On a cycle, vary the deadline at each fixed height. Compare
the result with the [linear worst case across different
starts](guide/bounded_winners.md). No constant refinement
is in progress.

## 15 December 2026 · Different deadlines at one height

[Chapter 35](lean/book/Chapter35.html) addresses the
two contests for one component. With no joint winner
in a sufficiently large bit length the component needs
[many pairs of distinct rows](guide/shared_dates.md).
The [ordered dates](research_report/shared_dates.md#common-heights-and-the-failure-of-periodicity)
place their differences of arrival times in disjoint
intervals. Their trajectories may share steps. Source
ordering avoids the need to count those steps twice.
The [Mathlib proof](lean-mathlib/CollatzAnalysis/LongLeads.lean)
uses an unconditional estimate at arbitrarily large
scales. A separate all-scale power bound assumes Rhin.

**Reassessment.** Excluding reversals, even globally,
would leave joint winners. The [periodic error](guide/clock_agreement.md)
can be positive. Return to the [height question](#where-this-leaves-the-three-questions)
with that in mind. Which heights can have **zero** error
at any deadline? Follow the actual least source of
$T^n(x)$ as $n$ grows. Its value cannot increase. On
a fixed path compare the size of the resulting list
of heights with the time to repeat in a nontrivial
cycle. This would join two lines of work that the
escape criterion alone keeps separate. No sequence
of constant refinements is in progress.

## 15 December 2026 · One escaping component across intervals

[Chapter 34](lean/book/Chapter34.html) takes up the
[third question](#where-this-leaves-the-three-questions).
A single escaping component needs five permanent multiplier
winners in every sufficiently large block of three bit lengths.
The [guide](guide/escape_windows.md) distinguishes these rows
from a single best source in the unrestricted comparison.
The [proof](research_report/escape_windows.md) is entirely
in core Lean. The interval test is a structural criterion,
with no feasible new computation of a convergence limit.

**Height and time.** The finite version applies to any
path. Count $D$ winning cells in one interval before
a common loss date. Then the [last new value](research_report/escape_windows.md#bounds-on-height-and-discovery-time)
in a possibly much larger lower table of $N$ rows appears
by step $D$. Each individual row repeats by $N+D$. The
height bound uses a running maximum because replacement
can change both the row and the time.

**Next.** Compare the two permanent winners as the
cutoff moves. A different pair must straddle the cutoff
inside the [error interval](research_report/rival_ranges.md).
Can the same pair do so for many cutoffs? Look for a
dichotomy between a row satisfying **both** tests and
many distinct conflicts on the same component. Compare
the time leads as well as the gaps between sources.
Avoid treating shared portions of two orbits as disjoint
when counting additions. Keep [the fixed-time record
question](#where-this-leaves-the-three-questions) open.
No constant tuning is active.

## 15 December 2026 · Compare the same visit three ways

[Chapter 33](lean/book/Chapter33.html) and the
[guide](guide/clock_agreement.md) return to one row.
Winning by multiplier and uniqueness by time or rises agree
through 1,024 steps, or through 341 falls, or on all rows
$0<x<2^{20}$ for any duration. This excludes an exceptional
odd word through 646 rises. The [proof](research_report/clock_agreement.md)
uses one native check for these ranges. The equivalence of
the two periodicity laws is independent of that check.

### Where this leaves the three questions

1. For the **running maximum**, the [fall budget](guide/fall_charges.md)
   answers the first part of the [closing plan](#what-changes-in-the-research-plan).
   In the checked ranges the actual row selected by the best
   multiplier even recovers the entire set seen by the deadline.
   Dividing and rounding down still loses rows. For $M(k,t)$
   we need an extremum **in** column $t$. Can a missed row win
   a new height record in infinitely many dyadic tables?
2. For **worst errors** with varying starts, [Chapters 27–31](guide/bounded_winners.md)
   give linear growth. The lower bound has a written existence
   proof [NoLean]. This answers the question about additions.
   Whether the best multiplier ever needs a strictly larger
   row is open. Study what makes two actual paths meet with
   almost identical multipliers before enlarging a scan.
3. For **one starting number**, return to successive exits
   from larger intervals in the same hypothetical escaping
   component. Look for permanent winners with a controlled
   starting range and a common future. Keep the separate
   cycle question on the [landing map](guide/README.md#where-to-start).
   Boundedness alone would still allow cycles.

No constant refinement is in progress.

## 15 December 2026 · Summing over the odd clock

[Chapter 32](lean/book/Chapter32.html) combines the
growth bound of the first chapters and the fall
charge of Chapter 27. The [new clock bound](guide/visitor_sum.md)
is uniform over a whole table. The [two new conclusions](research_report/visitor_sum.md)
about odd cylinders are proved in Mathlib and do not
use Chapter 31's written existence argument. Neither
settles a pointwise question.

**Next.** Compare both directions on a single row.
When can the multiplier test, uniqueness by time
and uniqueness by rise count disagree? Use the cost
of falls to localize a disagreement. Then return to
[the plan for an escaping component](#what-changes-in-the-research-plan).
No constant tuning is active.

## 15 December 2026 · An infinite family of winning words

The [written proof](research_report/bounded_winners.md)
[NoLean] gives a positive lower rate for the maximum
inverse error at **every** sufficiently large deadline.
The [guide](guide/bounded_winners.md) and [Chapter 31](lean/book/Chapter31.html)
explain which implications Lean checks. Each length has
a witness between $2^n$ and $2^{n+1}-1$ giving misses on
the same row for many times. There are also arbitrarily
large witnesses. These are first appearances. No record
or divergence claim follows.

**Review priority.** The main new point is that a long
comparison can skip blocks, with no dependence charge
for those variables. Check the [projection and counting](research_report/bounded_winners.md#very-long-comparisons-reveal-only-selected-blocks)
and the treatment of the [change of law](research_report/bounded_winners.md#short-rivals-and-the-change-of-law)
before using the lower bound. The theorem in Lean
`linear_worst` assumes `BoundedWinners K`. Keep the
probability input visible in further consequences.

**Next.** Bounded winners cannot come from one natural
starting value. Return to the [overall plan](#what-changes-in-the-research-plan).
Study what an escaping component would force in
successive bands of ordinary integers. Revisit the
[odd visitor exception](research_report/odd_visitors.md)
using the costs of falls. For the growth question,
distinguish an error in rows from an attained height
and distinguish a first appearance from the first time
a threshold is reached. No constant tuning is under way.

## 15 December 2026 · How large must the start be?

[Chapter 30](lean/book/Chapter30.html) brings three older
ideas together. Near equality in the rotation bound
forces nearly mechanical rise counts. At matching times
the states are small, so their next few parities determine
them. A first visit needs distinct states. The [result](guide/table_margin.md)
is a strict gap below the upper rate for every polynomial
table size. The [finite search](research_report/table_margin.md#an-exact-finite-test-for-all-missing-rows)
computes the running worst error over **all** table sizes
from the first binary period at each time. The [log](research_directions/inverse-error-2026-12-15/README.md)
separates this from an estimate at a single deadline.

**Next.** Look for a lower bound attained by actual
winners as the deadline grows. Vary the order of near-critical
segments, using the [first-meeting argument](research_report/late_rivals.md).
Check the behaviour of **all prefixes** at the interfaces
between segments. Distinguish an infinite parity sequence
from a single ordinary integer. Alongside this, ask what
the results on [fixed competitors](research_report/rival_ranges.md)
force for an escaping component across successively
larger tables. Return to the [overall plan](#what-changes-in-the-research-plan)
before pursuing better constants. No refinement clock is running.

## 15 December 2026 · One weight per step

The [new upper bound](research_report/error_law.md)
is uniform over targets. Normalize the multiplier of
each remaining part of a visit from the minimum by
the best multiplier for that target. The coordinate
$4x+1$ gives the same addition at every step and an
irrational rotation bounds the total weight.
[Chapter 29](lean/book/Chapter29.html) proves that the
largest inverse error has upper rate $1/(6\ln3)$ per
step with no first-return hypothesis. [Near equality](guide/error_law.md)
is characterized by unused time, the cost of taking a
weaker multiplier, and deviations from the lowest
allowable prefix count. The [log](research_directions/inverse-error-2026-12-15/README.md)
records the proof boundary.

**Next.** Connect this last count to
[mechanical words](research_report/sections/background_words.tex).
A first visit has distinct states. Near-optimal prefix
counts leave few local parity patterns. Combine those
facts with the size of the input to bound the error when
the minimum grows only polynomially in the deadline.
In the opposite direction try constructing many winning
words near the threshold. Keep [the broader plan](#what-changes-in-the-research-plan)
in view. A best possible inverse error for changing targets
and a test that defeats each permanent winner are distinct
questions. No constant refinement is in progress.

## 15 December 2026 · Exact inverse errors through step 8,192

[PR #75](https://github.com/vkuncak/collatz/pull/75) opened as
a draft while [PR #74](https://github.com/vkuncak/collatz/pull/74)
was ready for review at `6a43562db18058f755ddbf1967f30b4426d0d2d8`.
The draft initially targeted that reviewed branch.
The [registry](research_directions/BRANCHES.md) records both bases.

**What changed.** [Chapter 28](lean/book/Chapter28.html)
gives the [exact formula](guide/error_sweep.md) for the
maximum error over targets through 8,192 steps. A
[shortest rival](research_report/error_sweep.md) has
just one extra rise when aligned. It loses that extra rise
immediately. Two integers then suffice for the comparison.
The [general proof](lean/Collatz/BracketTime.lean) uses no
native evaluation. The [finite interval](lean/Collatz/OrderNative.lean)
uses three native checks plus a fourth for the final
value 1,243. The [independent program](research_directions/inverse-error-2026-12-15/verify.mjs)
allows more initial differences and uses another return
cutoff. The particular results at 19 and 51 use kernel
reduction alone.

**Next.** The aim is a growth law across deadlines.
Set aside larger finite checks. For an unconditional
upper bound compare the multiplier of a least visit
to the best multiplier, keeping the ratio in front
of every addition. For lower bounds ask how a winning
word can keep its prefixes close to the multiplier
threshold. Try the [count by rivals](research_report/surviving_words.md)
and [first meetings](research_report/late_rivals.md)
on segments with small net growth. The target can
vary for this question. Keep the [single-orbit question](#what-changes-in-the-research-plan)
and the first time of a running record distinct.
No constant refinement is in progress.

## 15 December 2026 · From fall budgets to an exact worst case

[The new log](research_directions/inverse-error-2026-12-15/README.md)
begins at the [print revision of #74](https://github.com/vkuncak/collatz/commit/6a43562db18058f755ddbf1967f30b4426d0d2d8)
after the [final Pages check](https://github.com/vkuncak/collatz/actions/runs/49434891833).
The print snapshot has 687 pages through Chapter 26.
[Chapter 27](lean/book/Chapter27.html) continues in HTML and Lean.

**Height and time.** For every binary table, the
[fall clock](guide/fall_charges.md) gives a sufficient
number of final rows to correct the running maximum.
The [proof](research_report/fall_charges.md) charges
additions in two coordinates. At step 51 the worst
error over all targets is eight. The kernel checks
the complete argument. The upper bound through
10,439,860,590 uses an explicit first-drop input.
Receipts cover 1,422 core and 1,967 Mathlib queries.

**Next.** Test the proposed order against a shortest
rival. Seek a reason it can keep winning. If the order
fails, study the nearest alternatives and cumulative
cost. The [research plan](#what-changes-in-the-research-plan)
still applies. A different start at each deadline
can certify the worst error. For boundedness we need
a defeat for every fixed positive start. Return to
the finite list of possible winners at successive
exits of one component. No constant refinement is in
progress.

## 15 December 2026 · Closing review of PR #74

[Chapters 24–26](lean/book/README.md#one-example-three-questions)
compare the smallest starting number, the best multiplier
and the first time a height occurs. The [research log](research_directions/rival-ranges-2026-12-14/README.md#closing-review)
records checks and assumptions. Use the [guide](guide/README.md#which-comparison-do-we-need)
for examples and the [report](research_report/README.md#what-the-inverse-test-can-decide)
for proofs.

### What changes in the research plan

1. **Keep the row and the clock.** [The inverse test](guide/recovery_rows.md)
   can miss even a unique record. The uniform relative error
   and the [last four rows](lean/book/results.html#r-last-four)
   are compatible. The latter example concerns a first date,
   with no claim of a record. Next, quantify the error in
   **rows** using the number of falls. Can the same fall budget
   that controls [peak times](guide/fall_clock.md) also bound
   the work needed to correct the running maximum?
2. **Separate two sources of error.** The least start can in
   principle differ from the least maximizer. Even with the
   right path, dropping the additions can change a prediction.
   [Shifting the target](guide/target_shifts.md) isolates the
   second effect. Look for words whose successive multipliers
   stay low enough to accumulate large additions and still
   beat all rivals. A different starting number at each depth
   is appropriate for a worst-case error bound.
3. **Return to a single orbit.** For boundedness, keep the
   same positive $x$ at all depths of [the shifted test](guide/one_binary.md).
   A uniform list of rivals leaves the time of their meeting
   uncontrolled. Apply that list to successive first exits
   from growing intervals within one hypothetical escaping
   component. Which ranges of starting values must contain
   a permanent winner? A [small exceptional mass](guide/odd_visitors.md)
   cannot exclude one. Treat the [cycle problem](guide/README.md#where-to-start)
   separately.

Keep the [earlier statistical question](#keep-the-three-questions-together)
open as well. The moments of all discoveries and the single
largest height ask different things of the same table. A
useful comparison would make the contribution of the rows
missed by the inverse test explicit in each. For odd jumps,
try bounding the source of an exceptional visitor by the cost
of the additions along its own path, with any logarithm
estimate stated separately. No series of constant refinements
is in progress.

## 14 December 2026 · A finite list at all depths

[PR #74](https://github.com/vkuncak/collatz/pull/74) on
`research/rival-ranges-2026-12-14` now targets `main`.
[PR #73](https://github.com/vkuncak/collatz/pull/73) merged
at `c4842e06163e91462bc01ef8a8d407953594d9ff` with the reviewed tree unchanged.
After [deployment](https://github.com/vkuncak/collatz/actions/runs/49414390061)
all 31 public files matched the final staged site byte for byte.

The [research log](research_directions/rival-ranges-2026-12-14/README.md) starts at the
[reviewed head of #73](https://github.com/vkuncak/collatz/commit/c69a04a5efff6ffa0749476e6cf7246d8b73cce3).
The [Pages check](https://github.com/vkuncak/collatz/actions/runs/49412206825)
passed. The release fallback has 650 pages and 422 bookmarks.
Its 8023 pinned line links passed the local source check.

[Chapter 24](lean/book/Chapter24.html) answers the rival
question from [the review](#what-to-try-on-the-next-branch).
All starts attaining the best multiplier at $T^n(x)$ by
time $n$ lie below or at $10\max(x,3\cdot2^{499})/9$.
This works on every trajectory. The proof looks at a
**first** arrival from an initial interval to control the
**best** multiplier. The [generic test for 27](guide/rival_ranges.md)
uses a smaller bound from the rise count. See [the proof](research_report/rival_ranges.md)
and the [Lean inventory](lean/README.md).

The [least-start estimate](research_report/recovery_rows.md)
is now uniform in target and deadline. The same sparse list of
additional rows corrects every first date and running maximum
within a binary table. It supplements the inverse test. The
[46-bit example](guide/recovery_rows.md) proves that even the last
four rows can be insufficient. The receipts now cover 1,203 core
and 1,922 analysis queries.

[Chapter 25](lean/book/Chapter25.html) answers the question
of [moving the target](research_report/target_shifts.md).
After one ternary period the minimum always attains the
best multiplier. The additive error is then exactly
periodic. See [27 at time five](guide/target_shifts.md)
and the [three-period checks](research_directions/rival-ranges-2026-12-14/shift.txt).
The core receipt now covers 1,249 queries.

[One binary copy](guide/one_binary.md) suffices for the
pointwise test. See [the proof and comparison with 207](research_report/one_binary.md).
The shifted start $x+2^n$ is the least for its endpoint
by time $n$ exactly when the word of $x$ wins at $n$.
The [search through $2^{22}$](research_directions/rival-ranges-2026-12-14/minima.txt)
concerns possible smaller initial representatives and
is outside Lean. Receipts cover 1,292 core and 1,937
analysis queries.

## 15 December 2026 · One odd cylinder at a time

In [Chapter 26](lean/book/Chapter26.html), let a visitor
use as much time as it wants with no more odd inputs.
[Only the first member](guide/odd_visitors.md) of an
eventual winning class needs a separate check. The
[exceptional mass](research_report/odd_visitors.md#the-mass-of-exceptional-cylinders)
is $o(2^{-h})$ at odd depth $h$. This improves the
estimate in [167, Proposition 6](https://rstation.ai/problems/collatz/papers/167/v1).
Lean proves the equivalence with the odd map, the power
gap, the finite weighted count and its limit. Receipts
cover 1,352 core and 1,964 Mathlib queries.

**Question at checkpoint 5.** Can we localize the source further by charging
the correction to the actual winning multiplier? This
could replace the exponential factor of Proposition 5 by
a polynomial. Keep explicit any external logarithm bound.
Then return to a whole escaping component. Which bit
bands would have to contain a permanent winner? Follow
the [three questions](#keep-the-three-questions-together)
separately. No repeated refinement of one constant is in progress.

## 14 December 2026 · Closing review of PR #73

[PR #73](https://github.com/vkuncak/collatz/pull/73) ends with
[Chapter 23](lean/book/Chapter23.html). The [reading path](lean/book/README.md#reading-path-from-records-to-discoveries)
starts with records and ends with two appearances of 242.
The [small reproducible checks](research_directions/discovery-sums-2026-12-14/review.py)
compare direct iteration, inverse branches and parity words.
The print edition is a fallback generated from the same
book. HTML and Lean are authoritative.

### Keep the three questions together

1. **Height and time.** For $M(k,t)$ keep the $k$-bit band
   and exactly $t$ shortcut steps. For the maximum through
   time $t$, keep the attaining time and row. With a fall
   budget compare [both clocks](guide/fall_clock.md).
   An inverse bound can miss the [unique peak from 27](guide/corner_records.md).
   An estimate that loses only a few rows may lose the one
   we need. Investigate how changes of the maximizing row
   relate to new meetings.
2. **How much of the table is new?** The [two finite expressions](research_report/discovery_sums.md#an-exact-identity-at-every-depth)
   agree exactly. The estimate for an actual table has a
   separate error. At $s=2$ the last column has limiting
   share $1/5$. At $s=1$ there is a common intercept, and
   below one a second threshold governs the remainder.
   The next analytic target is the first nonzero correction
   at $s_*$, with the error from the actual starting grid
   kept separate. The joint fluctuation law still has a
   written proof.
3. **One orbit.** For boundedness it is necessary and
   sufficient to find [one failure per pair](research_report/fixed_copies.md#one-finite-failure-per-pair).
   Both the low part $x>0$ and the number of periods $M>0$
   are fixed before the depth is chosen. The example
   [from 27 and 31](guide/fixed_copies.md#who-got-there-first)
   shows how an earlier rival rules out whole families.
   It also shows why fifty unchanged answers are insufficient.
   Nontrivial cycles are a separate question. Keep the
   [landing approach](guide/README.md#where-to-start)
   for that obligation.

### What to try on the next branch

Start with the third question. A competitor that matches
the best multiplier lies below the target divided by that
multiplier. Can we bound this quotient in terms of $x$
at every deadline? Use a shortest arrival from an initial
interval and the [simple high path estimate](lean/Collatz/ArcBudget.lean).
Then separate the number of possible rivals from the number
of times the best rival can change and from how late a
change can occur. If a finite pool is available, ask what
an escaping component would have to supply in each large
range of starting numbers. Any such representative has a
common future. It need not preserve the original starting
band, the elapsed time or the maximum.

No series of refinements of one constant is in progress.

## 14 December 2026 · How discoveries add up

[PR #72](https://github.com/vkuncak/collatz/pull/72) was merged
at `70b0fea669c1c290710e58a88d4f04fab0a43301`. The tree is identical
to the reviewed head `36d1c260eaae55b0a076b0c965ca6a31aacef040`.
Its [check](https://github.com/vkuncak/collatz/actions/runs/49400858721)
and [deployment](https://github.com/vkuncak/collatz/actions/runs/49401320588)
passed. All 30 public files matched the staged site byte for
byte, including the PDF pinned to `b926ac1`. The merge review
covered 53 core and 101 Mathlib modules. A single batch of all
Mathlib modules exceeded the local resource budget. Sequential
kernel replay with Lean's `replayFromImports` covered the full
list. Both clock receipts matched.

[PR #73](https://github.com/vkuncak/collatz/pull/73) uses the branch
`research/discovery-sums-2026-12-14` from that merge. [The new log](research_directions/discovery-sums-2026-12-14/README.md)
follows the [three research questions](#three-different-questions).
The [whole-table comparison](research_report/discovery_sums.md)
now proves the target from [the closing review](#next-investigation).
See the [worked example](guide/discovery_sums.md) and
[Lean inventory](lean-mathlib/README.md#adding-all-the-columns).
The current receipts cover 1,145 core and 1,922 Mathlib queries.

[The finite identity](research_report/discovery_sums.md#an-exact-identity-at-every-depth)
connects the first appearances in Chapter 22 to the profile
in Chapter 13. Chapter 14's limit for squares and cubes and
the last column's share of one fifth now have Lean proofs.
The joint limit involving normal fluctuations is still written.

[At one](research_report/discovery_sums.md#at-one-there-is-a-common-intercept)
we now have $J_1=\gamma K$ and a positive limiting intercept.
It equals half the first moment of the finite rejection dates
from a nested interval experiment. [Below one](guide/discovery_sums.md#which-power-changes-what)
the signed error reveals the smaller threshold at $s_*$.
These are results about whole tables.

[Chapter 23](lean/book/Chapter23.html) returns to one fixed
integer. The [rational cutoff](research_report/fixed_copies.md)
settles the comparison for all numbers of periods at once.
[Insert zeros](guide/fixed_copies.md) between two binary blocks.
If every fixed pair ever loses a race then every orbit is bounded.
For $x=27$ the cutoff $8/9$ persists for 51 steps before the
word loses. This is a conditional test for boundedness. It
does not supply the universal failure or exclude cycles.

The [next branch](#what-to-try-on-the-next-branch) takes up
the question of an effective bound on the rival starts.

## 14 December 2026 · Closing review of PR #72

[PR #72](https://github.com/vkuncak/collatz/pull/72) ends with
[Chapter 22](lean/book/Chapter22.html). The release head
was kept fixed for review.
[The research log](research_directions/isolated-peaks-2026-12-14/README.md)
records the checkpoints. For a short tour see
[the reading path](lean/book/README.md#reading-path-from-records-to-discoveries).

### Three different questions

1. **How high, how soon, and from which start?** Compare
   $M(k,t)$ at exactly $t$ shortcut steps with the highest
   value through $t$ and with the maximum after a fixed
   number of falls or landings. [Isolated peaks](research_report/wide_peaks.md)
   can be close to two maxima. [Repeated heights](research_report/fixed_falls.md)
   explain why a count of paths can overstate the number of
   high values. For a record, [keep the boundary rows](research_report/corner_records.md).
   The inverse multiplier test misses even the unique peak
   from 27 forever. The theorem about rare predicted records
   counts exceptional **bit lengths**.
2. **Which heights contribute the weight?** [Winning](research_report/height_powers.md),
   [being first](research_report/first_winners.md) and being
   a record are three different tests. The [last layer](research_report/discovery_mean.md)
   now has a proved limit $J_s$ for every positive power.
   The threshold near $0.4881$ concerns whether $J_s>0$.
   The change at $1$ concerns whether the scale grows.
   The [guide](guide/discovery_mean.md) uses 40 starts.
3. **Can one orbit keep escaping?** Preserve the quantifiers
   in [the boundedness criterion](research_report/multiplier_order.md).
   A positive start must eventually fail the winning test,
   for every fixed start. A rare family of long finite winners
   does not decide this. Boundedness would still leave the
   nontrivial cycle question. Use the landing and cycle tests
   for that separate obligation.

### Next investigation

Start with a reusable sequence lemma. For fixed $s>0$, write
$a_s(i)$ for `finiteMean s i`. Compare the total distinct
power sum divided by $N^{s+1}$ with
$\sum_{i=0}^n\eta_s^i a_s(i)$. Aim for an error $o(\eta_s^n)$
for **all** $N\ge c2^n$. For fixed distance from the last
column use `discovery_limit`. For earlier columns the
[grid lemma](research_report/discovery_mean.md#one-uncertain-point-at-each-cut)
also works with a deterministic shift and discrepancy one.
Together with the boundary estimate this suggests a summable
bound in the distance $j=n-i$, proportional to $(2\eta_s)^{-j}$.
It avoids assuming the individual layer limits can simply be
summed. Look for the constant term at $s=1$, the missing tail
below one and the exact last-column share above one.

Then return to the fixed-start problem. Can a constraint
on winning prefixes interact with the actual high binary
digits of a fixed start, or with successive landings?
Keep measuring extremes directly. Use a proof of a new link,
a counterexample to such a link or an explicit obstruction as
the criterion for continuing a line. No sequence of successive
improvements to one constant is in progress.

### Verification scope

The [core clock receipt](lean/fall_clock_verification.txt)
and [Mathlib receipt](lean-mathlib/clock_verification.txt)
cover 1,097 and 1,838 queries. The discovery theorem uses
no unproved logarithm estimate. The [polynomial bound on
copies](research_report/first_winners.md#a-polynomial-bound-from-two-logarithms)
assumes `RhinTwo`. Preserve the distinction between the
[written joint limit](research_report/power_limit.md) and
the [formal layer result](lean-mathlib/README.md#the-power-sum-of-discoveries-at-one-time).

## 14 December 2026 · Distinct isolated heights

The user merged [PR #71](https://github.com/vkuncak/collatz/pull/71)
at `43087446ba6d627837c65fc355413c70e89893f2`. The tree is identical
to the reviewed head `0562c27bc64c3421b70453d2f747b35c8e4b817f`.
Its [last check](https://github.com/vkuncak/collatz/actions/runs/49317618713)
and [deployment](https://github.com/vkuncak/collatz/actions/runs/49336031547) passed. All
23 public files matched the staged release byte for byte.
[PR #72](https://github.com/vkuncak/collatz/pull/72) now targets
`main` and its [check after the merge](https://github.com/vkuncak/collatz/actions/runs/49337432254) passed.
The single active research branch `research/isolated-peaks-2026-12-14`
starts at the reviewed head. No other branches were imported.

The [next investigation](research_directions/isolated-peaks-2026-12-14/README.md)
uses $0\le x<2^t$ at exactly $t$ shortcut steps.
[Distinct isolated heights](research_report/isolated_peaks.md)
carry a positive share of $10^t$ even after removing repetitions.
Both the general height band and the [integer test](lean/Collatz/PeakValues.lean)
have the entropy rate at rise frequency $9/10$. See the
[guide](guide/isolated_peaks.md), [Chapter 15](lean/book/Chapter15.html)
and [Mathlib proofs](lean-mathlib/README.md#distinct-isolated-heights).
The new test and eight analysis modules passed kernel replay.
The cumulative clock receipts cover 522 core and 1,124 Mathlib queries.

[PR #72](https://github.com/vkuncak/collatz/pull/72) opened with
[the distinct count](https://github.com/vkuncak/collatz/commit/ce6b44426149daa12edcec4a303a555c225e4a31).
At opening it targeted the frozen #71 head for a focused review.

### Two long climbs

The [growing window theorem](research_report/wide_peaks.md)
computes a start beating every rival within $2^m$ by a factor
greater than three at times $k-1,k$ in the $k$-bit band for
$k\ge15m+122$. The same start is within factors 6 and 18 of
the respective maxima. Both radius and comparison factor can
grow together. A [near multiple](lean/Collatz/FewFalls.lean)
with few falls gives an exact equation. The first climb forces
the equation, the fall creates a positive error, and the second
climb excludes it. [TwoLongRuns](lean/Collatz/TwoLongRuns.lean)
handles all continuations within a fall budget, and
[WidePeaks](lean/Collatz/WidePeaks.lean) supplies the witness.
All three modules passed kernel replay. The core receipt now
covers 554 queries.

### Almost every high start

The [two-time result](https://github.com/vkuncak/collatz/commit/b9e4ef4f9bd0a7df94bf7e413e4f959a4bd44841)
led to the [finite proportion bound](research_report/many_peaks.md).
At time $t$ in the $(t+1)$-bit band the threshold $3^{t-d}$
detects at most $d$ falls for $d<t$. Insert two long runs
into shorter parity words. This gives a lower bound on the
number of high starts with unique heights and a full window
of smaller neighbors. The exceptional proportion tends to
zero even for some growing fall budgets, factors and radii.
[Core injection](lean/Collatz/PadClimbs.lean) and
[Mathlib proofs](lean-mathlib/README.md#the-share-of-high-starts)
passed replay. The cumulative receipts cover 573 core and
1,147 Mathlib queries.

### Exact counts for fixed falls

After [the proportion bound](https://github.com/vkuncak/collatz/commit/6672324717d1e2609581c6b3a3b3d4bd887ae55d),
[the exact counting theorem](research_report/fixed_falls.md)
settles the question for fixed $d$. For $(t+1)$-bit starts
at $t=h+d$ with $d$ falls, the number of different heights
and the full multiplicity histogram are polynomials in $h$
from $(d+1)^2(d+2)$ onward. [Chapter 16](lean/book/Chapter16.html)
explains the carry test and stability in every long block.
[Lean and Mathlib](lean-mathlib/README.md#fixed-fall-counts)
passed replay. The receipts cover 619 and 1,183 queries.

### The last step

After the [polynomial proof](https://github.com/vkuncak/collatz/commit/7d167105a5eb0bb72d584357256518e3d2e27bf9),
the [last-step correction](research_report/last_step_counts.md)
gives a bound for every $d\ge1,h\ge0$ with a complete equality
criterion. The [two-fall histogram](lean-mathlib/CollatzAnalysis/DoubleHeights.lean)
is formal. One core module and three Mathlib modules passed
replay. Updated receipts cover 636 and 1,209 queries.

### One degree per four additional falls

The [last-step recurrence](https://github.com/vkuncak/collatz/commit/86842e3ac2038737775e72f2ba7bc9a2bfb8fb1b)
led to the [exact degree](research_report/loop_spacing.md)
$\lfloor(d-2)/4\rfloor$ for the intersection at $d\ge2$.
A pair of histories has at most one more loop than this.
[Lean proves](lean-mathlib/README.md#the-distance-between-loops)
the four-unit separation, a transition attaining that spacing
and the uniform witness bound. Two core and five Mathlib
modules passed replay. Receipts cover 660 and 1,250 queries.
The independent generating functions match direct iteration
on 99 layers through 16 steps.

### Exact degree formalized

The [loop argument](https://github.com/vkuncak/collatz/commit/19b9ac777ce5923adaf3c578c74fb7d8e422251a)
is now complete in Lean. [IntersectionDegree](lean-mathlib/CollatzAnalysis/IntersectionDegree.lean)
proves that the shared height count with $b+2$ falls and
$1+(b+3)^2(b+4)+n$ rises is a polynomial in $n$ of degree
$\lfloor b/4\rfloor$ with positive leading coefficient.
See the [formal proof map](research_report/loop_spacing.md#verification-in-lean).
Five new Mathlib modules passed replay. The receipts
cover 660 core and 1,286 Mathlib queries.

### Comparing the layers

After the [degree proof](https://github.com/vkuncak/collatz/commit/11cb65470a4826e543d0da9de62d4a8979a97575)
and its [Pages check](https://github.com/vkuncak/collatz/actions/runs/49339732623),
the [comparison theorem](research_report/shortfall.md) gives
a sharp layer threshold $\lceil4j/3\rceil$. For $d\ge4$ the
shortfall from the binomial bound has eventual degree $d-3$
and leading coefficient $1/(d-3)!$. Its lower bound with
the same leading term works from the third rise. One core
module and four Mathlib modules passed replay. The receipts
cover 675 core and 1,309 Mathlib queries.

After [the layer comparison](https://github.com/vkuncak/collatz/commit/fb84357acd2544bb479b9d175dcd7f85972d4169)
and its [Pages check](https://github.com/vkuncak/collatz/actions/runs/49341919338),
the [whole threshold](research_report/high_losses.md) has
relative loss asymptotic to $d/t$ for fixed $d\ge2$, with
a correction to the binomial prediction of relative order
$t^{-3}$ for $d\ge4$. One core and three Mathlib modules
passed replay with 677 and 1,346 axiom queries in the two
receipts. [Chapter 17](lean/book/Chapter17.html) gives the
example at $t=16$.

After the [loss formula](https://github.com/vkuncak/collatz/commit/7d757f82a1b9658fb8bb47524274c0aa44e7c961)
and its [Pages check](https://github.com/vkuncak/collatz/actions/runs/49345111633),
[the odd-start theorem](research_report/six_exceptions.md)
classifies all missing heights in a positive aligned block.
At $t\ge1$ their number is $\min(t,6)$. Every word with
at least five falls and two rises has an odd representative
of the same height, fall count and block, even in block
zero. Four core modules and one Mathlib module passed
replay with 721 and 1,357 axiom queries respectively
in the cumulative receipts.

After the [six exceptions](https://github.com/vkuncak/collatz/commit/ff53b4fa70a03fbcd91bdf5e99432e640713fe99)
and the [Pages check](https://github.com/vkuncak/collatz/actions/runs/49348870601),
[the initial block](research_report/three_exceptions.md)
loses exactly three positive values from time five on.
An odd start reaching $-1\bmod9$ after at least four
steps either ended in a rise or had four final falls.
The two core modules and one Mathlib module passed replay.
The cumulative receipts cover 750 and 1,362 queries.

After [the first-block proof](https://github.com/vkuncak/collatz/commit/539586dd3a00983491a16634fa0aa79a38cf9b2b)
and its [Pages check](https://github.com/vkuncak/collatz/actions/runs/49350615595),
[exact inverse costs](research_report/inverse_lengths.md)
for $h\ge2$ rises from odd starts have no gaps after the
minimum except exactly delays one and three for two target
classes. [Chapter 18](lean/book/Chapter18.html) proves the
same result for total divisions in the odd-to-odd map.
Four new modules passed core replay. There are 795 clock
queries in the core receipt. The $4h$ bound uses Alhawarat
and Schimmelpfennig's proof of Theorem 3.1.

After [the odd-source result](https://github.com/vkuncak/collatz/commit/622e4ab1709a7c305ae9e9987e504161d1b7da62)
and [its Pages check](https://github.com/vkuncak/collatz/actions/runs/49353359794),
the [coprimality condition](research_report/inverse_lengths.md#exact-costs-with-a-coprime-odd-source)
leaves only six costs to test from the first odd arrival
for $h\ge3$, or ten for $h=2$. Both bounds are sharp even
relative to the coprime minimum. After a successful cost
the delay five fails only in two classes modulo $3^{h+1}$
at depth at least three. Two new modules passed core replay.
There are 829 core and 1,362 Mathlib queries in the receipts.
The proof changes only the prefix through the third rise.

The [sharp six-step bound](https://github.com/vkuncak/collatz/commit/fc50bd3a07a0076ebc50f8cf896deb197e3a10a3)
passed its [Pages check](https://github.com/vkuncak/collatz/actions/runs/49356343221).
[Binary extensions](research_report/binary_delays.md)
can preserve the high bits of each shortest odd source
and each strict record winner. The same Hercher merger
used in the landing argument supplies the next possible
source. A late strict record winner always takes a rise
after its first fall. For every even delay from six
onwards its extensions cover all residues modulo three.
The extra tests distinguish the shortest-time hypothesis
from the record hypothesis. The four modules passed core
replay. The clock receipts now cover 877 and 1,362 queries.

### Comparing all arrival times

[The record checkpoint](https://github.com/vkuncak/collatz/commit/6df183b71b38d4a9ed8cf1c37e67aa299038c4a1)
passed its [Pages check](https://github.com/vkuncak/collatz/actions/runs/49360199014).
[The multiplier order](research_report/multiplier_order.md)
uses the same high-arc estimate to select one representative
per escaping component after resolving ties. See the
comparison to Alhawarat and Schimmelpfennig in the report.
[Chapter 19](lean/book/Chapter19.html) gives two equivalent
tests for boundedness, each determined on a finite prefix
by its parity word. The test with tie breaking is the
asymptotic selection of rStation 167. The six modules
passed core replay. The clock receipts cover 951 core and
1,362 Mathlib queries.

[The multiplier test](https://github.com/vkuncak/collatz/commit/776b8fb201cf1242cae38150c2ffa3e18e7aae93)
passed its [Pages check](https://github.com/vkuncak/collatz/actions/runs/49365968550).
For fair bits the target polynomial refinement already follows
from rStation 178, Theorem 1 and a ballot upper bound. The
[comparison](research_report/surviving_words.md#comparison-with-the-unweighted-count-nolean)
uses those estimates explicitly.

The new [bias threshold](research_report/surviving_words.md)
is unconditional. Exactly above $p=\log_3 2$ a positive mass
wins. At $p=9/10$ that mass is the limiting share of squared
heights retained without repetition at one time. See
[Chapter 19](lean/book/Chapter19.html) and [the guide](guide/surviving_words.md).
Two core and eight Mathlib modules passed kernel replay.
The clock receipts cover 965 core and 1,451 Mathlib queries.

[The threshold and limiting share](https://github.com/vkuncak/collatz/commit/3ed6e897c7c67384bbda3a9a36575ba63a465a23)
passed the [Pages check](https://github.com/vkuncak/collatz/actions/runs/49371513976).
The [first-meeting theorem](research_report/late_rivals.md)
gives a uniform exponential estimate at positive drift.
It uses two remaining rise counts and the signed offset.
See [the guide](guide/late_rivals.md) and [the finite checks](research_directions/isolated-peaks-2026-12-14/first_pairs.txt).
The core changes and six analysis modules passed replay.
The clock receipts cover 985 core and 1,502 Mathlib queries.

[The first-meeting estimate](https://github.com/vkuncak/collatz/commit/f1178a9c9e57410dd2ddb1a48e202204ad682bd4)
passed its [Pages check](https://github.com/vkuncak/collatz/actions/runs/49375674099).
The [transfer](research_report/late_rivals.md#from-first-meetings-to-first-losses)
now has an unconditional Lean proof, including the analytic
extension and failure of analyticity through the threshold.
The [integer approximation](lean/Collatz/WinningMass.lean)
and [accuracy theorem](lean-mathlib/CollatzAnalysis/WinningBits.lean)
give a computable modulus at odds nine to one. Its size
precludes running the full program. Only the four-step
numerator is evaluated by the kernel. The core and analysis
changes passed replay. The receipts cover 988 core and 1,561
Mathlib queries.

[Chapter 20](lean/book/Chapter20.html) now has the
[critical estimate](research_report/critical_words.md) and
[guide](guide/critical_words.md). At zero drift the winning
mass has order $n^{-1/2}$ and the total winning score has
a positive limit $\Lambda$. A summable estimate for low
visits replaces the assumption of positive drift.
The new core and nine analysis modules passed replay.
The clock receipts cover 990 core and 1,611 Mathlib queries.

The [exact constant](research_report/critical_words.md#the-exact-constant)
now follows in Lean. At the threshold write $v=\log_2 3-1$ and
$c=\Lambda/\sqrt{\pi v/2}$. The winning mass satisfies
$\sqrt n W_n\to c$. Conditional on winning at $n$, survival
to $\lfloor an\rfloor$ has limiting probability $1/\sqrt a$
for $a\ge1$. The mean score divided by $\sqrt n$ among winners
tends to $\sqrt{\pi v/2}$. The [capped clock](lean/Collatz/WaitingRows.lean)
and [analysis](lean-mathlib/README.md#waiting-for-a-first-loss)
passed replay including the special case of Karamata's theorem.
There are 993 core and 1,688 Mathlib queries in the two receipts.

[Height powers](research_report/height_powers.md) give the
transition at $s_*=\log_3(1/v)<1/2$. Even square roots have
a positive limiting winning share. The new Lemma
`conditional_limit` tests only through $n-k$ with $k$ fixed,
then uses $W_{n-k}/W_n\to1$. Thus the weighted source and
endpoint each remain uniform at the threshold. See the
[guide](guide/height_powers.md) and
[proofs](lean-mathlib/README.md#powers-of-winning-heights).
After replay the two receipts cover 995 core and 1,729 Mathlib queries.

[First appearances](research_report/first_winners.md) are now
an exact test on winners for $M$ full periods. In units of
$2^{-n}$ let $B$ be the earlier profile. A winner with least
endpoint $Y$ and $h$ rises is first in copy $j$ exactly when
$MB\le Y+3^h j$. The last copy works for all winners when
$M=2^n+1$ or, under `RhinTwo`, $M=2+n^{14}$. At 19 steps
the minimum is 75. See [Chapter 21](lean/book/Chapter21.html)
and [the guide](guide/first_winners.md). The receipts now
cover 1,023 core and 1,732 Mathlib queries after replay.

[The ratio law](research_report/ratio_law.md) controls
all late changes. Set $b=B/3^h$ on winners and one elsewhere.
Then $2/3\le b\le1$ for nonempty words. Late changes have
an exponential bound at positive drift even when the winner
never loses. At most $m+1$ values carry all but exponentially
small limiting mass. See [the guide](guide/ratio_law.md)
and [Mathlib proofs](lean-mathlib/README.md#when-the-earlier-ratio-stops-changing).
The receipts now cover 1,044 core and 1,777 Mathlib queries.

[The last rows](research_report/corner_records.md) suffice to
correct either the cumulative prediction or its first date.
Their error vanishes on the normalized power scale for
$N\ge c2^n$, $c>0$. For records the approximation is dangerous.
[The guide](guide/corner_records.md) illustrates 54 permanent
errors from 27. [The analysis](lean-mathlib/README.md#partial-periods-and-hidden-records)
excludes a predicted record in its smallest table for almost
every bit length. The receipts now cover 1,086 core and 1,800
Mathlib queries.

**Other questions.** For subcritical powers use the centered score
and the estimates in [the fair-bit comparison](research_report/surviving_words.md#comparison-with-the-unweighted-count-nolean).
Stop the exponential average after $n$ to get a Laplace
transform for the conditional score. At the threshold, is there a corner? Compare the slope of
the infinite-time limit with the limiting slope of the finite
polynomials. Control late first meetings uniformly in the bias
using the two aligned parity streams.
Try using the same pair weight on neighboring heights. Keep
bias and actual integer sampling distinct.
Can the high-arc correction bound
force every new height to be reached in minimum time at
its rise count, even when all possible source sizes
compete? What does this say about permanent winners?
Try prescribing more ternary digits while retaining the
leading bits of a record. Then return to the loss formula with a growing fall budget. When $d\ge5$ and $h\ge2$, count
collisions just among odd starts. Try pairing prefixes
$10100\,1^s01$ and $1100\,1^{s+1}00$.
Keep the question about
the lower entropy band separate. Late changes of the earlier
ratio are now controlled. Revisit the joint law of discovery
time and height after treating the total.
No successive refinement of one constant is in progress.

## 14 December 2026 · Which columns matter?

The user merged [#70](https://github.com/vkuncak/collatz/pull/70)
at `b19c8409f41b87383ae81c9eac0959190d7f3d10`. The lead verified ancestry and tree
equality with `21b63c8f35847be11d01bd8dd8670abf0c7c18ab`. That head passed
[Pages](https://github.com/vkuncak/collatz/actions/runs/49294315791).
All 22 files from the [deployment](https://github.com/vkuncak/collatz/actions/runs/49295498083)
matched the reviewed sources, including the preceding PDF.
The single active research branch `research/power-clocks-2026-12-14`
starts from the merge of #70. No other heads were imported.
The lead owns [the investigation](research_directions/power-clocks-2026-12-14/README.md),
proofs, guide, report and book. [The discovery law](research_report/fall_clock.md#three-laws-for-the-same-discovery-time)
now covers all nonnegative real powers of the entries. With
$N\ge2^t$ and a time cut well inside the table, weighting below
power one puts almost everything on the initial side, weighting
above one puts almost everything on the final side and at one
the limiting share is the time fraction. This uses first
discoveries. A small set of extremes cannot account for the
total in the large power regime, even if we are allowed to pick
it after seeing the table. See [the worked example](lean/Collatz/PowerSample.lean),
[the eight Mathlib modules](lean-mathlib/README.md#which-columns-matter)
and [the checks on 275 cases](research_directions/power-clocks-2026-12-14/powers.txt).

**Priority reassessment.** The geometric estimates give the
scale of the power sums and their time distribution. Determine
where in height those same contributions come from. Varying
the power slightly should give an exponential estimate on both
sides of a predicted log height. Compare the number of entries
needed to carry a fixed share of each total with the sizes of
the high lists already counted. Keep the existence of a limiting
normalized square sum separate. No constant refinement sequence
is active.

[PR #71](https://github.com/vkuncak/collatz/pull/71) opened at
`c89821070195b279b2f091763f8d5371263b56d9`. The [Pages check](https://github.com/vkuncak/collatz/actions/runs/49297816327)
passed. The print fallback includes Chapter 14 and links to
the sources at this revision.

[The print update](https://github.com/vkuncak/collatz/commit/1638b13ca4ea540530e9d1cc3026c52a9caee4d3)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49299083674).
The [new proof](research_report/power_limit.md) gives an actual positive
limit for all fixed powers above one. At $N=2^t$ the sum
of distinct squares divided by $10^t$ converges. Moving the
deadline back by $d$ with the same starts leaves fraction
$(4/5)^d$ in the limit. The joint law separates the time left
from normal fluctuations in log height. [Priority and coverage](lean/Collatz/PrefixOrder.lean)
and the [digit calculation](lean/Collatz/SourceDigits.lean)
have Lean proofs. The full asymptotic results remain written.
The core axiom report now covers 489 declarations.
[The independent checks](research_directions/power-clocks-2026-12-14/records.txt)
compare every priority decision with set membership.

**Priority reassessment.** A word can be assigned to a value
even when a different word saw it first. Recover the real clock
by taking differences of entire tables. The biased-source
lemma uses only the elementary period for powers of three,
the parity bijection and a finite Fourier estimate. Prioritize
a Lean proof of this reusable estimate. Then test what the
new laws say about the number of entries needed to carry a
given fraction of the weight. These are distinct questions.
No sequence of constant refinements is active.

The [power limit checkpoint](https://github.com/vkuncak/collatz/commit/cd9f15a3ee671f971d276bb275edc144f2cee92e)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49301280533).
[The new interval proof](research_report/biased_sources.md)
checks the two marginal uniform limits in Lean for **arbitrary**
prescribed prefixes, plus a quantitative bound when the reader
chooses the threshold after seeing all but the final block.
[Eleven Mathlib modules](lean-mathlib/README.md#biased-parity-words)
passed kernel replay. The cumulative Mathlib audit now has
937 queries. The joint statement with the standardized rise
count remains a written proof. [The hashing comparison](research_report/biased_sources.md#what-we-reuse)
explains what transfers from the earlier count of successful
lengths.

**Priority reassessment.** The finite estimate gives relative
precision on intervals shrinking as a small power of time.
To transfer this to distinct powers at narrower widths,
estimate the chance of a late competitor under the biased
word law. A competitor with the same final bit should be
testable one letter earlier. With different final bits,
compare the two source paths as functions of the same random
input. Every parity disagreement changes the relative
likelihood under a bias. See whether this gives quantitative
control of the new competitors. In parallel as a mathematical
goal, use the uniform laws for the Lean proof of the distinct
power limit. No constant refinement sequence is active.

[The uniform laws](https://github.com/vkuncak/collatz/commit/9a4655076f572c194dfbcf0df75fe3e12bc20a36)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49305970999).

### Neighboring heights

[The product theorem](research_report/neighbor_heights.md) and
[Chapter 15](lean/book/chapter15.json) use all starts below $2^t$
and a **single** column at time $t$. For fixed $d\ge0$ the sum
of products of heights at starts $x,x+d$ divided by the sum of
squares tends to the probability $\rho(d)$ of a balanced
meeting under independent rise choices with probability $9/10$.
The second start can lie outside the interval. The ratio of
adjacent squared differences to squares tends to $2(1-\rho(1))$.
Almost all neighboring outputs agree by the earlier written
density theorem. The rare disagreements matter greatly by
height. The product and difference limits have Lean proofs,
including $0.009\le\rho(1)\le0.128$. The [integer calculation](research_directions/power-clocks-2026-12-14/neighbors.txt)
gives $0.099050\le\rho(1)\le0.099257$ [NoLean].
The two refreshed audits cover 510 core and 1,011 Mathlib
axiom queries. These results concern correlations across rows
and give no new descent bound.

**Priority reassessment.** Study the dependence on the gap.
Can a single row meet many different neighbors under this bias?
A bound on the sum over gaps would tell us whether large heights
typically occur in groups. Also use the loss at disagreements
to control competitors arriving late in the distinct power
calculation. Keep the question about actual heights separate
from one about slope factors. No constant refinement sequence
is active.

[The product and difference checkpoint](https://github.com/vkuncak/collatz/commit/2cfcd24a4d52e0d8445ba1fa8b723dd04adfafba)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49311976772).

### One bound for a whole window

[The sum over all positive gaps](research_report/neighbor_heights.md#how-much-can-all-the-gaps-contribute)
is at most $296/625<1/2$. The weighted sum with weights
$2d-1$ is at most $3/2$ and $d^2\rho(d)\le3/2$. The shifted
correction from the coordinated climbs, divided by the slope
numerator, bounds every matching gap to the right. The first
two moments and rounding down give the strict saving.
For a row sampled by the central square, the limits of the
tests for equality and for exceeding a fixed fraction are
the same. Thus eventually more than $1/20$ of the squared
height comes from centers larger by **any fixed factor** than
every other position in **any fixed finite window**. Also,
every nonzero fixed linear combination of distinct shifts
retains the $10^t$ order for the sum of squares.
[The Mathlib proofs](lean-mathlib/README.md#sums-over-gaps-and-isolated-heights)
and [Chapter 15 examples](lean/Collatz/HeightFilters.lean)
passed kernel replay. The cumulative audits cover 518 core
and 1,069 Mathlib queries.

**Priority reassessment.** Does isolation still give many
distinct heights? Try keeping centers whose scaled correction
is bounded by the window radius. Then two witnesses to the
same height with the same rise count cannot both survive.
A lower cutoff on the endpoint fraction also limits the
possible rise counts per height. Use the square-weighted
rise distribution to locate those heights and count them.
Return to the problem of late competitors for the power
limit after this comparison. No constant refinement sequence
is active.

### Review boundary for [#71](https://github.com/vkuncak/collatz/pull/71)

The user requested a mergeable edition and a separate PR
for subsequent work. The last research revision
[a047494](https://github.com/vkuncak/collatz/commit/a0474947aa936182228277c1874af9b17b2077c1)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49315582380).
The 15-chapter HTML edition has 275 results by question,
872 registered statements and 263 exact matches to Lean
lesson sources. The 507-page PDF links to this revision.
The contents and the list of register topics each fit on one
page. The fallback passed its source fingerprint check with
338 bookmarks, 2,677 internal links and 5,251 external links.
Kernel replay of all 12 changed core modules and 36 changed
Mathlib modules relative to #70 passed, with Mathlib checked
in batches of six. Both axiom reports matched the committed
files. Keep HTML and Lean authoritative. Record the merge and the next
research baseline when verified. Keep the distinct-height
argument on the next PR.

## 14 December 2026 · How many high values appear by a deadline?

The user merged [#69](https://github.com/vkuncak/collatz/pull/69)
at `3ab35dea67da280c0ed7629c95f80444d49ea7bd`. The lead verified
ancestry and tree equality with the published head
`997bf6d5aafd8aca9e758e2e417e01659409fd33`.
[Pages deployed the 13-chapter edition](https://github.com/vkuncak/collatz/actions/runs/49263522908).
The #70 research branch `research/height-front-2026-12-14`
started at this merge and is now inactive. No other heads were imported.

The [new investigation](research_directions/height-front-2026-12-14/README.md)
asks whether the transition for the inverse search survives
when the cutoff and time increase together. Keep one count
per distinct value in the table, including time zero. Compare
this with the *sum* of the distinct values and the weight of
the states discovered in the last column. Keep the maximum
for a single exceptional source separate. No sequence of
constant refinements is in progress.

[The binomial comparison](research_report/fall_clock.md#what-lean-needs-from-the-binomial-law)
now has a Lean proof. The two profile statistics have the
same transition under the classical binomial limit as an
explicit hypothesis. See [the four modules and commands](lean-mathlib/README.md#the-transition-at-a-growing-height)
and [787 checked statements](lean-mathlib/clock_verification.txt)
including the preceding development.

[PR #70](https://github.com/vkuncak/collatz/pull/70) opened at
`46b4dee6b1a0abf49f2bfedbd5370f3dec7dce1c` and passed the
[Pages check](https://github.com/vkuncak/collatz/actions/runs/49264183342).
All 21 files deployed from #69 matched the reviewed sources.

[The finite comparison](research_report/fall_clock.md#high-values-in-an-actual-table)
now answers Chapter 13's question for $N=2^t$ and more generally
when $2^t=o(N\sqrt{t+1})$. [RootPath](lean/Collatz/RootPath.lean)
and the seven new [Mathlib modules](lean-mathlib/README.md#estimates-for-the-actual-table)
passed kernel replay. The [core checks](lean/fall_clock_verification.txt)
now cover 471 statements. At the center the count above or at
$27^n$ from $16^n$ starts through $4n$ steps grows as
$(K/2)(256/27)^n$. The [Pages check](https://github.com/vkuncak/collatz/actions/runs/49267767844)
passed at `0d0a8dc791ec42abe4c69a50b3c9897dbb831fe1`.

The [pairing argument](research_report/fall_clock.md#a-direct-proof-at-the-center)
proves the midpoint input unconditionally. The [law for sums](research_report/fall_clock.md#almost-all-the-values-carry-half-the-sum)
uses only the outer estimates and gives a second answer to
what a high table looks like. Equal fractions of the log
height interval carry equal shares of the sum. The mean of
the very high values loses both unknown constants. See
[the Mathlib checks](lean-mathlib/README.md#how-the-sum-is-distributed).

[The sum laws](https://github.com/vkuncak/collatz/commit/e44404164c5b2a5012ea3a810b7893e91083a699)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49271264905).
The gains of $Q_i/2$ are indeed nonincreasing. Transporting both
sides works. See [the one-step proof](research_report/fall_clock.md#a-distribution-for-one-column)
and [the joint law](research_report/fall_clock.md#a-different-cut-at-each-step).
The weight at a single discovery time becomes asymptotically
binomial on the log scale with sufficiently many starts. Averaging
the absolute errors permits even $2^t=o(tN)$. [The integer test](lean-mathlib/CollatzAnalysis/OwnHeight.lean)
keeps half the sum and splits that half evenly across discovery times.

[The moving cutoff](https://github.com/vkuncak/collatz/commit/64ed9ddf1deb4dc960e6ae9f1b440e8e529560f4)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49274355421).
The [comparison of cuts](research_report/fall_clock.md#predicting-height-from-discovery-time)
now gives the predicted bound on disagreement. The moving test
also has a stronger property. Even the best rule choosing one
answer per discovery time misses half the weight in the limit.
See [the Lean statements](lean-mathlib/README.md#prediction-from-the-discovery-time).
The [leading asymptotic](research_report/fall_clock.md#the-best-time-rule-for-a-fixed-cut)
for the fixed cut initially used the normal limit outside Lean.
The later calculation below supersedes this dependency.

**Priority reassessment.** These results describe sampling with
probability proportional to height. Contrast the distribution
of early discoveries by count. Consider higher powers of height,
which could emphasize the last few columns and connect to the
separate maximum problem. The exact last step of a single binary
period is still delicate because of integer rounding. No sequence
of constant refinements is in progress.

[Four equal shares](https://github.com/vkuncak/collatz/commit/0512cc761b22e7c59c6211a46ca5911671d9f694)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49276518469).
[Chapter 14](lean/book/Chapter14.html) now answers the upper-end
question. The [four largest entries](research_report/fall_clock.md#the-last-three-entries-of-one-row)
are exact. Lower the target to $b3^h$ for $b2^{m+1}$ starts and
$m+1$ steps. For $h/m$ bounded above three quarters, the count is
within constant factors of $b\binom mh$ uniformly to the very top.
The [Lean bounds on the time](lean-mathlib/CollatzAnalysis/NearMaximum.lean)
give a fixed number of final columns for any prescribed fraction
below one. See [the exact examples](research_directions/height-front-2026-12-14/near.txt).

**Priority reassessment.** Compare count and time at exactly
three quarters with the region above it. The center seems to
require a square-root number of columns. Try to prove the
contrast in Lean using the already checked mass recurrence.
Then ask how these different scales affect the sum of squares
of the actual distinct values. No sequence of improvements to
a constant is in progress.

[The high count](https://github.com/vkuncak/collatz/commit/1367fef405c74189e6bb97144459a861503f51c6)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49281175548).
The [center](research_report/fall_clock.md#how-the-two-regions-meet)
has both square roots. There are order $\sqrt n$ more values
relative to the binomial comparison, and [each fixed percentile](research_report/fall_clock.md#every-fixed-percentile-needs-a-square-root-of-time)
lies order $\sqrt n$ columns from the deadline. [The clock lemma](lean-mathlib/CollatzAnalysis/Reindex.lean)
works with repetitions and reversals. [Early and late](research_report/fall_clock.md#equal-counts-with-unequal-sums)
values at least $432^n$ have the same limiting tail at every
fixed factor but completely different shares of the sum.

**Priority reassessment.** The outstanding point in this comparison
is how the early sum escapes all fixed multiples of the height.
Test the order of the group means. Compare actual counts, sums
and higher powers without forgetting that the last column of
a single period can depend on the first representative. No time
has been spent on successive constant refinements.

[The center clock](https://github.com/vkuncak/collatz/commit/ee9358cad925731f1101394cf38da647fff311e0)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49283972711).
[Raising the cutoff](research_report/fall_clock.md#raising-the-cutoff-in-both-groups)
and [charging many heights](lean-mathlib/CollatzAnalysis/DyadicTally.lean)
prove the early and late mean orders $\sqrt n$ and $n$ in
units of $432^n$. The [walk calculation](research_report/fall_clock.md#occupation-times-from-one-endpoint)
can replace the integral in the prediction question. It reduces
a whole sum of tail probabilities to one terminal excess with
bounded error after multiplying the sum by the drift.

**Priority reassessment.** Check whether the comparison of
first appearances with binomial probabilities still works on
the smaller scale of the early sum. A uniform per-column error
going to zero suffices near the middle if the tails can be
summed. Then compare higher powers of height with both of these
sampling rules. This changes the question from fitting a bound
to explaining which parts of the table contribute. No sequence
of constant refinements is in progress.

[The group means](https://github.com/vkuncak/collatz/commit/017b8be14ce7a7cf9d7e4ee04249e38f4fb65174)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49286618385).
[Two endpoints](research_report/fall_clock.md#two-endpoints-price-a-prediction)
determine the leading cost for both the simple time forecast
and the optimum. The [moving center lemma](lean-mathlib/CollatzAnalysis/NarrowBand.lean)
gives a reusable passage from small individual errors to a
square-root scale sum. [StirlingCenter](lean-mathlib/CollatzAnalysis/StirlingCenter.lean)
proves both the interior prediction limit and the precise mean
of all values at least $Ne^{\gamma t}$, including the earlier
group at $432^n$. No normal approximation enters either proof.
The other offset laws retain their earlier status.

**Priority reassessment.** Compare the mean high value just
computed with the mean number of unused steps at first discovery
of a high entry. The two quantities may agree to leading order
after scaling by the cutoff and the drift. This tests a direct
relation between height and time. Then try weighting by the
square. No succession of constant improvements is in progress.

[The prediction cost](https://github.com/vkuncak/collatz/commit/30fcda04c895d807d1d3f688c5eb12dc49a586c4)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49289845322).
[Height and the time left](research_report/fall_clock.md#height-and-the-time-left)
now gives the ratio of two means on the same high list for every
cutoff with $X/N\to\infty$ up through any fixed number of
square-root widths above the center on the log scale. The mean
time left at the center is also determined. All three results
and [the contrasting example](lean/Collatz/TimeAndHeight.lean)
of the top three entries have Lean proofs.

**Priority reassessment.** Squaring the entries asks which
parts of the table support an entirely different average.
Try to prove bounds for the actual table over a single binary
period by counting disjoint slots, with all words giving an
upper bound. Compare first appearances with all occurrences.
The normal limit away from the center is a separate verification
question. No constant refinement sequence is in progress.

## 14 December 2026 · Height and iteration depth

The user merged [#68](https://github.com/vkuncak/collatz/pull/68)
at `38305f52dd247fde3037661d952021aad1d84ec5`. Its tree agrees
with `6fb13e12739584831f10ee6bf1440966ddc25221`.
The [Pages deployment](https://github.com/vkuncak/collatz/actions/runs/49219655829)
succeeded. New work starts from that merge on
`research/fall-clock-2026-12-14`. The previous branch is inactive.

Compare $M(k,t)$ with the height and elapsed time at a fixed
number of falls. Use exact samples of the shortcut path. The two
extrema can occur at different starts. The immediate research
question is which lengths admit many coordinated climbs and how
the attainable time for a given fall budget controls record heights.
This is a change of question from successive period estimates.
No sequence of constant refinements is in progress.

[PR #69](https://github.com/vkuncak/collatz/pull/69) is the book and
research checkpoint. Keep further research on a new branch.
[Chapter 13](lean/book/Chapter13.html) introduces first arrivals
and the height distribution. Two small tables in
[HeightTable](lean/Collatz/HeightTable.lean) give a quick entry
point after [the original maximum](lean/Collatz/FixedTime.lean).
See the
[fall-clock guide](guide/fall_clock.md), [report](research_report/fall_clock.md)
and [tables](research_directions/fall-clock-2026-12-14/README.md).
Forty-six core modules including `ClockExamples` and `TwoLandings` passed
kernel replay, including 422 [axiom checks](lean/fall_clock_verification.txt).
The highest peak with $b+3\le k$ occurs in the final two possible
times. For $3b<2^{k+1}$ a target first possible with $b$ falls can
be reached with that count at its earliest possible time. Keep
this separate from the height at a fixed landing depth. In
particular $F^2(83+128\mathbb N_0)=\mathbb N_0$. The size
restriction on an initial source still matters.

The [time envelope](research_report/fall_clock.md#a-time-estimate-for-height-at-every-deadline)
bounds the running maximum from just the latest times $S_j(k)$ at
every deadline. For $k\ge500$, Lean proves the bound, simultaneous
minima at all budgets, and the two-time rule at new peak records.
The earlier written simple-path estimate lowers this threshold
to 71 bits. [The exponent criterion](research_report/fall_clock.md#the-exponent-question-in-terms-of-time-nolean)
uses the surplus $S_j(k)-k-\rho j$ with $\rho=\log_{3/2}3$.
Study how $S_j$ grows for a fixed band as well as across bands.
There is no ongoing attempt to lower either threshold.

[Terminal results](research_report/fall_clock.md#a-finite-convergence-certificate-for-a-band)
now characterize convergence of a band by one low $S_b$ and by
eventual increments of two. Two neighboring entries test whether a
single start maximizes the number of falls and the final excess of
rises over falls. [Counts](research_directions/fall-clock-2026-12-14/terminal.txt)
agree through 28 bits. The shifted interval $[325,650)$ is a
kernel-checked counterexample to the wider claim.

When the compressed maximum first becomes one at tick $n\ge2$,
the longest time to one equals $S_{n-2}+2$ under the explicit
residue limit $4/3$. [Read its proof and external input](research_directions/fall-clock-2026-12-14/RESIDUE.md)
before using it. A high-segment bound was derived to reach that
ordering threshold. Work on the numerical threshold stopped after
about ten minutes, well within the two-hour rule.

The [three cases](research_report/fall_clock.md#reading-cycles-and-escape-from-times-alone)
are now formal. In a bounded band the latest times eventually
follow an actual lap with maximal steps per fall. An escaping
band has multipliers tending to infinity. The
[218 Mathlib results](lean-mathlib/clock_verification.txt)
include a uniform log correction and a test of eventual repetition by
a single low multiplier. These use no external computation.

[Order, height and peak time](research_report/fall_clock.md#the-cost-of-the-order-of-a-word)
now fit together. The unweighted distance $d$ from $1^*0^*$
controls the loss in the joint bound from both endpoints.
[OneClimb](lean/Collatz/OneClimb.lean) classifies equality on
a path to 1. The weighted cost $\delta$ at the maximum
multiplier approximates the log height up to the residue,
with an unconditional uniform constant through the first peak.
Both scores compose across ticks. Sharpness examples for
variable endpoints are written proofs.

[Order on high segments](research_report/fall_clock.md#when-the-word-orders-every-pair)
now follows from the same power gaps. In the band record problem
one integer counter candidate per start per block suffices.
Use blocks of $2^{33}$ steps for $k\ge64$ or 114,208,327,603
for $k\ge71$. An integer determinant gives blocks of length
$\sqrt N$ at arbitrarily large dyadic floors $N$ without an
external logarithm estimate. The first-drop threshold under
Rozier and Terracol's small-start input overlaps Gurwell.
See [the comparison](research_report/fall_clock.md#where-this-fits-in-the-literature).

[One counter works for all bit lengths](research_report/fall_clock.md#one-counter-for-all-bands).
Use blocks of at most 2,500 steps with no external table.
For 19–63 bits, $2^{33}$ also works assuming the reported
delay record. The [separate native check](lean-mathlib/score_native_verification.txt)
supplies only the bands below 19 bits.

The [search by deadline](research_report/fall_clock.md#a-list-for-all-later-records)
uses the exact gap to the negative trajectory to eliminate starts.
The prefix list for all late records coincides with the Chapter 7
change set, proved in [Active](lean-mathlib/CollatzAnalysis/Active.lean)
without external or native input. [SixtyFour](lean/Collatz/SixtyFour.lean)
gives the exact maximum through step 73 over 64-bit starts. The
[64-bit axiom check](lean/record64_verification.txt) isolates the
native upper certificate from the single witness. All these
maxima use the unchanged map $T$. Reproduce the independent
calculations with [records.py](research_directions/fall-clock-2026-12-14/records.py).

[First arrivals](research_report/fall_clock.md#first-arrivals-above-a-band)
relate the size of the set visited to its height. The first $k$
values staying above the band give the same order of magnitude
as the active-word count, before deduplicating. For every fixed
starting interval, the eventual number of new states per step
counts escaping tails and is the same on all three clocks.
[The finite table](research_directions/fall-clock-2026-12-14/frontier.txt)
suggests about 59 distinct extra shortcut states per 100 starts.

[The limit law](research_report/fall_clock.md#a-limit-law-for-the-union-of-growing-columns)
answers the growing-window question. For every $N,h\to\infty$
with $h^{20}/N\to0$, the number of distinct shortcut values per
start tends to the same computable constant. Average the largest
inverse multiplier over one ternary period at fixed time.
Use the active-word bound on all later discoveries. The
[limit](lean-mathlib/CollatzAnalysis/VolumeLimit.lean) also
applies below each fixed rational multiple of the cutoff.

[An exact check](lean/Collatz/TernaryProfile.lean) compresses
the 12-step profile to 923 leaves. The limiting count per start
satisfies $3/2<C\le2$. At heights of $sN$ and above there are asymptotically
at most $1/s$ distinct states per start for each fixed rational
$s>0$. See [the height bound](research_report/fall_clock.md#how-many-states-reach-very-high-levels).

[Two scaled tails](research_report/fall_clock.md#two-tails-with-one-coefficient)
have a common limiting coefficient $K$ in $[0,1]$, with the
starting-size limit taken first. The proof uses a general
two-shift criterion. The fixed-time profile need not model
the maximum when the threshold grows with the cutoff.

[The positive lower bound](research_report/fall_clock.md#why-the-common-coefficient-is-positive)
uses disjoint ternary classes at a common multiplier scale.
[The Lean proof](lean-mathlib/CollatzAnalysis/PositiveTail.lean)
gives $K\ge1/4000$. It combines [same-count separation](lean/Collatz/WordCredit.lean)
with the exclusion between different rise counts and averaging.

[The time scale](research_report/fall_clock.md#the-time-needed-to-see-a-high-state)
is $\log s\sim\gamma t$ with $\gamma=(3/4)\log3-\log2$.
The two sides are formal at distances much larger than
$\sqrt t$. A [separate proof](research_report/fall_clock.md#the-normal-transition-between-the-two-regimes-nolean)
gives a normal transition on the intervening scale. This is a
profile theorem. Transfer it to actual starting intervals
when the threshold and deadline vary together. Compare
the sum of all distinct destinations with the sum contributed
by one new layer.
Also investigate the compressed clocks. Distinguish
a fixed shortcut budget with marked states from a fixed
number of actual jumps. Keep these questions separate from
counting the full infinite union.

[Reassessment and next questions](research_directions/fall-clock-2026-12-14/PRIORITIES.md)
separate how to choose candidate starts, what forces the length
of a high segment and what excludes eventual escape. No sequence
of improvements to one constant is active.

## Reading, resuming and publishing

Start with [Collatz in Lean](https://vkuncak.github.io/collatz/).
The [extended research map](historical/first-public-edition.md) preserves
the first edition's reading order, earlier targets and
[verification commands](historical/first-public-edition.md#verify).
For current work use the [guide](guide/README.md), [report](research_report/README.md)
and [agent instructions](AGENTS.md). In particular, preserve the original
smaller-source target in the `20 mod 27` induction and test the
`v_3(x−20)=17` family even when a density estimate improves.

[PR #66](https://github.com/vkuncak/collatz/pull/66) adds the
[Pages workflow](.github/workflows/pages.yml). Follow the
[staging and verification steps](lean/book/README.md#github-pages)
when updating the book. Run the [Lean checks](lean/README.md) for
mathematical changes and `python3 tools/check_historical.py` for
the relocated files. Three earlier validators compare entire snapshots.
Replay each in a separate checkout at the indicated commit with full
history, including the archived branch heads for the consolidation.

| Snapshot | Command from that checkout's root |
|---|---|
| [Guide](https://github.com/vkuncak/collatz/tree/9f48e049886188959f43baecd367dd60c5f99a31) | `python3 guide/validate.py` |
| [Report](https://github.com/vkuncak/collatz/tree/fd7a73bc099b11c8e57a134a18887daa99a6d1e4) | `python3 research_report/check_sources.py` |
| [Consolidation](https://github.com/vkuncak/collatz/tree/95abeae77084b9ba9130c5ee426ea4e5318d18b1) | `python3 tools/check_consolidation.py` |

All three passed at those revisions. Later Lean edits and report
editions change the recorded hashes. Preserve the original manifests.

## 13 December 2026 · Checking the landing-period argument

The user merged [#67](https://github.com/vkuncak/collatz/pull/67) through
`8217b31b4b9b532fe2eade1b7fb41abb1b2d54e3`. The lead verified ancestry and
tree equality with `84cfd6f30df27ed0b1b55514ad706bba867c501c`.
The [deployment](https://github.com/vkuncak/collatz/actions/runs/49175413621)
succeeded. All 20 live files matched, including the PDF. The
previous branch is inactive. The lead owns
`research/landing-window-lean-2026-12-13` from that merge, including
the Lean code, research notes, reader, report and guide. No other
branch heads were imported.

For [the period proof](research_directions/landing-period-2026-12-13/PERIOD.md) see
[the port notes and license](lean-mathlib/CollatzAnalysis/Gelfond/README.md)
and [the application](lean-mathlib/CollatzAnalysis/LandingLog.lean).
The five modules from Lee Marshall’s commit
`4c5dfafd793e408578ef41d1608aee876587e40d` and the local
application passed Lean 4.37.0-rc1 and kernel replay.
[The twelve axiom queries](lean-mathlib/landing_log_verification.txt)
show only standard Lean axioms. A separate logarithm hypothesis is
no longer needed for $J\ge96$. The full proof uses Bařina’s
verification and computations outside Lean. See the
[guide](guide/cycle_bound.md) and [report](research_report/cycle_bound.md).

[PR #68](https://github.com/vkuncak/collatz/pull/68) opened at
`62d3395bea58ab34b9b61bfa06127dec72612beb` and passed
[Pages validation](https://github.com/vkuncak/collatz/actions/runs/49176236216).
The [seven comparisons](lean-mathlib/CollatzAnalysis/Farey.lean)
use a [215-digit enclosure](lean-mathlib/CollatzAnalysis/Gelfond/Enclosure.lean)
adapted from Alick and Marshall. The two largest ranges also
[remove the power-gap hypothesis](research_directions/word-growth-2026-12-13/PAIR.md)
from [the loss over consecutive jumps](lean-mathlib/CollatzAnalysis/NoRepeat.lean).
See the [17 axiom checks](lean-mathlib/no_repeat_verification.txt).
The previous conditional statements still pass their original checks.

The unconditional power gap at
[af08a45](https://github.com/vkuncak/collatz/commit/af08a45679dad80d909a2acc7c6bbba80706cbe8)
passed [Pages validation](https://github.com/vkuncak/collatz/actions/runs/49177436967).
The [inverse tests](research_directions/word-growth-2026-12-13/INVERSE.md)
now cover a prescribed word through $t\le L+h$ or
$37t+1000\le100(L+h)$. When trimming is allowed, use the bound
of 114,208,327,603 steps for $A\ge2^{71}$. The [three possible
pairs](research_directions/landing-period-2026-12-13/COUNTS.md) count steps and
odd inputs. Keep the minimum hypothesis separate from Bařina’s
verification. See [the six modules](research_report/inverse_word.md#formal-scope)
and [the guide](guide/inverse_word.md).

[7e1d911](https://github.com/vkuncak/collatz/commit/7e1d9115a5e6d336a9fe53e089233db5b29444cc)
passed [Pages validation](https://github.com/vkuncak/collatz/actions/runs/49180554737).
The [binary windows](research_directions/landing-period-2026-12-13/PERIOD.md#what-lean-checks-for-the-finite-windows)
now have a Lean soundness proof through the restart. Of 858 roots,
48 use kernel reduction and 810 remain explicit in `Windows.Remaining`.
See [the 22 checks](lean/windows_verification.txt). Keep the large
run external. This is checkpoint [7fc45fb](https://github.com/vkuncak/collatz/commit/7fc45fbea48fc7f67d165dc0ac89453ade2cb3f4)
with [Pages build](https://github.com/vkuncak/collatz/actions/runs/49181747418).

[The sharp local correction](research_directions/landing-period-2026-12-13/SHARP.md)
bounds the relative error due to the added ones by $2/(m+1)$
and the log correction by $2/(m-1)$ before the next landing.
Both coefficients are optimal even at arbitrarily large minima.
For minimum at least $2^{71}$ and shortcut period below
539,722,056,247 this forces at least 1,060,710,159 landings.
See [guide](guide/return_charge.md), [report](research_report/return_charge.md),
`CheckAnchor` and `CheckLogCut`. All four modules passed kernel
replay. This is [4b14c91](https://github.com/vkuncak/collatz/commit/4b14c91189b35f840bd2dc3286362fa7d0819230)
with [Pages build](https://github.com/vkuncak/collatz/actions/runs/49184155340).

[Ordered cuts](research_directions/landing-period-2026-12-13/ACCOUNT.md) now give
`Lap.ninety` with a lower bound on the cycle minimum alone. The
proof of `Lap.ninety_six` adds only `Windows.Remaining`. All
periods are covered by the log reduction and three exchanges.
The transfer to `jumps`, `landing` and `indexStep` in
`Lap.periods90` and `Lap.periods96` adds `LapPeriod.Below (2^71)`.
See [core replay](lean/README.md#bounds-for-the-evaluators),
[Mathlib replay](lean-mathlib/README.md#how-many-visits),
[guide](guide/cycle_bound.md), [report](research_report/cycle_bound.md).
See [22b1d4d](https://github.com/vkuncak/collatz/commit/22b1d4d4a8cfa0129fdccca68538e9f2434c17ba) and
[Pages](https://github.com/vkuncak/collatz/actions/runs/49186791029).

[Local periods](research_directions/landing-period-2026-12-13/LOCAL.md) need
no external interval. `Lap.periods17` uses the standard Lean
axioms. `Lap.periods23` adds one native check on 385 roots.
[Guide](guide/short_periods.md), [report](research_report/local_periods.md)
and [axioms](lean-mathlib/local_periods_verification.txt)
distinguish the two. The common one-row rule and `Plan.finish`
let us bound the remaining distance instead of charging for
all the early rows. Independently, two C++ programs agree on
2,164,894 nodes. See [1901d69](https://github.com/vkuncak/collatz/commit/1901d69b5ebb0c6c531bca73de48537fcd5161bd)
and [Pages](https://github.com/vkuncak/collatz/actions/runs/49188647607).

[Sixteen rows](research_directions/landing-period-2026-12-13/ACCOUNT.md#pricing-a-sixteen-row-calculation)
give the conditional theorem `Lap.periods98`. The budget, 64
sample roots and the transfer replay in Lean. Both programs
[finished all 1,239 trees](research_directions/landing-period-2026-12-13/ACCOUNT.md#reproducing-the-check-for-98-nolean).
They agree on 1,398,234,645,602 nodes, depth at most 127 and
at most seven visits per window. The 1,175 remaining checks
and the interval below $2^{71}$ are external inputs to the
bound of 98. Use `python3 check_tables.py` in that directory
for the quick comparison, which does not rerun the search.
The [implication](https://github.com/vkuncak/collatz/commit/24868636302ba4f6200d0b703d9478966942897a)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49189855599).
The [completed calculation](https://github.com/vkuncak/collatz/commit/ecdc702c3b2435f3c255f5abc9240d46feb1f091)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49194585015).

[Counting small values](research_directions/landing-period-2026-12-13/FREQUENCY.md)
uses a shift at each position in the Halbeisen–Hungerbühler
argument. See the [guide](guide/short_values.md), [report](research_report/short_values.md),
and [axioms](lean-mathlib/grid_verification.txt). The [core](lean/README.md#counting-small-cycle-values)
and [Mathlib](lean-mathlib/README.md#counting-small-cycle-values)
modules passed kernel replay. At minimum at least $2^{71}$ a
period below 332,185,122,221 forces 176,343,254 different odd
inputs below $2^{75}$. This covers all three possible count
pairs. `Grid.sparse75` would turn additional coverage into a
larger period lower bound. It does not supply that coverage.
The next question is whether using the position of each extra
term can restrict the pair with 137,528,045,312 odd inputs.
See [f8137ce](https://github.com/vkuncak/collatz/commit/f8137cecfa89e89d186a2cab018e105a9ba7146f)
and [Pages](https://github.com/vkuncak/collatz/actions/runs/49192513702).

[Local lengths](research_directions/landing-period-2026-12-13/LENGTH.md)
give $P\ge14187$, $O\ge8951$ and at least 23,138 ordinary
steps using the existing kernel verification through $2^{22}$.
[Different weights by band](research_directions/landing-period-2026-12-13/FREQUENCY.md#a-separate-weight-for-each-band)
give a stronger transfer at the still open larger interval.
The [lengths](lean-mathlib/local_length_verification.txt) and
[weights](lean-mathlib/weight_verification.txt) use standard
axioms. Do not report the much larger period bound from
`Grid.weighted` as unconditional. See
[d0ebe22](https://github.com/vkuncak/collatz/commit/d0ebe2253f096246c79d61d2768c2f4d351d78dc)
and [Pages](https://github.com/vkuncak/collatz/actions/runs/49193936969).

The [cycle reading path](lean/book/README.md#reading-path-for-cycle-bounds)
connects the three counts in Chapters 1, 2, 11 and 12.
The [cross-references](https://github.com/vkuncak/collatz/commit/4569c981473934a3a3c7a480d18c9810529fcfcb)
passed [Pages](https://github.com/vkuncak/collatz/actions/runs/49195280686).
[The print source](https://github.com/vkuncak/collatz/commit/70be7c6fc25887cdcec2bbc6a97b342d02e8bc73)
adds examples in the two lessons where removing the code left
an empty heading. Every lesson now has a link from its prose
to a Lean declaration. The [PDF](lean/book/Collatz-in-Lean.pdf)
uses the same attribution as the HTML and pins the upstream
notice and license alongside the code. The 389 pages and 260
bookmarks passed the print checks. Pages staging matched the
PDF and verified 194 embedded sources. All 307 axiom queries in
the twenty new checks matched their logs. Keep the native axiom
for 23 separate from the conditional hypotheses for 98.

**Open question** Can trimming preserve the starting section?

## 13 December 2026 · Unequal balances and prescribed returns

The user merged [#66](https://github.com/vkuncak/collatz/pull/66)
through `f8ca63e6271a90cd55d7622829c4ef66a12fdf07`. The lead verified that
the merge at `58da77a4990c4541b2f88830bcf2feb8dfe712c7` has the same tree.
The [Pages deployment](https://github.com/vkuncak/collatz/actions/runs/49164459136)
succeeded and all 19 live files matched the site build. The lead owns
`research/unequal-returns-2026-12-13` from that exact main commit,
including the research, guide, report, Lean modules and reader. No
other heads were imported. The matched-returns branch is inactive.
[PR #67](https://github.com/vkuncak/collatz/pull/67) opened at
the verified remote head `c49b2cd092608fc0f31606c0dd7f891ebdd9e8e8`.
The [reader validation](https://github.com/vkuncak/collatz/actions/runs/49165836831)
passed for 18 pages, with 143 result entries, 736 statements and
167 embedded Lean modules. The print fallback has 352 pages.
The [print checkpoint](https://github.com/vkuncak/collatz/commit/fcaf1d0930121a2c9b42a3da07c823ace60eed63)
also [passed the Pages check](https://github.com/vkuncak/collatz/actions/runs/49166323607).

The same branch adds [the comparison of public Lean projects](research_directions/related-work-notes-2026-12-12/10-formalizations.md).
Follow the [guide’s example](guide/formalizations.md) and
[report supplement](research_report/rational_digits.md). The
[15 checks](lean/rational_digits_verification.txt) cover the three-state
halving rule, its immediate-output lower bound and the exact digit count.
After three rises a prescribed parity word fixes the endpoint’s membership
in the section. Earlier hits and the parity of the next input still
require separate checks. External Lean projects are cited for comparison
and supply no dependencies.

[Theorem and proof](research_directions/unequal-returns-2026-12-13/README.md)
· [Guide](guide/coordinated_climbs.md#how-much-can-a-smaller-start-catch-up)
· [Report](research_report/coordinated_climbs.md#a-sharp-comparison-without-equal-balance)
· [Chapter 12](lean/book/Chapter12.html).

At any prescribed $j\ge2$, the same $j$-th landing in the section
is possible from arbitrarily large $x>y$ with $(x+1)/(y+1)>R\ge1$
and $d$ extra shortcut steps from $y$ exactly if $(3/2)^d>243R$.
The reference from $x$ must have two rises before every fall.
The [50 checks](lean/return_ratio_verification.txt) include the
two clocks and index coordinates. Replay from `lean/` with
`lake build Collatz.ReturnRatio` and `lake env lean CheckReturnRatio.lean`.

For the one-jump case and all indices see [the complete test](lean/Collatz/SpacedReturns.lean).
A smaller start can never meet at the first jump. Every jump on the
spaced path has one fall, so each immediate predecessor is least.

[Different second landings](research_directions/unequal-returns-2026-12-13/LATER.md)
give the new exact test $j\ge3$ and $(3/2)^d>2187R$. The first
feasible delay is 19. Seven extra falls force agreement by jump
three. The [27 checks](lean/later_ratio_verification.txt) include the
bounds, construction and both coordinates. Run `lake build Collatz.LaterRatio`
and `lake env lean CheckLaterRatio.lean`.

The [previous checkpoint](https://github.com/vkuncak/collatz/commit/275375d219122be975b3b9cddd16bfb7a2c57470)
passed [reader CI](https://github.com/vkuncak/collatz/actions/runs/49171376403).
The publication pass on #67 adds [the cycle bound](research_directions/landing-period-2026-12-13/PERIOD.md)
and [the restricted size bounds](research_directions/unequal-returns-2026-12-13/MINIMUM.md).
See the [guide](guide/cycle_bound.md), [report](research_report/cycle_bound.md)
and Chapters 2 and 12. The period calculation gives $J\ge96$
under the published interval and a logarithm bound. Both C++ checks
matched every row in `windows.txt` and the Python inequalities passed.
This part is outside Lean. The [12 Lean checks](lean/minimum_starts_verification.txt)
include the result for five extra falls, the progression beyond
$2^{72}$ and the shorter predecessor for seven extra falls.
There is no claim to enlarge the absolute verified interval.
The book now lists 146 results, 746 register entries and 151 references.
The [source checkpoint](https://github.com/vkuncak/collatz/commit/fcad4c234e5c679c6b8aba18056af6ce45612f6e)
passed [Pages validation](https://github.com/vkuncak/collatz/actions/runs/49175009845).
The 365-page fallback points to that revision. It passed the print
checks on 240 bookmarks, 1,670 internal links and 3,152 source links.
HTML and Lean remain authoritative. Keep #67 for publication and
use a separate PR for further research.

**Open question** Can a fixed number of extra falls permit an
arbitrarily late first common landing? Check conservation of visits
on any proposed cycle of comparison states.
Do not infer that paths sharing their $j$-th return were disjoint
earlier. For the growth problem track the size of $w$
in $3^rw\equiv-125\bmod 2^{3j+6}$. Counting increasingly many
shared jumps alone gives no gain in the exponent.

## 13 December 2026 · Matching section arrivals

The user merged [#64](https://github.com/vkuncak/collatz/pull/64)
through `a20125346f9c151f75d853d9158f25d4a9da3938`. The lead confirmed
that its tree equals the new baseline on main,
`142a3042b3a3e528284a79e26ba66a9c61021567`. The print branch was
`research/return-rivals-2026-12-13`. The print checkpoint
`d5103a07eb3c834a56d875c54273058ee1a7c5b3` reached the old branch after
the merge. The lead imported only that change as
`094eea2f62920d5c9554a11c4ba8ba42a8ec4a3e` and verified tree equality.

The first [print edition](lean/book/Collatz-in-Lean.pdf) came from the merged
HTML. Its 341 pages, 218 bookmarks and local links were checked. The
[reader](lean/book/README.md) includes all indices and the complex
explorer. Keep HTML and Lean as the authoritative sources.

[PR #65](https://github.com/vkuncak/collatz/pull/65) opened at the
verified remote head `9ff95b3128286641b86a5e739fd736fe8a104d29`.
The user merged that head into main as
`3ba90c12e413ce2a617c2ca987568c29c7063a09`. The lead verified
ancestry and identical trees. The new active branch is
`research/matched-returns-2026-12-13` from the public edition
`fd0507fbc374483e512c8fd9871e0db8a4098327`. The ten-step proof reached the
previous branch after the merge at `946b9957c121f3fa6406190464fcf13f5e8693bc`.
The lead carried it over as `5a9bc1721662422239fd3844c45a4c7a200b499f`
and verified that the sole tree difference is the new README on main.
No other heads were imported. The print branch is inactive.
[PR #66](https://github.com/vkuncak/collatz/pull/66) opened with the
verified remote head `b8a9c036054eac33db834904d03be93303211a78`. It
contains the ten-step proof and book §§11.42–44. The corresponding
print edition has 344 pages and 221 bookmarks.

The [ten-step theorem](research_directions/return-rivals-2026-12-13/README.md) is proved.
For two section starts matching endpoint, balance and number of visits,
with two rises before each reference fall, the sharper bounds are
$u\ge t+10$ and $243y\ge1024x+877$ unless the paths are identical.
The [26 checks](lean/ten_steps_verification.txt) include a sharp
two-return family on $F$. The [guide](guide/coordinated_climbs.md),
[report](research_report/coordinated_climbs.md) and book §§11.42–44
explain the proof.

**Open question** What happens when the balances differ? Investigate how
the length of the initial climb affects the set of possible rivals.
Test whether the comparison gives information about the unusually high
endpoints without assuming that every optimal path has spaced falls.

## 13 December 2026 · Inverse comparison with spaced falls

At the user's request the lead froze #63 for review at
`46c97697c7f55a88ff3e62a5c6c90a250dd5a4ea`. The new branch
`research/spaced-inverses-2026-12-13` starts at that exact head.
No other heads were imported. See [the theorem](research_directions/spaced-inverses-2026-12-13/README.md)
and [Lean](lean/Collatz/Dominance.lean). Its proof uses the
normalized correction and induction over suffixes. Compare
arbitrary durations at fixed odd count, then return to the
equal-balance and landing clocks. Continue the fixed-power
investigation on the new branch.

[PR #64](https://github.com/vkuncak/collatz/pull/64) starts with
the verified remote checkpoint `875193f900f54d34e1790adc206ba7cdefefa988`.
The user merged #63. The lead verified that its published head
is an ancestor of main at `94b698932e99c2f8ea4e11177e2ea7a927c1d39e`
and that their trees agree. PR #64 now targets main and is ready
for review. At `139425b7f738033e36674bd51efecf12caf55ff1` the
[other clocks](research_directions/spaced-inverses-2026-12-13/DEPTH.md) now include
the exact optimum at every odd count up to the reference count.
The [state comparison](research_directions/spaced-inverses-2026-12-13/STATES.md)
at `633f5c034a8d1cedccffbe78273e32e2255f9754` gives the next two
deficits. The [section comparison](research_directions/spaced-inverses-2026-12-13/SECTION.md)
finds all rivals within four extra steps or a factor 16/9 in size.
Remote head `523944c0b1fd7839bf174026135c7866dc8768f5` contains that
proof. At `a20125346f9c151f75d853d9158f25d4a9da3938` the lead verified
the [book sources](lean/book/README.md) used for the print edition.
All 157 lessons have links to the Lean development in their prose.
The [register](lean/book/statements.html) covers the 544 report entries,
135 numbered guide statements and 54 selections from the notes. Use
the [source index](lean/book/sources.html) for additional working notes
and earlier statements. The [PDF](lean/book/Collatz-in-Lean.pdf) is a
conventional fallback. HTML and Lean remain authoritative.

The core and Mathlib builds, axiom checks for the two new comparison
examples and the Mathlib project, reference table, HTML and PDF checks
passed. Both examples are in `Optimum.comparison_examples`. The higher
starting point that wins on time in the second example relies on
allowing visits to 1. The reader changes complete #64 for review.

Keep shortcut time, rise count, balance and visits distinct. Test the
effect on the fixed-power question before increasing the search depth.

## 13 December 2026 · Word growth and the fixed-time maximum

[PR #63](https://github.com/vkuncak/collatz/pull/63) began on
`research/word-growth-2026-12-13` at the merge of #62,
`7a2bbadf265bdd91b0879988cb4a6338f6c7b555`. The lead published
`a812e3c8b171aa4f7d77dd4f23008bd5b9e05b47` without imported heads.
See the [research log](research_directions/word-growth-2026-12-13/README.md).

Start with [the definition of the maximum](lean/Collatz/FixedTime.lean).
The [exact budget test](lean/Collatz/WordGrowth.lean) trades the
threshold at time $k+3n$ for at most $n$ falls when $k\ge n+2$.
Keep the actual intermediate endpoint when adding the two word scores.
A successful band with $k\le4500n$ suffices for exponent $47466/29947$.
The question is whether there are arbitrarily large such bands.
Check fixed overheads separately, compare recursive approaches against
the old dictionary obstruction and follow the [guide](guide/coordinated_climbs.md).
Update [the book's non-subsumed statements](lean/book/results.json)
when the implications change.

The [early lesson](lean/Collatz/FixedTime.lean) and non-subsumed
index landed at `f9ba62a`. The [winner window](research_directions/word-growth-2026-12-13/FIRST.md)
and certified one-fall search landed at `ebb577d`. The
[finite density argument and written limits](research_directions/word-growth-2026-12-13/NEAR.md)
explain the leading term at slowly growing offsets, with a Poisson
law for a restricted set of positions. Prefix tests can use the
digits of the **length**. Their number is logarithmic in the length,
which limits this approach alone.

The [arbitrary-depth greedy gap](research_directions/word-growth-2026-12-13/GREEDY.md) is
at `08e8ede`. The [bounded-visit argument](research_directions/word-growth-2026-12-13/BOUNDED.md)
bounds the exponent at **every fixed return depth** by $\log_2 3$
and identifies the worst-case exponent of the greedy error.
[The separate project](lean-mathlib/README.md) isolates the
Subspace Theorem and checks the arithmetic induction. The [finite piece connection](lean-mathlib/CollatzAnalysis/Columns.lean)
landed at `6ff2c3f`. [Visits.lean](lean-mathlib/CollatzAnalysis/Visits.lean)
takes the proof through to actual powers on the shortcut and landing
maps under the single external hypothesis. The [all-shortest construction](research_directions/word-growth-2026-12-13/SHORTEST.md)
is at `3350671`, followed by [Mathlib checks](lean-mathlib/CollatzAnalysis/Greedy.lean)
of the upper and lower exponents with the true inverse minima.
A key target is a growing number of arrivals with controlled source size.

At `035be2b` the [two sharp envelopes](research_directions/word-growth-2026-12-13/HEIGHTS.md)
settled when the inverse error needs more than a constant times
the critical power. [The fall bound](research_directions/word-growth-2026-12-13/COST.md)
is at `6c5bbb1306b96b75b62b7a39867bf494e9750d36`. See
[all equality cases](lean-mathlib/CollatzAnalysis/Family.lean)
for the exact progression and sharpness of the two-thirds gap.
The classification is at `c211241`.
[The compatibility obstruction](research_directions/word-growth-2026-12-13/PAIR.md)
uses `RhinTwo` from Siefken's statement of Rhin to exclude adjacent
perfect jumps. Distinguish a loss against the single-jump envelope
from any absolute upper bound over many visits.

The [non-repetition proof](lean-mathlib/CollatzAnalysis/Rhin.lean)
is at `677d9ef`. [Positive sums](research_directions/word-growth-2026-12-13/SPARSE.md)
now give upper exponent one at bounded visits for starts with a
bounded number of binary or ternary digits and after a perfect
jump. The explicit input is `SubspaceHeight`. At `34f9f36` the
analysis uses a fixed visit bound. [The recursive minimum](research_directions/word-growth-2026-12-13/WORD_COST.md)
applied to a whole word now gives necessary conditions with no visit
bound, including the interval-cover test. These remain compatible
with well-spaced falls. See `a1a077a`. The [positive counting theorem](research_directions/word-growth-2026-12-13/HASH.md)
is at `1c950120d96e83b5d0ac6806476224b900b9ac44`. See the
[stronger density estimates](research_directions/word-growth-2026-12-13/DENSITY.md)
for the gains this buys at typical lengths. These are at
`9394e1a7957f26027824ed939986594410c5c14e`. [The same growth on the
index map](research_directions/word-growth-2026-12-13/INDEX.md)
uses actual first returns and is at `ee820d6c4ccae0ef2bc49e8de67b5537ac977b85`.
The [first three sources](research_directions/word-growth-2026-12-13/SECOND.md) show that the
growth families also minimize time and source at equal balance.
Try cutting the rival again at the second long climb. The period
still allows all early lengths to be bad.

## 13 December 2026 · Realizing the count and size together

[PR #62](https://github.com/vkuncak/collatz/pull/62) follows the merge
of #61 at `fd2d174bbc03d0b1189aa776c195b977a740ced4`. The lead published
`bc8f1f1` on `research/realizing-climbs-2026-12-13` without imported heads.

[Realize.lean](lean/Collatz/Realize.lean) proves `count_witness` at
every $m,n$ without a size constraint. More importantly, `exists_gain`
chooses $m$ in any interval of $2^{20n-4}$ consecutive nonnegative
lengths for each $n>0$. It produces the exact $m+17n$ bit length,
isolated falls at offset 2 and the integer gain, with no odd-count
assumption remaining. [Six checks](lean/realize_verification.txt) use
standard axioms. See the [guide](guide/coordinated_climbs.md#can-we-always-get-the-right-number-of-odd-steps)
and [report](research_report/coordinated_climbs.md#existence-with-the-count-and-the-size-simultaneously).

This settles existence with a freely chosen length. The almost-every-size
theorem remains a written proof. For the fixed power question continue
to exploit the choice of word or shifted factor to keep $m$ short.
The particular lift with both fixed already gives $m=45811$ for one
block, even though another start achieves $m=0$.

## 13 December 2026 · Coordinated climbs

After [PR #60](https://github.com/vkuncak/collatz/pull/60) merged at
`40838e0`, [PR #61](https://github.com/vkuncak/collatz/pull/61) began
on `research/coordinated-climbs-2026-12-13`. The [reader](lean/book/README.md)
now opens any item in one click. At `65d28b1` the duplicate ZIP was
removed from the tree. It is an optional local export under `lean/.lake`.

**Question.** Are there unbounded positive starts $x$ with some
shortcut iterate above $x^{1.585+\epsilon}$ for fixed $\epsilon>0$?
Still open. Start with the [guide](guide/coordinated_climbs.md) and
[report supplement](research_report/coordinated_climbs.md).

* `30fbdcd` gives [coordinated climbs at almost every bit length](research_directions/coordinated-climbs-2026-12-13/DENSITY.md).
  The gain over $x^{\log_2 3}$ is a power of the logarithm of $x$.
  A 238-bit example reaches 380 bits with fourteen falls by step 280.
* `58bcb35` proves [upper and lower bounds on windows](research_directions/coordinated-climbs-2026-12-13/WINDOW.md).
  Covering every prescribed word requires exponentially many choices.
  For a fixed exponent we need one word in a short window.
* `d0426e0` gives [a sufficient test directly at zero](research_directions/coordinated-climbs-2026-12-13/PHASES.md)
  with 512 choices per fall. Coverage holds at $m=0$ for $n=1,\ldots,6$.
  The exceptional fraction over a period is exponentially small.
  The period is exponentially longer than the required initial window.
* [Coordinated.lean](lean/Collatz/Coordinated.lean) includes `word_iff`
  for arbitrary parity lists and independent proofs of the example by
  forward iteration and divisibility. [Eighteen checks](lean/coordinated_verification.txt)
  use only standard axioms. The Fourier arguments are written proofs.
  Run `python3 -B check.py` and `python3 -B phases.py` in the
  [research directory](research_directions/coordinated-climbs-2026-12-13/README.md) to regenerate both receipts.

**Next.** For the wide blocks, if no $m\le100n$ works then at every such
$m$ some common $1\le h<2^{3n+2}$ must align more than $n/4-1$ rows
above amplitude $1/16$. The frequency may vary with $m$. Study these
simultaneous constraints using the exact neighboring-row recurrence.
Failure of the sufficient fourth moment test alone does not imply
a missed arc. Increasing the full-period success fraction alone cannot
rule out an initial cluster of exceptions.

## 13 December 2026 · Collatz in Lean

[PR #60](https://github.com/vkuncak/collatz/pull/60) continues the same
research branch from `096df5d`. At `0407ebd` and `1d7fb81` the active
library gained three teaching modules and prose throughout. The
[reader scripts](lean/scripts/render_chapters.py) at `9375a6c` adapt the Jech
exporter. The [book](lean/book/README.md) and [portable ZIP](https://github.com/vkuncak/collatz/blob/22bb8ad024d5c87d47b3de9ac1d72b23b90f480e/lean/book/Collatz-in-Lean.zip)
are published at `22bb8ad`. All 124 library modules built with Lean
4.37.0-rc1. [The 19 lesson statements](lean/lessons_verification.txt)
use only standard axioms. The original 121 modules have unchanged Lean
code outside narrative comments. No higher cutoff was attempted.

When adding a library file, include it in a chapter manifest, keep the
natural-language statement with the Lean code and [refresh the export](lean/book/README.md#rebuild-and-check).
The equality characterization in Chapter 3 is elementary. The open
three-return question in the next entry remains the research priority.

## 13 December 2026 · Two climbs on the shortcut clock

[PR #60](https://github.com/vkuncak/collatz/pull/60) continues from
`004cf2b` with [a prescribed second climb](research_directions/landing-weights-2026-12-13/PEAKS.md)
and [the Lean results](lean/README.md#two-long-climbs).
The greedy choice is optimal here because the first landing
attains the sharp height bound and the second predecessor wins
its affine comparison. Further growth can be prescribed for
arbitrary finite lengths with changing starts. Keep the original
time scale and distinguish immediate growth from staying above
the initial value. For the three-return problem below, investigate
whether near equality at the first landing suffices to control
the next two predecessors.

## 13 December 2026 · Exact two-return optimization

[Guide example](guide/landing_predecessors.md) · [Report supplement](research_report/landing_predecessors.md) · [Checkpoints](research_directions/BRANCHES.md)

[PR #60](https://github.com/vkuncak/collatz/pull/60) continues with
[the reconstruction theorem](research_directions/landing-weights-2026-12-13/RECONSTRUCT.md).
Use polynomial time in the target's bit length to compute the
minimum source over two landings. Run `python3 -B two.py 29787490175`
in [the direction](research_directions/landing-weights-2026-12-13/README.md).
The moduli grow with the proposed return times, and the suffix
bound controls all possible affine constants. This overcomes the
previous size obstruction. It gives no bound on the required
number of landings. [Lean scope](lean/README.md#two-first-returns).

For three returns a candidate intermediate $p$ now needs a bound
on $M_2(p)$ rather than $M(p)$. The example below makes a linear
lower bound in $P_p$ impossible. Study the two signed corrections
simultaneously. Track the original source for every admissible
schedule. Compare the [one-return proof](research_directions/landing-weights-2026-12-13/MINIMUM.md)
with the unequal-length argument before extending any finite search.

## 13 December 2026 · Two-return obstruction

[The two-return theorem](research_directions/landing-weights-2026-12-13/TWO.md)
rules out retaining just a growing initial segment of the
predecessors in numerical order. The best intermediate can have
large height and large ternary valuation. [Lean](lean/README.md#two-first-returns)
formalizes the unequal lengths argument and its two-return cost.
Try using the divisibility of $4p+1$ to reconstruct a costly
intermediate $p$ without walking all cheaper branches.

## 13 December 2026 · The least source of every first landing

[The exact inverse](research_directions/landing-weights-2026-12-13/MINIMUM.md) computes the
least predecessor from the normalized parameter $P=2^d w$,
where $4f+3=3^d w$ and $3$ does not divide $w$.
[Lean](lean/README.md#least-first-predecessors) covers all 48
first-return rules and the existence of a matching rule. Strict
minimality uses the prefix tree and affine comparison certificate.
The least failing section member would have at most 11 even
steps in its first gap. Keep the terminal convention at index zero.
Test how much one loses by iterating the least predecessor.

## 13 December 2026 · Visiting the same endpoint

[The short visitor](research_directions/landing-weights-2026-12-13/VISITOR.md)
and [the Lean scope](lean/README.md#visitors-to-a-landing)
bound all even steps on a return inside a constant arrival interval.
The necessary height depends on the number of halvings, regardless
of their positions. A separate application uses minimality among all
failing section members. Seek the least actual first predecessor
in the section for every target.

## 13 December 2026 · Landing weights

[PR #60](https://github.com/vkuncak/collatz/pull/60) continues with
[the shared weight](research_directions/landing-weights-2026-12-13/README.md) and
[the sharp single gap](research_directions/landing-weights-2026-12-13/SINGLE.md).
At an incoming landing of index $k$ the weight $1+v_3(4k+3)$
pays for every mark in the gap shifted one step to the left.
Across section points the balance is total weight minus explicit
losses. Read [the 23 verified results](lean/README.md#landing-weights).
[Bounded weights](research_directions/landing-weights-2026-12-13/NEGATIVE.md)
can coexist with long runs of misses. Even
[arbitrary finite lists of growing jumps](research_directions/landing-weights-2026-12-13/PADDED.md)
fit inside an interval without new arrivals as the starting
point varies. Use the actual heights and available time for
incoming paths to address a fixed start.

## 13 December 2026 · Comparing the three clocks

On [PR #60](https://github.com/vkuncak/collatz/pull/60) read
[the cycle and landing comparison](research_directions/optimal-prefixes-2026-12-13/CYCLE_RANKS.md).
The floor pair misses at the same departures on $T$ and $J$.
Each growing $J$ jump of length 6 or 11 crosses the mod-27
section. On a cycle, many marks can coexist with only one
reset per lap. Use the actual shortcut dates when comparing
landing indices. Study ternary factors of $4k+3$ in the gaps
without new arrivals. The short visitor may start off the
cycle, even below its minimum. Use least period to control
repetitions in the first lap.

## 13 December 2026 · Applying ranking functions to whole returns

Continue on [PR #60](https://github.com/vkuncak/collatz/pull/60).
The [ranking note](research_directions/optimal-prefixes-2026-12-13/RANKING.md)
follows Part XIV and guide §§4.40 and 7.6. Start with
[the Lean inventory](lean/README.md#ranking-marked-returns).
Keep the original start, absolute dates and source limit $B$ fixed.
After $d$ dates without a new arrival, a visitor from $[1,B]$ in
fewer than $d$ steps forces an explicit repetition. Low missed jumps
on a sufficiently long constant interval without repetition are
confined to six classes. Seek a bound on **high misses per such
interval** using inverse paths whose available length grows with
the interval. Any rank between misses must cover all connecting
jumps. Keep the possible cycle case. All finite concatenations of
the 27 growth words occur on unrestricted jumps.

## 13 December 2026 · Finite tuples and very sparse tests

[PR #60](https://github.com/vkuncak/collatz/pull/60) now includes
[Part XIV](research_report/sections/finite_tuples.tex) at `fd7a73b`
and guide §§3.16, 4.39–4.40, 6.24 and 9.2. The marked map is
at `372c1a1` and the finite tuple transfer at `b356cdf`.

Read [the tuple and reset argument](research_directions/optimal-prefixes-2026-12-13/TUPLES.md),
[the simultaneous progression transfer](research_directions/optimal-prefixes-2026-12-13/PROGRESSIONS.md)
and [the formal inventory](lean/README.md#finite-tuples-and-sparse-tests).
A fixed tuple with primitive recursive coordinates gives a primitive
recursive time bound, even allowing a primitive recursive number of
missed decreases. Test any proposed hierarchy by bounding the number
of times its low coefficients fail to decrease. The sparse selected
states already have a smaller visitor and are distinct from the fresh
original starts of the other test. Preserve the separate no-cycle
assumption in the sparse selection argument. No trajectory requiring
unbounded ordinal degree has been identified.

## 13 December 2026 · Side note on hydras and typical speed

[Ordered parity excursions](research_directions/optimal-prefixes-2026-12-13/HYDRA.md)
give a sparse return map $J$. Read [the executable Lean definition](lean/Collatz/ExcursionReturn.lean)
and [the time estimate](lean/Collatz/Excursion.lean). The bound is
$32\log_2 n+33V$ steps to the base through 32, charging each marked
visit once. Inselmann's simultaneous estimate implies that for fixed
$0<\epsilon<1$ almost all starts see no mark before reaching
$[1,n^\epsilon]$. Finding a rank that decreases at the actual
returns is open. The note follows the Part XIII reading edition.
It is a separate experiment from the inverse competition below.

## 13 December 2026 · Optimal prefixes on PR #60

Continue on [PR #60](https://github.com/vkuncak/collatz/pull/60).
Start with [the new finite horizon](research_directions/optimal-prefixes-2026-12-13/README.md).
Lean proves that defeating the time-first comparison or reaching
one within $2^{22}$ steps per binary digit would suffice for
Collatz. A shorter match is allowed to start higher. The
implication covers cycles, without limiting their periods.

### What changed and what to try next

* `a290cf1` gives the [finite criterion](research_directions/optimal-prefixes-2026-12-13/README.md), including the cycle cases, and [fixed-charge first entries](research_directions/optimal-prefixes-2026-12-13/ENTRIES.md). Compare [the literature](research_directions/optimal-prefixes-2026-12-13/RELATED.md).
* `b4888ed` shows that [both prefix minima](research_directions/optimal-prefixes-2026-12-13/UNIFORM.md) preserve the exponential rate. [Sparse indices](research_directions/optimal-prefixes-2026-12-13/BEYOND.md) can remain optimal strictly past $4/3$ of their bit length. Arbitrary prescribed factors can occur past the input bits.
* `24f9293` checks the [signed parametrization](lean/Collatz/Premerge.lean) and records [the mismatch proof and checker](research_directions/optimal-prefixes-2026-12-13/EDIT.md). Under the physical floor only three tests are needed for a new one-mismatch loss. See [20 axiom checks](lean/optimum_verification.txt). From the new research directory run `python3 -B check_cycle.py`, `python3 -B check_beyond.py` and `python3 -B check_edit.py`.
* `1870733` adds [report §§90–93](research_report/sections/optimal_prefixes.tex). Read guide §§3.15, 4.36–4.38, 6.23 and 9.2. The section here is $9n-1$, distinct from the first landing at $27k+20$.

**Next experiment.** For one forward prefix, retain the true endpoint, balance and remaining odd-step budget in the inverse search. Look for a certificate of attainable balances applying to a whole family of inverse branches with different parity words. Keep integral reverse steps and the section congruence. Test it against 52 and 39, the four one-mismatch examples and the protected sparse inputs. Prefix closure allows stopping after the first winning rival. On a fixed nonrepeating path a bounded edit distance from bounded sources can only discover new mergers for finitely many steps. Increasing one such cutoff or refining density alone cannot settle the pointwise condition. The cycle alternative needs its own control of repeated states.

The earlier edition at `6326e3c` is preserved below.

## 13 December 2026 · Inverse competition

[PR #59](https://github.com/vkuncak/collatz/pull/59) merged at
`6ecda36918e14a55f3557c481b76c067361ec8ac`, matching its head `e32b361`.
The new branch `research/inverse-competition-2026-12-13` starts at that
merge with no imports. Begin with [the motivation and first
results](research_directions/inverse-competition-2026-12-13/README.md). The least-source deficit bound is now
one. Track the same integer through the nested tests and check
whether any local restriction really extends to a long path.

### Checkpoints on [PR #60](https://github.com/vkuncak/collatz/pull/60)

| Commit | Result and consequence for the strategy |
|---|---|
| `ce2e699` | [A balance deficit of one](research_directions/inverse-competition-2026-12-13/ONE.md) is sharp. The least possible failure already obeys stronger growth inequalities. |
| `742f03c` | Every depth eliminates a progression, while every finite growth word survives. Refining the modulus alone leaves the same quantifier problem. |
| `779818b` | [Every factor occurs](research_directions/inverse-competition-2026-12-13/PADDING.md) even on positive paths protected against all smaller sources at equal balance. Focus on one specified starting integer. |
| `b714e8d` | [Leen and Alhawarat–Schimmelpfennig](research_directions/inverse-competition-2026-12-13/ODD_RATE.md) give the sharp odd-image root. [Record rates](research_directions/inverse-competition-2026-12-13/RATE.md) show most survivors have already decreased. |
| `95bd26a` | [Report Part XII](research_report/sections/inverse_competition.tex) preserves the previous edition's statements and proofs. Start in the guide at §§3.14, 4.34–4.35 and 6.21–6.22. |

**Next pointwise test.** At the endpoints of the actual simple
prefixes of a permanent survivor, the number of odd letters must
be minimal among all section paths with the same balance, assuming
the height in [the correction estimate](research_directions/inverse-competition-2026-12-13/CORRECTION.md).
Look for a shorter integral replacement as those targets evolve.
For a repeating path separate the first traversal from later laps.
A rare set of ternary targets may still contain the entire sequence
from one integer. A first obstruction to an approach should be
tested against [the common-prefix constraint](research_directions/inverse-competition-2026-12-13/COMPETITION.md)
and against terminating lifts with arbitrary finite patterns.

The [Lean receipt](lean/competition_verification.txt) covers 21
declarations. Five `check_*.py` files in the direction passed.
For scope and external inputs see the [inventory](lean/README.md#inverse-competition)
and [source comparison](research_directions/inverse-competition-2026-12-13/LITERATURE.md). No long interval run.

## 13 December 2026 · Sequences and least predecessors

The following earlier checkpoints were on [PR #59](https://github.com/vkuncak/collatz/pull/59).
The branch and merge base below are unchanged. [Report Part XI](research_report/README.md)
at `3d35831` pins the research at `48e9ceb`. Start with guide S47–S50,
D20–D21 and R10. These checkpoints follow the verification edition at
`5fa789f`. The [short Lean checks](lean/transitions_verification.txt)
and [scope table](lean/README.md#sequences-and-record-predecessors)
cover only the named declarations.

### What changed on revisiting earlier commits

* `26a4fe8` kept one expanding lift. [The new proof](research_directions/shifted-runs-2026-12-12/PASSAGE.md)
  keeps a progression and moves the final odd input to prescribe
  every sufficiently late deadline on terminating starts.
* The independent switches from `b90f53d` now give a
  [count of exact first passages](research_directions/shifted-runs-2026-12-12/COUNTS.md)
  on every progression. Expose the ternary constraint before
  treating the remaining positions as independent.
* The rewrite table through length five is superseded by
  [arbitrary fixed digit windows](research_directions/shifted-runs-2026-12-12/WINDOW_RANK.md).
  The failure persists with valuation features from the shifted-run work.
  Try order-sensitive data or genuinely independent bases.
* Applying `3f52536` on short arcs with few mismatches yields
  [super-square-root separation](research_directions/shifted-runs-2026-12-12/MECHANICAL.md)
  from a mechanical control. The finite examples use elementary
  estimates. The asymptotic claims retain the external hypotheses.
* `2aef8b9` gave the least predecessor of a record. [It works twice](research_directions/shifted-runs-2026-12-12/DOUBLE.md).
  At three the inverse paths become correlated, giving
  [densities $3/19$ and $32/101$](research_directions/shifted-runs-2026-12-12/TRIPLE.md).
  A [single inverse exit](research_directions/shifted-runs-2026-12-12/STRIP.md)
  now controls the balance deficit for every depth.

### Next test on a fixed source

If $n$ is the least nonterminating index for the $9n-1$ record
map $P$, then for every $k$ it must be the least source of the
positive output $P^k(n)$. Track the *same* $n$ in the inverse
search at successive depths. Compare the known word to shorter
competitors at the same output and allow different odd counts.
After stripping the last two canonical words the competing
coordinates are $Y'= (4Y-2^c)/3$. A candidate that wins at one
depth excludes this source permanently. Prove a forced win or
a structural restriction on the whole surviving sequence of
choices. The density estimate alone has no such implication.
Keep these records separate from $F$ at $27k+20$. A universal
argument is still missing.

## 12 December 2026 · Shifted runs and transitions

[PR #58](https://github.com/vkuncak/collatz/pull/58) merged at
`ef9fc8a6dd8fdc7ba4e1d9495cfec8ce93b7b631`. Its tree matches
second parent `6cd4be1273ab45ed930c36a2d6143a6a5c6a4bc6`.
The [working branch](https://github.com/vkuncak/collatz/compare/main...research/shifted-runs-2026-12-12)
`research/shifted-runs-2026-12-12` starts at this verified merge, with no
imports. [Draft PR #59](https://github.com/vkuncak/collatz/pull/59) carries all
checkpoints starting with `0d474d5`. The lead owns
the acceleration instances, tests of global strategies, integration
and publication. Parallel contributors own the shifted run identities,
general acceleration, transition comparisons, valuation obstructions
and Diophantine bounds.

A short [matched timing experiment](research_directions/certified-prefix-2026-12-12/COST.md) in `0eb4a1f` uses the existing $2^{22}$ predicate. The median compiled native tactic took 9.44 ms versus 1.77 ms for a C++ control on the same small problem. It has a separate native axiom. Keep large kernel runs out of routine technique comparisons. [Report Part X](research_report/README.md) at `b1259e7` and [guide §§3.10, 4.28–4.30](guide/README.md) cover the shifted and record clocks, unequal-time mergers, work units, related work and scope of the measurements. The research goal is still a proof for the specified source beyond its initial binary precision.

The [Barina comparison](research_directions/certified-prefix-2026-12-12/BARINA.md)
extends the kernel proof in `c271f99` to $2^{22}$ for both maps.
[The first-run pruning rule](lean/Collatz/PrefixMerge.lean) does most
of the work of equal-time merging. [Unequal clocks](lean/Collatz/PrefixLift.lean)
give witnesses for 313 additional classes beyond the public 24-bit
GPU mask in a separate enumeration. For the specified combined filters
at least 1,689,937,342,306,752 starts survive at 64 bits. Test shared
proofs of longer lookahead beyond the source precision. Extra local
tests alone have shown limited gains. Keep the gap in Ansari's §3
induction separate from the published verification below $2^{71}$.

After the distributed-growth construction in `c053280`, the
[absolute prefix checkpoint](research_directions/certified-prefix-2026-12-12/README.md) on the same PR
verifies all positive inputs through $2^{20}$ in Lean. The previous
66-module replay is a historical receipt. The additional module
[`Collatz.Prefix`](lean/Collatz/Prefix.lean) has its own kernel
[replay](lean/prefix_verification.txt). The calculated node count
at 64 bits rules out direct scaling on this machine. The follow-up above
checks affine meetings before splitting further.

Start with the [live research log](research_directions/shifted-runs-2026-12-12/README.md).
The published research checkpoints on #59 run from `0d474d5` to
`81e2793` before the finite stress family below. The
[branch registry](research_directions/BRANCHES.md) lists their scopes.

* The shift gives local termination and a general period projection.
  [Arbitrary finite growth choices](research_directions/shifted-runs-2026-12-12/REPLAY.md)
  survive both accelerations, even at constant shifted valuations.
* [The new record map](research_directions/shifted-runs-2026-12-12/CLOCKS.md)
  uses $9n-1$. Its clock samples the first positive excess of odd
  over even steps. The smallest inverse, canonical induced map,
  sharp contractions and exact cycle-period formula are formalized.
  For a shortcut cycle with $p$ inputs and $q$ odd, the new period
  is $2q-p$. Neither period is bounded above here.
* The [cycle estimate](research_directions/shifted-runs-2026-12-12/TRANSITIONS.md)
  and [explicit finite window](research_directions/shifted-runs-2026-12-12/WINDOW.md)
  use ordinary Diophantine proofs. The cycle result is asymptotic
  and the window leaves its starting-height threshold ineffective.
  None of the nine residual tests met the low-complexity premise,
  although every sample descended below its original target.
* [The joint valuation bound](research_directions/shifted-runs-2026-12-12/SWITCHES.md)
  allows arbitrary intervening switches. It limits concentration
  among large runs and still allows growth spread among short ones.
  See the [verification scope and commands](research_directions/shifted-runs-2026-12-12/README.md#reproduce)
  for the 66-module Lean kernel replay and twelve Python checks.

**Resume with the specified source.** [The finite stress family](research_directions/shifted-runs-2026-12-12/SPREAD.md)
has distinct factors, bounded shifted valuations and growth through
a horizon comparable to input bit length. Its initial integer varies
with the word. For the [residual middle problem](research_report/sections/residual_bridge_problem.tex),
retain the exact source after its initial ascent and compare the
weighted numerator required by a backward suffix with the actual
admissible numerators. Test at horizons beyond the source bit length.
An interval hull or a bound on the two symbol counts alone cannot
handle this example. There is still no universal descent proof.

## 12 December 2026 · Odd sources on the same section

[PR #57](https://github.com/vkuncak/collatz/pull/57) merged at
`92f4d61ae7e02e8f8ba66d55f98e7e2d0732ddc7`, with the same tree as
second parent `bb6e22e4febc0944d82199bca87e7631e6f0a62e`. The
[working branch](https://github.com/vkuncak/collatz/compare/main...research/odd-landing-2026-12-12)
`research/odd-landing-2026-12-12` starts there without other imports.
The lead owns the potential argument in Lean, the executable maps,
integration and publication. Parallel work supplied the direct
selection API, formal odd section, analytic reductions, optimality
calculations, counts and checks. All checkpoints use one PR to main.

[Proofs and implementation](research_directions/odd-landing-2026-12-12/README.md).
Every positive even index either descends or has an odd representative
of its image through $144k+115$. This handles $2\bmod4$ and the even
replacements used by S38. Separately, every target has an odd first
preimage in at most 25 shortcut steps.

Published proof checkpoints on the same branch include
[even sources and the odd right inverse](https://github.com/vkuncak/collatz/commit/00982735927e8e8f4c1223d791c264cc7002a375)
and [one class for all nondecreasing steps](https://github.com/vkuncak/collatz/commit/ca2702028afdc42754093bd5ed76701e643a99aa).
Guide §§4.26–4.27 add S40–S42. The report remains at its earlier
snapshot.

**Latest reduction.** For every $k>0$ with $F(k)\ge k$, take the
unique representative of $F(k)$ in $83\bmod128$. It is at most
$192k+147$ and for even $k$ at most $144k+115$. The image of that
class under $F$ consists of all $f\not\equiv1\bmod3$. Further
restricting to targets of nondecreasing transitions gives 111
progressions of density $131231/47775744$. The [formalization](lean/Collatz/SingleClass.lean)
covers sufficiency, the bijection and compressed dynamics. The
[period and count](research_directions/odd-landing-2026-12-12/TIGHTER.md)
are ordinary results with finite checks.

**Next problem.** Study `SingleClass.G` or the smaller set $H$ of
S42. For $j\in H$ keep the original size threshold and follow $F(j)$
past the descending steps. When does the next increasing step admit
a representative below $j$? A new certificate in this induction
must return to a retained input or give a separate rank proof.
Each target already has a unique representative within the class.
To improve the general density bound for linear costs, one could
count distinct images of nondecreasing steps up to a source cutoff.
In numerical order the earlier three-halving question is still open.
No cycle visit or period bound follows from this reduction.

## 12 December 2026 · Three initial halvings

[PR #56](https://github.com/vkuncak/collatz/pull/56) merged at
`258566f9c91004b967797db10483ec528383b58d`. Its tree agrees with
second parent `ef486f75080356d1ca591ed6baf7ab7489aca419`.
The [working branch](https://github.com/vkuncak/collatz/compare/main...research/three-halvings-2026-12-12)
`research/three-halvings-2026-12-12` starts at this verified merge,
without other branch imports. The lead owns the Lean replacement
theorem, small inverse table, combined tests, integration and publication.
Parallel work supplied the formal split, compressed map, exact first
fibers, earlier mergers, rank and count arguments, companion comparisons
and cross-checks. These checkpoints share one follow-up PR to main.

The [first checkpoint](https://github.com/vkuncak/collatz/commit/989807a55a44e476642fe6e5b656c3f22ba8dbfa)
proves the S37 split and the $4\bmod8$ replacement. The
[second checkpoint](https://github.com/vkuncak/collatz/commit/35ce50239e2dd123078e3422325a24625c10479d)
extends the deletion to every positive multiple of four, implements
both maps and supplies sharpness proofs and joint counts. Both are
published on this branch. The guide adds S38–S39 in §4.25.

[Proofs, checks and limitations](research_directions/three-halvings-2026-12-12/README.md).
For $k>0$ divisible by four, `Collatz.DeleteFour.replace_index` gives
$F(k)<k$ or an input $j$ with $4\nmid j$, $j\le24k+19$ and
$F(j)=F(k)$. The [compressed map](lean/Collatz/Retained.lean)
always returns zero or one of the three nonzero classes modulo four.
Convergence at each input and existence of positive cycles are
equivalent to the corresponding statements for $F$. The replacement
can leave the original orbit. There is no bound on cycle lengths.

**Next steps.** Keep the two problems distinct.

1. For the reduced map, study $k\equiv2\bmod4$. Try to construct
   an odd source of the same image when $F(k)\ge k$. Track the
   first stop at each inverse step. If the rule needs exceptions,
   classify them and test whether further iteration gives a valid
   decrease in rank. Include the even replacements from S38.
2. In numerical order each candidate of S37 is the smallest source
   for its first landing. Arbitrarily many incoming steps still miss
   most candidates at that landing. Follow the [unmarked classes](research_directions/three-halvings-2026-12-12/JOINT.md)
   beyond it, keeping the threshold $8u$ and allowing unequal clocks.
   Use the [companion comparisons](research_directions/three-halvings-2026-12-12/COMPANIONS.md)
   when the second odd run is long. The 256-step test leaves less
   than one in 326,800 of the original S37 candidates in relative
   density, without proving the absence of individual exceptions.

## 12 December 2026 · Adjacent runs and the least failing landing

[PR #55](https://github.com/vkuncak/collatz/pull/55) merged at
`436f841ac22a42983c8990e753fa2f5c469e8aaa`. Its tree agrees with
the published second parent `787e3b64e178e77dc4956255530c57c8d655853a`.
The [follow-up branch](https://github.com/vkuncak/collatz/compare/main...research/adjacent-runs-2026-12-12)
`research/adjacent-runs-2026-12-12` starts at that verified merge.
The only import is the post-merge checkpoint
`7742cc87d3b4fca5414593c95c427a21e1e60848` from
`docs/related-work-notes-2026-12-12`, carried forward with its
subsequent refinements. The lead owns the Lean proofs, integration,
navigation and reading editions. Parallel work covers the three-halving
argument, inverse bounds, adaptive partners, passage times and independent
checks. The [published proof checkpoint](https://github.com/vkuncak/collatz/commit/7cddb9cc43cb0860512f42ffeaeaaf0adc067ea6)
contains the replay and four companion checks. The reading editions
and proofs share one follow-up PR to main.

[The new theorem and replay](research_directions/adjacent-runs-2026-12-12/README.md)
close the case left by S35. When $k\equiv4\bmod16$, either $F(k)<k$
or some smaller index outside the class has exactly the same image.
Use `FourHalves.earlier_image` for the latter and
`FourHalves.index_sufficient_iff` for induction. A least failure in
$S$ now has at most three initial halvings. No cycle-length bound follows.

**Resume with the [two three-halving families](research_directions/adjacent-runs-2026-12-12/THREE.md).**
Keep $x=8u$, the exact $r$, and the inherited class of $w$ in
each row. Compare $z_0=(3^{r+1}w-1)/4$ after its own initial odd run
with the known converging companions $z_k$ or a fresh smaller source.
Any fixed bound on both clocks misses infinitely many admissible inputs.
The [passage estimates](research_directions/adjacent-runs-2026-12-12/RECORDS.md)
give a typical lag but cannot exclude a single exceptional trajectory.
For the adaptive family S34 use the [new smaller partner](research_directions/adjacent-runs-2026-12-12/PARTNERS.md)
and keep the unresolved classes. For uniform inverse bounds consult
[the sharpness hypotheses](research_directions/adjacent-runs-2026-12-12/BOUND.md).
Only the adjacent-run theorem and its consequences in S36 have a
new Lean proof. S37 and the other extensions have ordinary proofs.
The report remains the earlier edition through §78.

## 12 December 2026 · Related work, published in #55

[PR #54](https://github.com/vkuncak/collatz/pull/54) merged at
`2ea3ea9718634e5f823d425676bbe3a44c380fe8`. The tree agrees with its
second parent `1b8102905333833ad2966aedfc363258f12a76d8`.
The local branch `docs/related-work-notes-2026-12-12` starts at that
merge without other branch imports. The lead owns the
[collection](research_directions/related-work-notes-2026-12-12/README.md),
proof integration and numerical checks. Parallel work covered the
operator note, the second-largest minimum, crown statistics, inverse
paths and source checks. Commit `4765e85` collects
the first five reviews and `64cba3a` adds four more. Parallel reviews
covered Chang, Asli, Liu, Ramzy and earlier sources. The lead owns the
guide and its rebuild. See Chapter 3 for the literature, the paragraph
after S27 for Hercher and the supplement to D17 for moving targets.
The report and Lean sources are unchanged. The [publication record](guide/PUBLICATION.md)
identifies the integrated text at `17d35d8` and the rendered edition at
`2a79853`, the source for the PDF links. The reviewed snapshots are on GitHub.

* Cite Halbeisen and Hungerbühler (1997), Lemmas 4–5, for the
  Christoffel maximum. See the notes for the exact second maximum
  and the separation bound for integer cycles of least period.
  Hercher's Lemma 9 applies to the first row after guide S27 with
  auxiliary start $2Y+1$. His cycle theorem counts local minima.
* Williams's coordinates give an explicit landing on two progressions
  of combined density $5/16$ and a lower bound on the fraction of
  inputs with $3^j\mid4F(i)+3$. This concerns uniform starting indices.
* Niu withdrew arXiv:2605.13886. Use Terras and Rozier and Terracol
  as primary sources. See the [32-return proof](research_directions/related-work-notes-2026-12-12/05-returns.md)
  for the first coefficient test and its external numerical inputs.
  The [local finiteness criterion](research_directions/related-work-notes-2026-12-12/05-finiteness.md)
  treats arbitrary lengths. Establishing local finiteness remains open.
* [Chang](research_directions/related-work-notes-2026-12-12/06-chang.md)
  asks for universal balance of two labels. Every finite string can
  occur even at landings on trajectories to 1. The note gives two
  alternative pointwise criteria. Their universal estimates remain open.
* The [phase calculation](research_directions/related-work-notes-2026-12-12/07-rotation.md)
  gives a decidable shrinking target reached by every shortcut orbit.
  A phase visit alone does not certify descent.
* The [inverse calculation](research_directions/related-work-notes-2026-12-12/08-liu.md)
  transfers the classical bound to moving targets given a large height
  allowance. The [dyadic counts](research_directions/related-work-notes-2026-12-12/09-ramzy.md)
  quantify the overlap and failure of two additional finite tests,
  even inside the section. Cite Ramzy's 2026 follow-up for the 2023
  coefficient conjecture.
* The three checkers in the index passed, including the optional SymPy
  reproduction. The proofs are ordinary mathematics. No new Lean
  verification or replay of the external computations is claimed.

For the next review, add a numbered note and update the guide's
literature discussion and bibliography.
For the original research direction retain the first-passage question
at adaptive depth and the pointwise questions below.

## 12 December 2026 · Smaller adaptive partners and sparse mandatory visits

[PR #53](https://github.com/vkuncak/collatz/pull/53) merged at
`bbed05035c6a3c9ea3f3a148054ee7205b342bf5`. The tree agrees with
its second parent `cd50ca7fabaa5f288918d6c59ff99aeceaf5cdf2`.
[PR #54](https://github.com/vkuncak/collatz/pull/54) uses a single branch
`research/sparse-descent-2026-12-12` from this verified main. No other
branch heads were imported. The lead owns the modified maps, integration
of the counting and recurrence arguments, review, both reading editions
and publication. Parallel contributions cover the Lean counting and
periodic bounds, adaptive partners, inverse certificates, the two-sided
estimate, implementation of returns and independent proof checks.

| Checkpoint | Scope |
|---|---|
| [7f7bd4e](https://github.com/vkuncak/collatz/commit/7f7bd4e3aeb4b3070c80f7e34c0cf7d1e5de72fb) | Sparse changes to the map and periodic modifications in Lean 4.37.0-rc1. |
| [a0d77cf](https://github.com/vkuncak/collatz/commit/a0d77cf31a7e9c129ae6536d3e59f3751932f473) | Smaller adaptive partners, bounded mergers, image estimates and two recurrent subsets. |
| [5ae875d](https://github.com/vkuncak/collatz/commit/5ae875d43ecc6f3bc34eab13f7d33453c91ed3bf) | Part IX of the report, §§65–76. |
| [b12f9bc](https://github.com/vkuncak/collatz/commit/b12f9bcb8f16c79f87b1c5accd45747ff9e24d79) | Report with the comparison to Yolcu, Aaronson and Heule and to Tao. |
| [bb2fb94](https://github.com/vkuncak/collatz/commit/bb2fb943f1eef149d03fe488b2812d79d0ae7276) | Guide examples S31–S35 and D14–D16. |
| [27c546d](https://github.com/vkuncak/collatz/commit/27c546d45036738731a2209d131194b2eab386c1) | Final report with the 63-slide lecture review and first-passage proofs in §§77–78. This is the catalogue snapshot for the guide. |
| [47f8296](https://github.com/vkuncak/collatz/commit/47f82969d930ca93d9b9c81c21e6e0fb53aa5d5f) | Guide §§6.16–6.17 and the two time constants. The PDF uses this checkpoint for links within the guide. |

### Where to resume

Start with [guide §§4.19–4.23, 6.13–6.15 and 9.2](guide/README.md),
[report Part IX](research_report/README.md) and the
[proof notes with reproduction commands](research_directions/sparse-descent-2026-12-12/README.md).
Keep the induction domains separate.

1. **Inside the adaptive set.** For $3^d\le k<3^{d+1}$ and
   $3^{\lceil349d/700\rceil+19}\mid 4k+3$, the index $a=(k-6)/9$
   is a smaller adaptive partner. The [explicit conditions](research_directions/sparse-descent-2026-12-12/adaptive/README.md)
   give $\Omega(X^{351/700})$ strict adaptive descents below $X$ in
   exactly two steps of $F$. Try unequal clocks on the remaining
   dyadic classes with this same partner. Preserve the test on both
   indices. The relative estimate in this family leaves exceptions,
   and increasing runs can be arbitrarily long.
2. **Inside all of $20\bmod27$.** [The bounded merger](research_directions/sparse-descent-2026-12-12/inverse/README.md)
   gives $y\le48u+26$ and improves $v_2(x)\le17$ to $v_2(x)\le4$
   for the least nonconverging member $x$ of the whole progression.
   With $x=16u$, retain the eleven classes of $u\bmod2187$ and
   $u\equiv-1\bmod256$. Write $u+1=2^r w$ with $w$ odd. Test
   later comparisons using the landing $4L(x)+1=3^{r+b}w$ with final
   parity $b$. A fixed deadline on the original side fails even
   with unbounded time on the incoming side.
3. **Use the image bound to count exceptions.** For
   $\theta=H_2(\log_3 2)$ the [image theorem](research_directions/sparse-descent-2026-12-12/IMAGES.md)
   gives $O(H^{\theta-10^{-10}})$ distinct values of any single
   orbit in any interval of $H$ integers. A [seed test](research_directions/sparse-descent-2026-12-12/RECURRENT.md)
   gives logarithmic access with an initial-interval count. A
   [different test](research_directions/sparse-descent-2026-12-12/UNIFORM.md)
   gives a computable recurrent subset with $O(H^{\theta-10^{-12}})$
   candidates in **every** interval of $H$ indices. No effective
   threshold follows. Even one unresolved point matters for induction.

4. **Separate height and density.** The [lecture audit and new
   clock theorem](research_report/sections/landing_tao.tex) transfer
   Tao's first-passage transport to the landing map. On slowly growing
   congruence moduli the same clock survives. Full adaptive depth lies
   outside that argument. On the special family $B_d$, almost all
   sources reach zero or a $\mathcal J$ index below $k^\epsilon$
   for each fixed $\epsilon>0$, with exponentially small relative
   exceptions in $d$. Study the remaining classes. The time theorem in
   logarithmic density uses Tao's Proposition 1.11. Its natural-density
   extension and the positive lower density of predecessors use two
   separate Mazur inputs. The external proofs have not been replayed here.

The [formalized general theorem](lean/Collatz/Sparse.lean) and
[modified-map results](lean/MODIFICATION.md) have separate Lean
receipts. The latest kernel replay covers 38 modules. The new
pointwise and asymptotic arguments above are ordinary proofs with
finite checks where indicated. Report §67 and guide §3.12 distinguish
the density of mandatory targets from the density of starts in
Tao's theorem. No convergence proof for the original map is claimed.

## 12 December 2026 · Lean proof of the general sparse theorem

[PR #52](https://github.com/vkuncak/collatz/pull/52) merged on main at
`ac2ed3fd5fa5bf434d74f228dfb1001e85d3944c`. Its tree agrees with
published second parent `b9db828fd72e30cfeb6d16a8bda8c01af898c231`.
The single branch `lean/sparse-index-2026-12-12` starts there with
no other imports. Publication is through
[PR #53](https://github.com/vkuncak/collatz/pull/53). The lead owns
the score certificate, depth and recurrence arguments, waiting times,
theorem integration, verification, shared documentation and publication.
Parallel contributions cover inverse search and cycles, small inputs
and growth, word counts, interval estimates, time weights and literature.

| Checkpoint | Result |
|---|---|
| [dddd17d](https://github.com/vkuncak/collatz/commit/dddd17d91ffbc24ba089bb462a8afff29ba217c0) | Decidable ternary tests, simultaneous recurrence and a common cycle witness. |
| [042cb9b](https://github.com/vkuncak/collatz/commit/042cb9b5b2b4104af44ea63d5df61df82dfb72d1) | Uniform $19/20$ count, density zero and logarithmic access to the six classes. |
| [1ec06b1](https://github.com/vkuncak/collatz/commit/1ec06b14f262f1691af796e0163b246934f2ab22) | Combined Lean theorem, joint waiting bound, executable checks and clean replay. |

### Resume here

Read [the combined statement](lean/Collatz/Sparse.lean) and
[the proof outline](research_directions/sparse-formalization-2026-12-12/README.md).
The nested and adaptive results of #52 are now formalized, including
an explicit waiting bound. Every nonconverging index orbit returns
infinitely often to the decidable adaptive set even when a given
fixed depth is required simultaneously. One position on any positive
cycle passes every depth. The uniform bound on candidate counts is
$4374H^{19/20}$ on any $H$ consecutive indices.
[Lean's clean run](lean/sparse_verification.txt) replays 32 modules
and reports the dependencies of 29 results.

The [literature comparison](research_directions/sparse-formalization-2026-12-12/LITERATURE.md)
distinguishes convergence via a common future from mandatory visits.
An explicit irrational backward trajectory avoids the entire progression.
A [ballot estimate](research_directions/sparse-formalization-2026-12-12/BALLOT.md)
improves the ordinary upper bound for the sharper cover by a factor
of the depth. The [binary appendix](research_directions/sparse-formalization-2026-12-12/VASILYEV.md)
addresses Vasilyev's Question 7.12 about changing the map. These
additional arguments are outside the Lean replay.

Use `sparseStep` to explore first returns on the adaptive set. The gap
counts steps of $F$, while the waiting theorem counts shortcut steps.
A descent proof still needs a smaller adaptive source, or a direct
path to zero, for every such start. If formalizing the sharper
estimate, begin with the word-count identity and preserve the prefix
bound at every node of the reverse search. Keep the graph criterion
distinct from integer cycles.

## 12 December 2026 · Nested restrictions on landing indices

[PR #51](https://github.com/vkuncak/collatz/pull/51) merged on main at
`a65cdcc6bcd38c97f6f5f9ff0b51ac8f7d423d40`, with the same tree as
published second parent `6a8beac0d12ffaa84a51759d86c206205795108a`.
The single branch `research/index-restrictions-2026-12-12` starts
there, with no other imports. Publication is through
[PR #52](https://github.com/vkuncak/collatz/pull/52). The lead owns
the packed map, nested and asymptotic results, integration, checks
and publication. Parallel contributions cover the Lean rank, the
general first-return construction, finite graph covers and the
least-counterexample sieve.

| Checkpoint | Result |
|---|---|
| [39c20a8](https://github.com/vkuncak/collatz/commit/39c20a895e1800b699f58044cd502c9dcb785a04) | Six recurrent classes, first return and consecutive labels in Lean. |
| [2e407b9](https://github.com/vkuncak/collatz/commit/2e407b9312439bbb7092626068f71e27b4e64452) | Matching upper and lower certificates for twelve finite residue graphs. |
| [3bb6e18](https://github.com/vkuncak/collatz/commit/3bb6e1885db71c031635f987a33f7972aa597825) | Nested ternary tests, graph exponent, least-counterexample restrictions and checks. |

### Resume here

Read the [restriction study](research_directions/index-restrictions-2026-12-12/README.md)
and [Lean development](lean/Collatz/Six.lean). The first return to
the six index residues `6,9,15,18,24,26 mod 27` or zero is total.
Its packed labels are consecutive positive integers with terminal
label 0. The kernel replay includes 17 modules and the 22 new
dependency checks use only the three standard axioms.

The [nested test](research_directions/index-restrictions-2026-12-12/SPARSE.md)
retains 31,516 of 1,594,323 classes at depth 13. Choose depth
`max(3, floor(log_3 k))` at each positive index for a computable
set with at most $O(X^{0.95})$ candidates on every interval of
length $X$. Every nonconverging orbit visits this set infinitely
often. The [sharp graph exponent](research_directions/index-restrictions-2026-12-12/EXPONENT.md)
bounds a method of proving sufficiency. Its lower bound is on
projected walks, not on actual positive cycles.

For the next step, distinguish induction on all indices from induction
on the new set. The [one-jump test](research_directions/index-restrictions-2026-12-12/MINIMUM.md)
gives an exact 134-class exclusion for the least counterexample
among **all** indices. In the sparse set seek a landing at zero or
a meeting with a smaller **sparse** source, keeping unequal clocks
and the original size target. The sparse visiting theorem alone
does not imply such a reduction. The extensions beyond the six
classes have ordinary proofs with separate integer checks. Earlier
guide and report snapshots are unchanged.

## 12 December 2026 · Dynamics of the landing index

[PR #50](https://github.com/vkuncak/collatz/pull/50) merged on main at
`ced21eeea7921fabcb2b3e350f1adcdcede06036`. Its tree matches published
second parent `587aeed8f1a47894f54b2b1c046783afde3d2596`. The single
research branch `research/landing-dynamics-2026-12-12` starts at that
merge and imports no other heads. Publication is through
[PR #51](https://github.com/vkuncak/collatz/pull/51).
The lead owns the index map, growth proof, evaluator, integration,
checks and publication. The four parallel contributions cover orbit
sampling and typical descent, compression and cycles, inverse paths
and affine lifts, and the return law. All use this same branch.

| Checkpoint | Scope |
|---|---|
| [30139b8](https://github.com/vkuncak/collatz/commit/30139b8eaeed03a88e1569928f28c4fce4fa9f80) | Lean landing dynamics, compression and the two exits. |
| [34c90c4](https://github.com/vkuncak/collatz/commit/34c90c404b1d72bfe91b9888649ebc4e2af2cf81) | Index map, equivalences, affine branches and growing examples. |
| [838f909](https://github.com/vkuncak/collatz/commit/838f909139f853c71add44796115f9084c669bbf) | Repeated branches, checks and kernel replay. |
| [a5d23e6](https://github.com/vkuncak/collatz/commit/a5d23e6563b6f52758500751592ee7e208da1f1d) | Written proofs, cycle certificate, index evaluator and exact checks. |

### Resume with a natural self-map

Start with the [index map and branch table](research_directions/landing-dynamics-2026-12-12/README.md)
and the [Lean theorem map](lean/DYNAMICS.md). Set `point k = 27*k+20`.
The exact evaluator returns no index only at 0 and 4. The self-map
`F k = landing (point k) / 27` identifies 20 and 1 at the absorbing
index 0. Convergence of every index to zero is equivalent to Collatz.
Positive periodic indices correspond to nontrivial shortcut cycles.
The kernel replay covers 14 project modules. All 35 printed axiom lists
for the extension use only the standard three axioms.

A returning branch takes `2^g*m+a` to `3^o*m+b`. Keep the jump count
and the elapsed shortcut time separate. The shortest branch has
`8^h | k+1` as its exact repetition test. The stress branch
`64m+33 -> 81m+42` repeats at least `h` times iff `64^h | 17*k+15`.
Every exact finite run length occurs. The next pointwise task is to
control a **switch** of branches on a prescribed source progression,
keeping the original comparison index. Seek descent or a common
landing with a smaller index at possibly unequal jump counts. Carry
the actual guards and the shortest-prefix restrictions from the
survivor study through the switch.

The [cycle argument](research_directions/landing-dynamics-2026-12-12/CYCLES.md)
gives a lower bound of 90 jumps using Barina's verification and Rhin's
estimate as stated by Siefken. It uses a reciprocal sum bounded per
return and several cuts at small points. It is an ordinary proof
with an exact rational checker. The [typical trajectory theorem](research_directions/landing-dynamics-2026-12-12/TYPICAL.md)
uses the earlier Subspace Theorem estimate and leaves exceptional
orbits open. Neither the cycle lower bound nor typical descent
controls every source. The new material is an extension to the
pinned guide and report. Their published snapshots are unchanged.

## 12 December 2026 · First returns and the integrated editions

[PR #49](https://github.com/vkuncak/collatz/pull/49) merged at
`cfcb4dc77275c3effb416106c43908006b104b2b` with published second parent
`1c061551830a9fa17e3f81859b0ed8ed7bf07140`. The two trees were verified
identical. This is the baseline for the single follow-up branch
`docs/december-reading-links-2026-12-12` in
[PR #50](https://github.com/vkuncak/collatz/pull/50). The lead owns
navigation, the guide link fixes, validation and the handoff. No
mathematical claims or Lean sources change in this follow-up.

The merge preceded the final link update. Pushing that update recreated
the former #49 branch at [09316be](https://github.com/vkuncak/collatz/commit/09316be2200ed38dde0822b9527c3d01dfeb273d).
Its documentation changes were carried forward onto the merged main
tree. That reference is historical. No other work was imported.

### Research and formalization checkpoints

[PR #49](https://github.com/vkuncak/collatz/pull/49) used branch
`docs/december-results-2026-12-12` from main at
`552f66ba8f9be0a5febe29b5930c9dec6b2fed17`. This merge of
[PR #48](https://github.com/vkuncak/collatz/pull/48) contains the published
research head `a8cef786017a193080fd4c3193190e198a4abd06` as its second
parent. Its tree was verified identical to that head. No other heads
were imported. The lead owns the Lean project, both reading editions,
the generated catalogues, shared navigation and publication.

| Commit | Contents |
|---|---|
| [f917de8](https://github.com/vkuncak/collatz/commit/f917de8e655701999291d28c155441c9e560a6a7) | Integrate the mathematical results through #48 in §§51–63. |
| [2fca611](https://github.com/vkuncak/collatz/commit/2fca611c0b427e2e8ec12379f6f2d1d21cfeb150) | Lean 4.37.0-rc1 cycle sufficiency, first returns, finite loop equivalence and replay. |
| [bcde9ab](https://github.com/vkuncak/collatz/commit/bcde9ab0154024779db0d7970cc2959f23690932) | Report with verified cycle proof in §64 and separate scope for earlier formal records. |
| [1c06155](https://github.com/vkuncak/collatz/commit/1c061551830a9fa17e3f81859b0ed8ed7bf07140) | Guide tutorial, resumption plan, statement catalogue and validation. |

### Resume from the current result

[Guide §4.18](guide/collatz_research_guide.md#418-a-first-return-map-on-the-cycle-visits)
and [report §64](research_report/sections/december_return.tex) give the
new constructive argument. The [Lean project](lean/README.md) proves
the pointwise equivalence of ordinary and shortcut convergence, every
nontrivial cycle's visit to 20 modulo 27, and the exact correspondence
between nontrivial shortcut cycles and positive loops of `jumps` on
that residue class. The rank strictly decreases until one or a visit.
It may increase on leaving the class. A terminating first-return
computation therefore gives neither a bound on the number of returns
nor a decision procedure for the existence of a nontrivial cycle.

* For cycles, work on the positive loops of the exact evaluator
  [`next?`](lean/Collatz/Return.lean). Retain the positive gap and actual
  first-return guard for each transition. One way forward is to
  constrain a least member on such a loop using the shortest-prefix
  conditions with their height and distinctness premises explicit.
  Excluding positive loops would still leave divergent trajectories.
* For the global induction, pursue the inherited `1^n01` branch. The
  comparison leaves `k,9k+2`. Retain the original source and both clocks,
  or prove another smaller-$S$ reduction. The unrestricted all-$k$
  claim is equivalent to Collatz.
* For Mersenne inputs, gap one suffices in relative density one, even
  inside each fixed class missed by the earlier finite test. A single
  prescribed integer can be exceptional. Do not impose a constant
  tail deadline, even with every smaller exponent available.
* The old guide equation (6.11) is now proved with exponential decay.
  See D12–D13. The progression theorem requires a positive linear
  margin of free bits. It cannot discard any prescribed exception.

### Reproduction

See [guide verification](guide/VERIFICATION.md) and the [Lean output](lean/verification.txt).
Tests of both December studies and the archive and report source
checks passed. The guide's pinned snapshot includes all 171 report
inputs. For detailed proofs start with [Part VIII](research_report/README.md).
The historical records below keep their original scope.

---

## Research record at the merge of #48 · Affine pairs and direct descent

The research branch was `research/affine-coalescence-2026-12-12` based directly on main at
`c8d95ce40461909dc6ffd09900d6669e8022cfe5`. This is the merge commit
of [PR #47](https://github.com/vkuncak/collatz/pull/47). Its second parent
is the verified published head `c453c088eee2def5af9d8ec1e1f76205083cc5b1`.
No other branch heads are imported. The lead owns the new research,
proofs, checks and publication in [PR #48](https://github.com/vkuncak/collatz/pull/48).
The first published checkpoint is `c7d97d27027b312c97534952e7f544fc2db53981`.

* [Coalescence](research_directions/affine-coalescence-2026-12-12/COALESCENCE.md) gives a sharp order of
  the exceptional fraction for affine identities on binary classes.
  [Applications](research_directions/affine-coalescence-2026-12-12/README.md) include density-one
  gap-one mergers on the full residual sequence, also within each
  remaining parameter class in #47.
* [Relative descent](research_directions/affine-coalescence-2026-12-12/DESCENT.md) gives the tail
  estimate sought in Guide Section 6.8. The arithmetic input is a
  fixed two-dimensional Subspace Theorem inequality. The argument
  applies uniformly to arbitrary prescribed prefixes with a positive
  linear number of free digits under the stated horizon condition.

* [Unbounded delay](research_directions/affine-coalescence-2026-12-12/DELAYS.md) extends the through-exit
  obstruction to every further odd run. No time bound depending
  only on the initial repetition count can suffice, even allowing
  unbounded incoming arms.

* [Explicit comparison](research_directions/affine-coalescence-2026-12-12/BRIDGE.md) gives a single
  smaller member of S at every repetition count and an immediate
  merger for the entire family with continuation `1^n00`. On
  `1^n01` the comparison becomes k versus 9k+2. [Global proof
  obligation](research_directions/affine-coalescence-2026-12-12/GLOBAL.md) shows the unrestricted
  all-k intersection problem is equivalent to Collatz. Two examples
  prove the need to allow unequal meeting times.

* [Individual Mersenne words](research_directions/affine-coalescence-2026-12-12/POINTWISE.md) restrict
  long repeated factors and high meetings. The [all-gap delay](research_directions/affine-coalescence-2026-12-12/ALL_GAPS.md)
  rules out a constant post-ascent time even with a variable smaller
  exponent. All three new scripts are listed in the [verification record](research_directions/affine-coalescence-2026-12-12/CHECKS.md).

The relative benchmark was addressed in this supplement and is now in both reading editions. The statistical results leave a pointwise induction rule open. Seek a deterministic restriction on simultaneous
failures, retaining the actual start. A density-zero exceptional set
can still contain a particular parameter or a least counterexample.

---

## Historical checkpoint · 12 December 2026 · Least counterexamples

The single active research branch is `research/survivor-constraints-2026-12-12`
from main at `7e7fa809a5ff6d4d70744f4e0aa1b261d0bf077d`, following the merge of
[PR #46](https://github.com/vkuncak/collatz/pull/46). The lead owns
the proposals, proofs, checks, shared guidance and publication in
[PR #47](https://github.com/vkuncak/collatz/pull/47). No other branch
heads are imported. The first published checkpoint is
`e7c89c473b11cc016318f32333a9f34fb65cb421`. The guide and report remain frozen.

Start with the [current component](research_directions/survivor-constraints-2026-12-12/README.md)
and [replay record](research_directions/survivor-constraints-2026-12-12/CHECKS.md). The same-set induction
contract remains intact. Universal coverage and the relative parity
tail beyond the free-bit window remain open.

* [Early proof](research_directions/survivor-constraints-2026-12-12/EARLY.md), checkpoint `52ccaf4f`. Odd
  excess must grow with the source valuation at either anchor.
* [Unrestricted incoming arms](research_directions/survivor-constraints-2026-12-12/DENSITY.md), checkpoint
  `9740a38e`. The old early-clock objective fails even allowing a
  different, arbitrarily long word for each source. The two relative
  upper bounds through the exit are 0.009 and 0.024.
* [Aligned ascents](research_directions/survivor-constraints-2026-12-12/GAPS.md), checkpoint `d2da16df`.
  For $r=4+2^{54}j$, $L=2\cdot3^r+1$, the target is $2^{L-g}-1$
  for $g=9$ or 7 on 91,890 classes modulo $2^{18}$ of $j$.
  A deeper gap-one class includes $j=1$. This is a reduction to a
  smaller positive integer. The separate transfer to $S$ requires
  its own source guard. The new formula uses a later clock than the
  old inverse templates.
* [Shortest representations](research_directions/survivor-constraints-2026-12-12/SHORTEST.md). The actual
  prefix of a putative least counterexample must be shortest at its
  odd count and terminal ternary address, and must maximize the
  offset among ties, for every prefix with distinct inputs under the
  stated height premise.

Next attack the three affine forms on the complement of the
synchronized mergers. Preserve the exact parameter and the original
start. A uniform transition on the remaining classes or a structural
theorem about prefix optimality would advance the program. The
Mersenne complement is distinct from the earlier annulus. Keep the
lattice work paused pending an actual-source implication.

---

## Historical checkpoint of 9 December 2026

Branch status, user requests and next tasks below refer to that date.
The newer checkpoint takes precedence.

Date: **9 December 2026 — complete research guide and continuation handbook**.

## Current repository state

PRs #42, #43, #44 and [#45](https://github.com/vkuncak/collatz/pull/45)
are merged. The verified main baseline is
`59b2ffe9185bb72d2fff44e9c85cc4d72f9f7ee2`, containing the complete
assessment head `c38ffb1d8e4f9e50948881e68ef15661d2ea9ff5`.
There is no outstanding identified branch-only research import.

The active branch is `research/guide-2026-12-09`, based directly on that
main head. The [guide publication record](guide/PUBLICATION.md) records
its PR and verified published heads. Keep one active branch and one PR
to main. After it is merged, fetch main and verify ancestry before the
next checkpoint. Do not recreate the previous automatic stack.

The [branch registry](research_directions/BRANCHES.md) retains the older
branch audit. The lead owns Git and shared guidance; parallel work uses
separate owned files or directories.

## Latest user request and guide

The user requested a new document under `guide/` introducing the problem,
providing a rigorous tutorial and literature survey, stating key conditional
results as theorems, and preserving the rest of the project's results so
human and agent researchers can resume.

The complete deliverable is [guide/README.md](guide/README.md), with
[assembled Markdown](guide/collatz_research_guide.md) and a
[typeset PDF](guide/collatz_research_guide.pdf). It covers the sufficient-set
program, Mersenne and endpoint arithmetic, density and exact conditioning,
symbolic and ordinal methods, older families, formal scope, complex
dynamics, and precise next tasks. Its catalogues preserve all 2,024
baseline files, all 444 statement environments and 423 proofs in the
157-file report input graph, and 77 bibliography entries.

This is a synthesis and handoff checkpoint, not a new universal Collatz
reduction. Internal cross-review clarified hypotheses, clocks, product
place sets and complete case-split obligations. The original report,
mathematical sources, receipts and historical files are unchanged.
The exact new checks are in [guide/VERIFICATION.md](guide/VERIFICATION.md).

The [comparative assessment](research_directions/strategy-assessment-2026-12-09/README.md)
remains the decision record for the current research priorities.

The main recommendation remains **source-preserving forward/two-arm
mergers inside a proved sufficient induction domain**. Fixed-budget
ancestor languages and the exact word-pair compiler are enabling
tools. The next mathematical objective is a uniform family or a
well-founded resolver with a complete remainder, not construction of a
large generic regular expression.

## Established global contract

Use the shortcut map T and S={x>0:x=20 modulo27}. Monks et al.,
Theorem 6.4, places every divergent positive orbit and nontrivial
positive cycle in S. Strong induction within S closes the proof if
every nonbase S-member either is independently known to converge or
merges with a strictly smaller S-member.

An arbitrary smaller predecessor outside S does not close that
induction. It is usable only with an independently established
convergence result or a size-preserving transfer to the induction
domain. A different sufficient domain or rank is legitimate if all
new obligations and rank decreases are actually proved.

The complete universal certificate target remains unproved. Its
equivalence to Collatz is not, by itself, a reduction in difficulty.

## What the consolidated source tree establishes

| Component | Established result | Remaining obligation |
|---|---|---|
| Sufficient-set and residual report material | Exact global bridge, dyadic normalization, one-sixth and genuine two-arm families, unbounded inverse families, descending exit refinements and scoped length barriers | Coverage of every remaining source, with original target retained |
| Recursive constructor, PR #43 | Selected families at every ternary depth; fixed-source search collapses to one exact test; every source in exact annulus 17 fails the eligible EE-seeded constructor | Other certificates on that annulus; more eligible depth is not a new attempt |
| Annulus calibrations, PR #44 | Six actual returns at h=15,16,53 and six whole-progression extensions | Uniformity in h and treatment of every complementary refinement |
| Fixed-word compiler, PR #44 | Complete arithmetic for each supplied word pair, exact source intersections, original-size inequalities and normalized block coordinates | A successful word family for every remaining source |
| Endpoint and lattice report material | Uniform exclusions of specified growing families, source-window bounds, full-exposure interfaces and height diagnostics | Actual-source membership/charge bounds and the charge-to-small-pair implication |
| Current assessment | Precise priorities, derived guard/drift/tail criteria, modest exact bounded nonfindings | The merger-family existence and relative tail estimates remain open |

A complete system with finitely many convergent bases cannot use only
smaller direct ancestors. It would place infinite S in a finite union
of finite base orbits. Forward or genuine two-arm steps must occur,
unless an infinite base family is proved separately.

## Main residual target and improved source information

The current explicit stress class is

\[
v_3(x-20)=17,\qquad
\text{initial word }(111100)^h0000011,\qquad h\ge15.
\]

For every h it contains two nonempty CRT progressions. The prescribed
prefix stays above its original start through time 6h+7; this is a
finite-prefix statement, not nonconvergence.

With F(x)=(81x+65)/64 and G(z)=(9z+160)/128, the existing coordinates are

\[
x=(81\cdot64^h r-65)/17,\qquad
z_h=(3^{4h+6}r+2135)/2176,\qquad3\nmid r.
\]

Retain the full r guards from the
[generalized certificate note](research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md).
Residue guards repeat in h; ordinary size factors do not.

The new assessment derives the stronger source-preserving identities

\[
v_3(F^c(x)-F^c(20))=4c+17,\qquad
v_3(z_h-G(F^h(20)))=4h+19.
\]

These keep thirteen ternary digits discarded by the fixed affine
centers. Evaluations at 20 here are formal affine reference values,
not actual parity words of the integer 20.

For an inverse word J of total length d and odd count k, uniform S
guards follow from k<=4c+14 and J(F^c(20))=20 mod27. The exact target is

\[
y=\rho(x-20)+J(F^c(20)),\qquad
\rho=2^{d-6c}3^{4c-k}.
\]

For rho<1, check strict size at the least actual source of each
retained progression. A fixed early-clock certificate or exhaustive
partition would handle all longer stressed prefixes containing that
clock. The criterion is proved; a successful word or partition is not.

The bounded exact pilot checked c=1,...,5 through inverse length 30
with those uniform guard budgets. Its 9,973 terminal-S state records
contained no rho<1 record, so no intercept test was reached. Equality
records give the original reverse word and return x unchanged.
The coarse-center pilot likewise found no contraction. These results
do not exclude finer source partitions, larger clocks, longer words,
later meetings, or parameterized residual transitions.

The [probe and receipt](research_directions/strategy-assessment-2026-12-09/REVIEW.md)
record the complete finite scope. Do not expand these bounds without
a structural reason or treat these nonfindings as a universal barrier.

## Use the least-counterexample hypothesis

The report's canonical dyadic normalizer pi(z) is the smallest
S-member on the entire dyadic ray of z. For a least nonconvergent
x in S, the assessment derives

\[
\pi(x)=x,\quad v_2(x)<18,\quad
\pi(T^t x)\ge x,\quad \operatorname{oddpart}(T^t x)\ge x/2^{17}.
\]

The same condition holds for every actual merging ancestor coprime to 3.
Retain
this original-source-dependent guard and all previously certified
smaller mergers in the unresolved-state system.

A sound resolver needs complete initial coverage, exhaustive splits,
actual terminal certificates and a well-founded progress argument.
Finite parity realizability or a compatible 2-adic branch does not
supply a positive integer nonterminating orbit. Feature-only ordinal
ranks already covered by the report's obstruction are not new routes.

## Independent analytic target

For h=floor(b/3), N=2^(b-h), sample n_a=2^h a-1 with N<a<=2N,
and q=2b-h, let R_a count odd steps in the q-step tail from 3^h a-1.
Failure to descend below n_a by time 2b forces

\[
R_a-q/2\ge(2/\log_2 3-7/6)b-o(1)
=0.0951928404\ldots b-o(1).
\]

A sample-specific upper-tail estimate above any fixed smaller
positive linear threshold would prove the proposed relative descent
theorem. A sufficient stronger target is

\[
N^{-1}\sum_a e^{0.2(R_a-q/2)}\le C e^{0.01b},
\]

with C independent of b. It would give exponential failure decay.
The implication is proved; neither statistical estimate is proved.

The report already shows incompatible exponents for transferring an
all-time ambient growth estimate to this sample. Use a deadline-only,
survivor-specific or progression-specific estimate instead. Exact
weighted affine pushforwards after an earlier cut are a candidate
framework; their remaining free bits still end at time b.

## Preserved secondary and paused directions

A first actual Mersenne coefficient crossing with odd count at most
2^floor((10L-133)/143) already yields descent below N=2^L-1 for L>=14.
Any polynomial bound in L eventually fits. A crossing or smaller
merger on an explicit unbounded parameter set is a substantive next
pointwise target; its global closure remains separate.

Generic endpoint-lattice optimization remains paused. Four rows
already generate the full lattice at a fixed eligible anchor and
precision. Reopen with a theorem connecting actual excessive charge
to the required tiny odd pair, a sufficiently strong full-horizon
source carry bound, or a new source-forced compression theorem.
More rows or a different basis alone do not meet this condition.

## Preserved assessment, report and next mathematical checkpoint

The PDF remains the **484-page PR #42 edition**. Its mathematical
sources, manifest, build receipt and PDF are unchanged. The reading
guide links all later work and this assessment separately. No rebuild or new visual review of that 484-page report, historical-suite
replay or Lean verification is claimed by the guide checkpoint. Its own
new PDF has a separate build and rendered-page record.

The preceding assessment checkpoint used three internal assistant assessment
lanes, lead synthesis, focused independent checks of the derived
criteria, and an independent integer-numerator reproduction of the
small center probes. It is not external peer review. See
[REVIEW.md](research_directions/strategy-assessment-2026-12-09/REVIEW.md).

The next main research task is a complete early-clock partition or an
explicit unbounded source-preserving transition on the annulus,
retaining its whole complement and original target. The analytic
parity-tail criterion is the parallel secondary task. Later report
integration should put the exact coverage failures next to the family
constructions, with their quantifiers and proof status preserved.

The previous complete continuation checkpoint is available at the
[consolidated baseline](https://github.com/vkuncak/collatz/blob/4bab7cae93b9d7c131695c373714846a388629e5/CONTINUATION.md).
Earlier archived instructions retain historical scope and do not
override the current branch policy.
