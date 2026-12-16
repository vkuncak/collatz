# Collatz reduction certificates and rational coverage

**[What the binary experiments changed](binary_review.md)** gives the short
route through Chapters 64–90, the main open question and four ways
to combine results across the book.

[The minimum reverse binary transducer](binary_transducers.md)
counts the states for each fixed power of both Collatz maps. The
transient states measure repeated heights, the closed components
are the carries of multiplication by powers of three.

[The first return](landing_transducers.md) cannot be computed by a
finite transducer on ordinary digits, even on the sufficient class
alone. On bounded returns the size is exponential in the rise budget.

[Bounded clauses](regular_invariants.md) give an exact tradeoff
between the power of the transition and the size of a safety proof.

[Verifying a pair](paired_transducers.md) gives larger exponential
rates on both clocks. Counting distinct heights determines those rates.

[Sequential Boolean circuits](sequential_circuits.md) implement both
exponential state families with linear-size shared logic.

[Which carries can share a state?](carry_abstractions.md) classifies
exact abstractions and both input and output transformation sets.

[Descent from the low bits](height_automata.md) gives an exact Boolean
abstraction, its size and a circuit for a comparison on the actual orbit.

[Squaring a circuit](squaring_circuits.md) distinguishes the cost of
writing a definition, streaming the input and receiving all bits at once.

[What can finite automata prove about escape?](regular_escape.md)
characterizes common deadlines and shows why every fixed regular
cover retains entire paths that reach one.

[How much would one stack buy?](grammar_escape.md) shows that a
context-free separator exists exactly under a logarithmic bound on
coefficient stopping time. A single counter would then suffice.

[A smaller test for a late peak](recursive_peaks.md) applies contraction
twice. A linear coefficient deadline would settle the all-time peak
before that deadline, with no logarithm estimate needed.

[What can a count remember?](continuation_counts.md) characterizes
the exact state for counting. One count determines the entire Boolean
test when the remaining inputs are parities.

[How much storage does one survival bit require?](survival_machines.md)
classifies the exact states on ordinary digits. It compares four circuits
and gives a verified 23-bit lower bound at 64 steps.

[When does a height occupy a given rank?](time_rank.md) gives an explicit
pairing on integers, a count for every peak time and the product formula
for successful continuations. The pair preserves the final rise count.

[Working backwards from 1](backward_languages.md) builds the minimal
graphs for exact time and cumulative visits on padded binary input.
The first missing positive value stays 27 from step 16 through 69.

[Why the graphs must grow exponentially](backward_states.md)
shows how every allowed ternary class appears at a binary cut.
The pruned inverse tree supplies an identity matrix in the table of
answers to both finite reachability questions.

[Is the union regular?](regular_limit.md) proves that any regular
binary question unchanged by a shortcut step is constant on
positives. For eventual arrival at 1 a finite automaton exists
if and only if Collatz holds.

[Two orders of limits](fixed_cut.md) compares the deadline with
the number of possible high bits. At each fixed low depth the
unrestricted machine eventually distinguishes every forward
column. A different order gives a finite-table criterion for Collatz.

[The parity of the arrival time](arrival_phase.md) proves
nonregularity of both halves of the basin without assuming
convergence, and classifies visits on an arbitrary set of dates.

[Permitted dates for a first visit](first_dates.md) proves
that first arrival at 1 in any infinite set of dates with
infinite complement defines a nonregular binary language.

[Decision diagrams for unresolved starts](decision_diagrams.md)
derives the low-first node count and proves correctness of
iterating sets of unresolved heights. The experiments compare
bit orders, including exact minima on small instances.

[Decision diagrams on orbit parities](parity_diagrams.md)
counts 501 nodes through step 64 and gives a polynomial
construction at any fixed inverse comparison depth.

[How many starts escape both meeting tests?](isolated_starts.md)
proves the exact exponential rate for two clocks on high blocks,
including uniform height bounds in every progression of odd stride.

[Decision diagrams beyond one parity period](window_diagrams.md)
give a square-root bound in the number of passing words,
including after hiding the parities beyond the input width.

[An inverse search with extra time](credit_programs.md) returns
one instruction for a whole progression. A smaller visitor
on one positive lift implies a uniform formula on all of them.

[A count on every full period](credit_density.md) gives
a fixed positive share for a range of parity biases,
a uniform error bound and the exponent for ordinary counts.

[A tree of inverse records](record_tree.md) gives the eligible
deadlines, recovers a progression formula from the next node,
and counts first removals by the incoming edges.

## How long must we search to bound every future height?

[One drop certificate](drop_scan.md) proves convergence through
$2^{32}$ and certifies the all-time peak of that interval.
The latest first drop needs 447 shortcut steps. The highest
value first occurs at step 189. Five visits settle the least
start and best multiplier for that height at every later
deadline, allowing even starts beyond the checked range.
The universal computation has one native-evaluation axiom.
The same check rules out [cycles with fewer than 33 landings](local_periods.md).

The [first-drop counter](drop_scores.md) is exact through
125,742 steps on every start at least two. Its two increments
are minimal and its time boundary is sharp. A separate
kernel proof through 447 gives the 64-bit survivor count.

A [modular lookup](modular_screen.md) screens many
lifts together. The two-level version shrinks the stored
bitmap about 125-fold in the $2^{32}$ experiment.
The exact classification of higher bits explains which
part of a 64-bit search still needs a size restriction.
[Two ranks per prefix](count_dates.md) count first drops
on any partial period. The separate numerical experiment
continues the 64-bit count through step 73.
[Streaming the exceptions](stream_search.md) gives an exact
count with an explicit correction at arbitrary later times.
It also explains which asymptotic estimates give savings
for checking a proposed deadline.

A [binary digit constraint](digit_frequency.md) connects
finite arithmetic back to exact walks. In a nontrivial
shortcut cycle of length $t$, bit 31 must be set on at
least $31t/20852$ inputs. The finite inequality also
applies to a divergent path.

[Reading one column](bit_readings.md) characterizes eventual
periodicity from a single bit. It also proves that **every**
exact start at least $2^{63}$ must eventually show bit 63.
The argument works even if the trajectory never comes back down.

[Testing many zero positions](twelve.md) reduces unbounded
exact gain to one expanding word common to the requested
widths. Begin with the smallest machine. For $n\ge2$
omissions, the sharp lower bound on the highest
position is $\lfloor25n/2\rfloor$.

[Five missing positions](five.md). When an ordinary
trajectory gains a factor above $2^{128}$, its OR has
at least 59 of the low 64 bits set. The only extremal
set of omissions is $12,25,37,50,62$. An overflowing
64-bit machine lap needs at least 60 usable positions.

[Fourteen values cover twelve leading positions](top_bits.md).
Take the bitwise OR of any fourteen consecutive exact values.
It begins with twelve ones, or consists entirely of ones
if shorter. Both constants are sharp.

[Two missing bits limit growth](two_missing.md).
Twelve is the first separation where two fixed
positions can stay clear during arbitrarily large
relative gains. Every 64-bit lap with an overflow
has to show bits 52 through 62.

[Widths supporting one pattern](widths.md) eventually
repeat. Six odd inputs and one even input give a loop
precisely at widths $w\ge2$ congruent to 1 or 13
modulo 25. The same calculation yields exact paths
missing many digits while growing exponentially.

[Counting two columns](machine_criterion.md) gives an
equivalent formulation of unsigned termination at width
$b+1$. Ask whether the odd-count excess $5h-3t$ stays
bounded on exact walks with bit $b$ clear. The optimal
bound at bit 31 is 104. At bit 63 even finiteness is open.

[A return in the low bits](missing_height.md) relates
the largest possible gain and the time of the first
drop to unsigned termination. A single growing return
while bit $b$ stays clear forces exponentially growing
families of exact starts.

[The score proof](score_paths.md) controls the full
effect of the added ones on any high path of distinct
inputs. The multiplier is accurate within factors $e$,
$4/3$ and $10/9$ at floors $2^{32}$, $2^{63}$ and
$2^{96}$ respectively. At all budgets the two running
maxima agree for $k\ge64$ at the corresponding deadlines.

[The whole bound](global_residue.md) reaches all
distinct inputs greater than 1. The error factor is
below $e$, including at the first visit to 1 if there
is one. With this refinement the OR identity below
covers **every** binary column.

[Competing paths inside a binary lookup](inverse_sieve.md)
recover the best multiplier by a deadline and compare
smaller tables in a 32-bit interval experiment. The
unsigned version puts a constraint on the least
nonterminating input even after a wrap.

## A separate question about overflow

In the [unsigned loop](machine_words.md) a remainder replaces
the full numerator before division. We prove termination for
32-bit words, construct seven-step cycles for infinitely many
widths, count both zero basins at 32 and 64 bits and search
for short cycles at 64 bits. This finite recurrence has its
own [chapter](../lean/book/Chapter01A.html).
Keeping $k$ bits after exact division defines $R_k=W_{k+1}$.
The [modular comparison](machine_words.md#exact-agreement-across-a-starting-band)
uses $M$ to give the sharp deadline for agreement on an
entire band of starts. A cycle of $R_k$ with $3^h>2^p$ for
its $h$ odd steps out of $p$ characterizes unbounded gains
on exact segments missing bit $k$.

[An all-period sign test](wrap_multiplier.md) separates
cycles with a wrap from exact cycles by the ratio
$3^h/2^t$, using two rotations of a reciprocal sum.
[A loss for every overflow](overflow_count.md) follows from
the score proof. It gives a statement about the bitwise OR
of exact trajectories.

The [upper interval calculation](high_band.md) proves
that every 64-bit word reaches a value below $2^{61}$
within 96 steps. On **exact** orbits, at most 95 consecutive
values can show only 001, 010 or 011 in positions 63 through
61. One class modulo $2^{158}$ realizes the maximum. At
most 82 consecutive full values can lie in $[2^{61},2^{63})$.

## What a single date tells us about a large interval

[The kernel proof of the 64-bit peak](peak_interval.md) uses
71 residues and their pairs. The record at step 73 is
unchanged over 805,017,645,048,700,928 consecutive table
sizes. The first and last cutoffs are sharp. The inverse estimate
is exact through step 21 on the winning path and one too large
from step 22 through 73.

## What the inverse test can decide

For $T^s(v)=y$ at some $s\le n$, write $h$ for the
number of odd inputs. Let $p$ be the largest $3^h/2^s$
among these visits, $b$ the least start attaining it,
and $a$ the least start of any visit by $n$. With
$D=\lfloor y/p\rfloor$ the two effects separate exactly.

$$
             D-a=(D-b)+(b-a),\qquad a\le b\le D.
$$

* [Three dates per saved fall](fall_lag.md) suffice to
  test a missed record attained with any fixed positive fall
  count $b$ once $N\ge\max(2b,8(b-1))$. At most
  $k^{b-1}+\lceil b/8\rceil$ rows suffice. The same list
  works for every deadline in the same table.
* [A record after two falls](record_window.md) can be
  tested at any proposed date by inspecting three columns
  on at most $k+2$ rivals for $2^k\le N<2^{k+1}$.
  The height alone then gives the exact length of the run.
* [Last exits and sparse corrections](outside_cost.md)
  reduce the additional forward search to at most
  $\lceil b/8\rceil$ rows for the running maximum through
  the last date attainable with $b$ falls in a binary band.
  This uses the inverse test as given. Every first arrival
  from $x<N$ with at most $2(N-x)$ falls maximizes the
  multiplier even in a partial block.
* [One high endpoint detects a whole run](missed_runs.md)
  of missed records starting at the earliest possible
  date. The maximum at a **single time** determines
  whether a band has any successful cutoff. For each
  fixed run length of at least three the cutoffs have
  density zero but the successful bit lengths have
  density one. Both limits are formalized.
* [An exact maximum and the cost in extra rows](extra_rows.md)
  evaluate every early column, including partial blocks.
  A fixed horizon $n$ gives a period $2^n$ in table size
  for the cost of covering all first dates. The
  [least period](discovery_period.md) is exactly
  $2^n$ for $n\ge5$, even for the binary test of
  whether any extra row is needed.
* [Two cutoffs for each escaping component](component_thresholds.md)
  give a boundedness criterion using only new running
  records. At the same deadline [one extra bit](component_thresholds.md#a-certificate-for-every-future-height)
  lets a low predicted peak bound all future heights.
* [Delay and permanent misses](miss_schedule.md)
  gives the eventual increase in outstanding misses
  per step. The count at cutoff 32 is known at
  **every** date. It returns to zero at 58.
* [Eventual periodicity](repeating_error.md) holds for
  the entire triple $(a,b,D)$ along every path from a
  fixed start. Escape would give constants $a\le b<D$.
* [A finite run of correct estimates](exact_inverse.md)
  detects convergence. At the moving target $T^n(x)$
  with deadline $n$, any $L$ consecutive dates avoiding
  one satisfy $10Z\le L+45x$, where $Z$ counts the
  dates with $D=a$. One run of $5x+1$
  correct estimates forces a visit to one in that run.
* [Agreement of the clocks](clock_agreement.md) proves
  $b=a$ for all targets through deadline 1,024 and at
  every deadline if $D<2^{20}$. It excludes every odd
  exception through 646 rises (Lean, one native check).
* [One escaping component](escape_windows.md) would require
  at least five permanent multiplier winners in every sufficiently
  late block of three bit lengths. Four unresolved rows would
  be harmless in a successful test at arbitrarily late blocks.
* [A first arrival](rival_ranges.md) bounds the starts
  to consider, independently of the deadline for fixed
  initial row. [A fixed correction list](recovery_rows.md)
  recovers the set seen by every deadline in one dyadic
  table. The resulting maximum is a running maximum.
* [Adding a ternary period](target_shifts.md) to the
  **target** removes the second term while preserving
  the first. Even $b=a$ permits false negatives.
* [Adding a binary period](one_binary.md) to the
  **start** tests the winning property of a prescribed
  word. The pointwise criterion in manuscript 207 needs
  a failure for every fixed positive start. A density-one
  result could still leave infinitely many exceptions.
* [Changing the clock](odd_visitors.md) permits visitors
  of arbitrary duration with an odd-step budget. The
  improvement over manuscript 167 concerns the weighted
  mass of possible exceptions. Their existence remains open.

See the [next questions](../CONTINUATION.md#what-changes-in-the-research-plan)
and [formal scope](../lean/book/README.md#one-example-three-questions).

## Research overview

Understanding the behavior of the iterates and their bounds is a research goal in its own right, alongside the convergence question. [How high, and after how many steps?](fall_clock.md) compares shortcut time, the number of falls and landing depth. It gives an exact rule for the last two possible peak times and a theorem on reaching a height as early as possible with the fewest falls. The same time table estimates the running maximum at every deadline within a factor of $9/4$ for large starting bands. [The order of a word](fall_clock.md#the-cost-of-the-order-of-a-word) also bounds the peak between given endpoints. [A signed counter](fall_clock.md#when-the-word-orders-every-pair) selects one candidate per row in very long blocks for the running maximum.

[First arrivals](fall_clock.md#first-arrivals-above-a-band) and the [inverse-tree limit law](fall_clock.md#a-limit-law-for-the-union-of-growing-columns) give two different ways to let time grow. At a fixed cutoff new states per step eventually count escaping tails. With $N,h\to\infty$ and $h^{20}/N\to0$, distinct states per start have a common computable limit. [The positive tail coefficient](fall_clock.md#why-the-common-coefficient-is-positive) determines two power laws. For the corresponding finite-depth profiles, [explicit error bounds](fall_clock.md#the-time-needed-to-see-a-high-state) locate the transition in time and [a written argument](fall_clock.md#the-normal-transition-between-the-two-regimes-nolean) gives its Gaussian shape. [The conditional transfer](fall_clock.md#what-lean-needs-from-the-binomial-law) is proved in Lean with the binomial limit as an explicit premise.

[An integer family](fall_clock.md#sixteen-starts-become-a-family) counts the different values at least $27^n$ reached in at most $4n$ steps from starts below $16^n$. The estimate for actual tables is uniform in the height threshold. [Almost all the values carry half the sum](fall_clock.md#almost-all-the-values-carry-half-the-sum) explains why a cutoff of $432^n$ has this property for $256^n$ starts and $8n$ steps. [A second rule](fall_clock.md#height-at-the-moment-of-discovery) uses the first time each value appears. For $2^t=o(tN)$ its limiting share is one half. Applying both rules to the same list gives [four equal shares](fall_clock.md#two-tests-give-four-equal-shares).

[The top three values](fall_clock.md#the-last-three-entries-of-one-row) in the table with $2^t$ starts through $t$ steps occur only on the last row for $t\ge2$. Lower the target a little and [a binomial count](fall_clock.md#a-binomial-bound-uniform-up-to-the-maximum) gives the number of different high entries up to constant factors. Most of them first appear in a bounded number of final columns above the three-quarter threshold.

At the center, [the median time of first appearance](fall_clock.md#every-fixed-percentile-needs-a-square-root-of-time) lies a square-root number of columns before the deadline. In a longer table [two groups of high values](fall_clock.md#equal-counts-with-unequal-sums) have asymptotically equal counts and the same limiting proportions at fixed multiples of the cutoff. Only the later group keeps a positive share of the high sum. In units of the threshold [the two means](fall_clock.md#how-far-the-means-separate) grow as a square root and linearly. The [mean at the central height](fall_clock.md#the-interior-constant-and-the-boundary-mean) comes from the cost of classifying every value as small.

[Height and the time left](fall_clock.md#height-and-the-time-left) compares the sum of distinct values above a cutoff with their total time left at first appearance. Their ratio in units of the cutoff tends to $\tfrac34\log 3-\log 2$ over a range including the central height. At the top three entries the limit changes to $19/9$.

[Which columns matter?](fall_clock.md#three-laws-for-the-same-discovery-time) By halfway we eventually see almost all the distinct entries, half their sum and a vanishing share of their squares. The proof covers every real power $p\ge0$ and counts each value once, even when paths merge.

[Neighboring heights](neighbor_heights.md) compares all $2^t$ rows at time $t$. Almost all adjacent pairs have equal outputs by the earlier density result. The sum of their products is nevertheless only about a tenth of the sum of squares. Lean proves both limits and the three-step bounds. The tighter enclosure uses a separate integer calculation. The [sum over positive gaps](neighbor_heights.md#how-much-can-all-the-gaps-contribute) is strictly below one half. This gives isolated peaks and a uniform lower bound for the sum of squares of fixed linear combinations of shifts.

[Distinct isolated heights](isolated_peaks.md) counts each output once. With any fixed comparison radius and factor, the isolated heights near $3^{9t/10}$ have exponential growth rate $\log10-(9/10)\log9$. The Lean proof also applies to an executable list.

[A peak near two maxima](wide_peaks.md) computes a $k$-bit start that beats all its neighbors within $2^m$ by more than a factor of three, at both times $k-1$ and $k$, whenever $k\ge15m+122$. Its heights are within factors of 6 and 18 of the fixed-time maxima. The comparison factor and radius can also grow together.

[How many high starts stand alone?](many_peaks.md) considers $(t+1)$-bit starts at exactly $t$ steps. Among those reaching $3^{t-j}$ for $t\ge16^j$, all but a fraction at most $15j/2^j$ have a unique height and beat every neighbor to distance $2^{2^j}$ by more than a factor of $3^j$.

[How often does the same height occur?](fixed_falls.md) fixes the number $d$ of falls. From $(d+1)^2(d+2)$ rises onward, the number of different heights and the count at each multiplicity are exact polynomials of degree at most $d$. Chapter 16 starts with 12 and 13 reaching 5.

[Splitting by the last step](last_step_counts.md) bounds the number of distinct heights by $1+\binom{h+d-1}d$ for $d\ge1$ falls and $h$ rises. Equality holds exactly for $d\le3$, $h\le1$, or $(d,h)=(4,2)$.

[One degree per four additional falls](loop_spacing.md) gives the exact degree $\lfloor(d-2)/4\rfloor$ for the overlap of the two last-step groups at fixed $d\ge2$. Lean verifies the full proof, including the construction and the count of distinct heights.

[Comparing different fall counts](shortfall.md) shows when an entire family of difference tables can be read from a single smaller layer. With $d\ge4$ falls, the shortfall from $1+\binom{h+d-1}d$ has leading term $h^{d-3}/(d-3)!$.

[High entries and different heights](high_losses.md) relates the threshold $3^{t-d}$ to the maximum for $(t+1)$-bit starts. After $t$ steps, removing repeated entries costs a share asymptotic to $d/t$ for each fixed $d\ge2$. A count from the previous column predicts this loss to within a share of order $1/t^3$ for fixed $d\ge4$.

[Six missing heights](six_exceptions.md) gives an exact answer when we discard half the starts. Deleting every even start from $[j2^t,(j+1)2^t)$ removes just $\min(t,6)$ distinct heights after $t$ shortcut steps, for all $t,j\ge1$. The formula identifies each one.

[Three exceptions below a power of two](three_exceptions.md) settles the initial block. Restricting $1\le x<2^t$ to odd starts loses exactly three different heights from step five onward. Two are the same formulas at every time. The third depends on the parity of $t$.

[Which exact inverse costs occur?](inverse_lengths.md) Fix a target prime to three and at least two rises. From odd starts either every time from the minimum works, or exactly the delays one and three are missing. Two divisibility tests decide. If the odd source must also be prime to three, every delay from six onwards works at depth three or higher. Five can fail.

[Append bits to replay a record](binary_delays.md) Appending $d\ge6$ digits can replay a shortest odd path with at least three rises, or a strict record set at time at least four, with two different odd starts. A first-fall test excludes the largest start from winning any strict record after the bit length when that length is even.

[Comparing multipliers at a meeting](multiplier_order.md) gives every escaping component a unique representative after breaking ties by the smaller start. All trajectories are bounded exactly when every positive integer eventually fails a finite test on its parity word. The proof leaves the question of nontrivial cycles separate.

[How much height do the winners keep?](surviving_words.md) A vanishing fraction of the rows win, yet their distinct heights carry a positive limiting share of the sum of squares. The proof gives the exact threshold $p>\log_3 2$ for survival when each parity bit is independently odd with probability $p$.

[How late can a word first lose?](late_rivals.md) Lean bounds first meetings using two remaining rise counts and one signed integer. It proves an exponential error bound, real analyticity above the threshold and the accuracy of an integer approximation to the limiting share of squared heights.

[What happens at zero drift?](critical_words.md) At rise probability $\log_3 2$ the winning mass has order $n^{-1/2}$. Lean proves that the winners keep a positive total score in the limit even as their probability goes to zero.

[Which powers of heights matter?](height_powers.md) The full sum at time $n$ is asymptotic to $(1+3^s)^n/(1+s)$ for every fixed power $s>0$. The winning share has a threshold just below $1/2$, so even the square roots of winning heights retain a positive fraction.

[When does a winner discover its height?](first_winners.md) Every first appearance at the last step in a table of complete periods has a winning row. Every winning word becomes first in the last copy of a large enough table. At depth 19 exactly 75 periods are needed. An explicit two-logarithm hypothesis gives a polynomial number of periods at every depth.

[A discrete law for the earlier multiplier](ratio_law.md) Its ratio to the current multiplier on winning words eventually stops changing with probability one. Above $p=\log_3 2$, at most $m+1$ rational values carry all but exponentially small limiting mass.

[A small error that can hide the record](corner_records.md) Correcting the last $\lfloor n/3\rfloor$ rows makes the prediction exact. Left alone it misses the unique peak from 27 forever and, for almost every bit length, any all-time record in its smallest table.

[Weight first seen at one time](discovery_mean.md) For every positive real $s$ and $N\ge c2^n$ the sum of the $s$th powers of new heights at step $n$ has a limit on the scale $N^{s+1}((1+3^s)/2^{s+1})^n$. Its positivity threshold is about $0.4881$. Chapter 22 and Lean cover the limit, the threshold and a decreasing approximation to its constant.

[Adding the discovery layers](discovery_sums.md) A single sequence of finite integral means describes the whole power sum to within a vanishing error on the last column's scale, even when that scale shrinks. Counting by residues gives exactly the same finite sequence. [At power one](discovery_sums.md#at-one-there-is-a-common-intercept) the constant term is half a first moment. Below one the omitted tail detects the smaller threshold.

[One fixed start across all depths](fixed_copies.md) gives a rational cutoff working simultaneously for every number of binary periods. Every shortcut trajectory is bounded if and only if each pair of fixed low bits and fixed period count has a finite failure. For 27 one rule holds for 51 depths before all copies fail.

[A finite list for every deadline](rival_ranges.md) bounds all maximizing rivals without assuming escape. The executable first-visit test uses two short lists even with $9\cdot2^{58}$ rows.

[One correction list for every deadline](recovery_rows.md) repairs the inverse profile in a binary table and recovers all first dates and running maxima. In a table of $2^{46}$ rows, checking the last four alone misses a height.

[Moving the target](target_shifts.md) makes the best multiplier select the true minimum after just one ternary period. The remaining error repeats. At five steps the path from 27 to 71 has the largest possible error.

[One binary copy](one_binary.md) identifies the exact step when a smaller visitor appears. It connects the winning words with the boundedness criterion in [manuscript 207](https://rstation.ai/problems/collatz/papers/207/v1).

[One member of an odd cylinder](odd_visitors.md) decides whether an eventual winner passes the comparison on every positive start. The total exceptional weight is $o(2^{-h})$ at odd depth $h$, strengthening the estimate in [manuscript 167](https://rstation.ai/problems/collatz/papers/167/v1).

[How many rows can the inverse test miss?](fall_charges.md) Every row of error needs three rises and a fall. Through the latest time with $b$ falls, adding the last $b$ rows to the inverse test recovers the running maximum of a binary table. [Chapter 27](../lean/book/Chapter27.html) proves that eight is the exact worst error over all heights at deadline 51.

[The exact worst error](error_sweep.md) is now known for every deadline through 8,192. A shortest rival can be followed using two integers. [Chapter 28](../lean/book/Chapter28.html) includes a kernel example at 19 and native checks for the full range. At 8,192 the estimate can be 1,243 rows too high.

[An unconditional upper rate](error_law.md) bounds the maximum error divided by the deadline by $1/(6\ln3)+o(1)$. [Chapter 29](../lean/book/Chapter29.html) describes near equality using the number of rises along one path. The greedy word cost has this exact rate. Attainment by real targets at unbounded deadlines remains open.

[How large must the start be?](table_margin.md) For tables of polynomial size the inverse error per step stays strictly below the upper rate. One finite test gives the exact margin for locating all missed visits across table sizes and deadlines.

[Winning with a bounded multiplier](bounded_winners.md) gives a written proof [NoLean] that the largest inverse error grows linearly. Lean checks the implication from bounded winners, a winning prefix with no winning child and the arithmetic of skipping or recovering blocks.

[Adding the exceptions](visitor_sum.md) connects a faster fall clock to the odd map. For the exceptional fraction $E_h$ at depth $h$, the series $\sum_h 2^h E_h$ converges and $h\,2^h E_h\to0$. Both results are unconditional in Lean with Mathlib.

[When the clocks agree](clock_agreement.md) explains a
connection between the two periods. At **every** deadline
through $N$, first arrival repeats with binary period $2^n$
if and only if the inverse error repeats with ternary
period $3^n$. Both hold through $N=1024$. The equivalence
is in core Lean. The numerical range uses one native check.

[One component in every large band](escape_windows.md)
joins arrival time to the multiplier comparison. A visit
at or above $\lfloor3m/2\rfloor$ from below that cutoff
can be reproduced at least as early by a winning row in
$[m,5m/3]$ for $m\ge2^{500}$. This also bounds the
height and number of discoveries from a successful test.

[One joint winner or many reversals](shared_dates.md)
uses the same component and one bit length. Without a
joint winner many pairs of competing rows would have
to exhibit a different winner by time and by multiplier.
Their arrival times interleave. They give many distinct
deadlines breaking the ternary period at one target.

[The largest height with zero error](exact_inverse.md#the-largest-height-with-zero-error)
for a table of starts below $2^k$ is $3^k-1$ at deadline $k$.
This remains the limit even if we allow the deadline to vary.

[The list of errors on new heights](repeating_error.md#a-stable-list-for-each-finite-table)
is eventually constant for each table. Every late discovery
has positive error at its first date.

[The number of outstanding misses](miss_schedule.md#from-a-delay-to-an-exact-integer-growth-rate)
grows eventually by one per escaping component with no
active row. At cutoff 28 it ends with 54 permanent misses
and rate zero.

[Each escaping component](component_thresholds.md#the-interval-of-table-sizes)
contributes to that growth on just one finite interval
of cutoffs. [One observation at each large bit length](component_thresholds.md#a-certificate-for-every-future-height)
would be equivalent to boundedness of every trajectory.

[The least period at the first failure](extra_rows.md#the-first-failure-of-an-allowance) uses the change of parity on the last step. The test for seven extra rows first fails arbitrarily far out at time 51.

[Searching millions of cutoffs](missed_runs.md#a-search-with-one-candidate-per-fall-position) gives $M(23,26)=96499056779$ from 24 candidate positions.

[Three further steps after complete blocks](discovery_period.md#complete-blocks-and-three-further-steps) identify the single possible missed height and its only visitor.

[One fifth in the last column](power_limit.md) gives the exact limit for the share of the squares first seen at the last step. The [Lean proof](discovery_sums.md#above-one-the-last-column-has-a-positive-share) covers the power limit and the distribution of time left. The joint law involving normal fluctuations remains [NoLean]. Lean verifies the [uniform distribution of the least starts](biased_sources.md) even for biased parity words with an arbitrarily long prescribed prefix.

A [search by deadline](fall_clock.md#a-list-for-all-later-records) keeps a sparse list for every later record. It leads to [the exact 64-bit maximum through step 73](fall_clock.md#the-64-bit-example).

[How many small values must a short cycle contain?](short_values.md) Below 332,185,122,221 steps, a cycle with minimum at least $2^{71}$ needs at least 176,343,254 different odd inputs below $2^{75}$. The proof counts values by shifting the start of a cyclic word.

[When is the multiplier enough to find a smaller source?](inverse_word.md) The longer inverse word test and the test on a suffix give a formal list of possible step and odd counts for short cycles with large minima.

[How many jumps before a return to the start?](local_periods.md) Lean proves 17 with the standard axioms and 23 with one native calculation. Both use the local interval proof.

[How much do the added ones matter?](return_charge.md) A sharp local estimate yields a tradeoff between shortcut steps and visits to $20\bmod27$.

[What does a common return say about cycles and least counterexamples?](cycle_bound.md) This supplement separates the bound of 98 landings under two external inputs from the restricted convergence results beyond $2^{71}$.

[Halving in base 3/2](rational_digits.md) supplements §64. It gives an optimal three-state rule for right-to-left immediate output and the exact number of matching digits after a parity word. See [the other Lean projects and underlying literature](../research_directions/related-work-notes-2026-12-12/10-formalizations.md).

[Coordinated climbs of the shortcut map](coordinated_climbs.md) supplements the PDF with an almost-every-size theorem, upper and lower bounds on windows of initial climbs, a 238-bit witness and the precise scope of the Lean proofs.

[Collatz in Lean](../lean/book/README.md) is an offline HTML textbook. Chapters 1–4 cover the maps, modular returns, sharp growth and certified search. Chapters 5–13 connect the research to its Lean statements.

[Read the 609-page report](collatz_ordinal_report.pdf) · [Start with the guide](../guide/README.md) · [Resume the investigation](../CONTINUATION.md)

**[First-return predecessors and inverse optimization](landing_predecessors.md)**
continues Part XIV outside the PDF. It includes the sharp bound of
eleven even steps for the least predecessor, the failure of greedy
descent and the polynomial-time inverse for two landings. See the
[proofs](../research_directions/landing-weights-2026-12-13/README.md) and [Lean scope](../lean/README.md#two-first-returns).

**Follow-up to §95, outside this PDF.** [Ranking marked returns](../research_directions/optimal-prefixes-2026-12-13/RANKING.md)
gives an executable pair, a rank on the set of incoming sources
and a six-class restriction on low missed jumps. [The cycle and
landing comparison](../research_directions/optimal-prefixes-2026-12-13/CYCLE_RANKS.md) relates
three clocks and gives bounds within a first lap. Read the
[Lean scope](../lean/README.md#ranking-marked-returns) for the
finite table and its axiom dependency. A uniform bound on missed
decreases remains open.

**Part XIV, pages 486–489**, continues the [605-page edition](https://github.com/vkuncak/collatz/tree/edcf37d97a57742d87ff505f150f6fa300dbbf1c/research_report). Read [the new sections](sections/finite_tuples.tex), [the tuple analysis](../research_directions/optimal-prefixes-2026-12-13/TUPLES.md) and [the Lean inventory](../lean/README.md#finite-tuples-and-sparse-tests).

| Pages | Question | Result |
|---|---|---|
| 486–487 | Where might a tree rank apply? | §94 defines ordered marks, accounts for shortcut time, and applies Inselmann's trajectory estimate. |
| 487 | What follows from a rank below a fixed $\omega^k$? | §95 gives an explicit time budget even with a bounded number of missed decreases. The effectiveness interpretation assumes primitive recursive coordinates and budget. |
| 488–489 | Can hard trajectories be isolated? | §96 selects widely spaced marked states under a separate no-cycle hypothesis, then gives a test on original sources without that hypothesis and a simultaneous residue transfer. |

**Part XIII, pages 481–485**, continues the [600-page edition](https://github.com/vkuncak/collatz/tree/6326e3cd2207a630d2dde2fb1f9e5d42c9241efd/research_report). The [new proofs](sections/optimal_prefixes.tex) separate a sufficient condition checked in Lean from the open task of verifying its premise. See the [Lean inventory](../lean/README.md#optimal-prefixes) and [literature comparison](../research_directions/optimal-prefixes-2026-12-13/RELATED.md).

| Pages | Question | Result |
|---|---|---|
| 481–482 | How long do we have to test one source? | §90 proves a sufficient linear horizon in its bit length, including repeated laps. |
| 482–483 | Can optimality outlast the input bits? | §91 gives powers of two past the factor $4/3$ and indices of binary weight two with any prescribed later factor. |
| 483–484 | What can two paths share before meeting? | §92 gives the signed orbit, an edit bound and three tests under a physical floor for one aligned mismatch. |
| 484–485 | How rare are these prefixes and entry dates? | §93 proves the same root under two simultaneous minima and bounds first entries at fixed charge. |

**Part XII, pages 475–480**, follows the [594-page edition](https://github.com/vkuncak/collatz/tree/6ecda36918e14a55f3557c481b76c067361ec8ac/research_report). Read [the new sections](sections/inverse_competition.tex) alongside the [literature comparison](../research_directions/inverse-competition-2026-12-13/LITERATURE.md) and [Lean inventory](../lean/README.md#inverse-competition).

| Pages | Question | Result |
|---|---|---|
| 475–476 | Can a source lose without descending? | §86 gives a smaller competitor at every depth on an infinite family and sharpens the prefix bound to one. |
| 476–477 | Does being least forbid an interior word? | §87 embeds every word of length $m$ in $7m+5$ bits. |
| 477–479 | How many distinct odd images are there? | §88 proves the upper exponential endpoint of Alhawarat and Schimmelpfennig is exact using Leen's entropy theorem. |
| 479–480 | Can density identify a least failure? | §89 distinguishes the exact survival rate from the smaller rate for outputs bounded below by a fixed proportion of the start. |

**Part XI, pages 467–474**, follows the [586-page edition](https://github.com/vkuncak/collatz/tree/5fa789f84dd7b5a8860a43b18c86b23c20943a84/research_report).
The [Lean inventory](../lean/README.md#sequences-and-record-predecessors) and [axiom check](../lean/transitions_verification.txt) distinguish formal statements from the general written arguments.

| Pages | Question | Result |
|---|---|---|
| 467–468 | How much freedom do terminating paths have? | [§82](sections/sequence_patterns.tex) prescribes both clocks and counts arrivals from every progression. |
| 469–470 | Would longer windows give an ordinal rank? | [§83](sections/sequence_patterns.tex) rules out every fixed window in any radix, even across one genuine landing. |
| 470–473 | Can one compute the least record predecessor at every depth? | [§84](sections/record_sequences.tex) bounds the balance deficit, gives the two- and three-record laws and proves computable densities. Negative inverse searches may remain undecided. |
| 473–474 | How scattered must changes to a mechanical word be? | [§85](sections/record_sequences.tex) proves super-square-root separation for hypothetical long cycles. |

**Part X, pages 458–466**, develops the return maps and verified
interval after the [577-page edition](https://github.com/vkuncak/collatz/tree/ef9fc8a6dd8fdc7ba4e1d9495cfec8ce93b7b631/research_report).
The [computation comparison](../research_directions/certified-prefix-2026-12-12/COST.md) distinguishes
the original kernel theorem, a separately timed native check and
published distributed verification.

| Pages | Question | Main argument |
|---|---|---|
| 459–461 | Which sampling rules control growth? | [§79](sections/shifted_sampling.tex) gives the shifted branch, the record clock and the limits of fixed-run arguments. |
| 462–464 | Which starts can we eliminate together? | [§80](sections/prefix_verification.tex) lifts unequal clocks, proves the interval through $2^{22}$ and counts a residual family at 64 bits. |
| 465–466 | What explains the difference in cutoffs? | [§81](sections/verification_cost.tex) compares identical predicates and published work units. It checks the lookahead guard and the recursive-sufficiency argument. |

**Part IX, pages 418–457**, follows the [previous 535-page edition](https://github.com/vkuncak/collatz/tree/bbed05035c6a3c9ea3f3a148054ee7205b342bf5/research_report). Its main formal result reduces convergence to a computable set of density zero. The later two-sided estimates give a strict power saving in ordinary mathematics. The conjecture remains open.

## Reading Part IX

| Pages | Question | Main argument |
|---|---|---|
| 419–425 | What does the new map remember? | [§65](sections/landing_index.tex) defines the index map. [§66](sections/landing_sparse.tex) proves the nested theorem, a common cycle witness and a terminating adaptive return. |
| 425–432 | How does this relate to prior work? | [§67](sections/landing_prior.tex) distinguishes mergers, visits and backward paths. [§68](sections/landing_modify.tex) answers the two modification questions. [§69](sections/landing_ballot.tex) sharpens the counting estimate. |
| 433–440 | Which actual starts descend? | [§70](sections/landing_partners.tex) gives smaller adaptive partners. [§71](sections/landing_unit.tex) proves the sharp bounded comparison and a four-halving obstruction for induction in the entire progression. |
| 441–446 | How many distinct endpoints survive? | [§72](sections/landing_energy.tex) combines binary and ternary constraints using additive energy. [§73](sections/landing_images.tex) proves a uniform estimate for images and single trajectories. |
| 447–451 | Can one force visits below the entropy exponent? | [§74](sections/landing_seed.tex) gives a second return map. [§75](sections/landing_past.tex) counts histories. [§76](sections/landing_uniform.tex) gives a recurrent set with uniform sparsity on translated intervals. |
| 452–453 | How do the density estimates in [Tao’s talk](https://terrytao.wordpress.com/wp-content/uploads/2020/02/collatz.pdf) compare? | [§77](sections/landing_tao.tex) separates predecessor counts, heights and distinct values. It also transfers fixed targets to indices. |
| 454–457 | How long until a very small landing? | [§78](sections/landing_tao.tex) transfers first-passage laws to the index map and derives a sharp time in logarithmic density. The natural-density extension uses a separate external result. |

## Reading Part VIII

The result codes below follow the research notes. R0–R7 in this part are local to the report. The guide uses its own chapter identifiers.

| Pages | Question | Main argument |
|---|---|---|
| 369–379 | What does the induction require? | [§51](sections/december_strategy.tex) gives the exact fixed-pair domains, recursive inverse families, failure at valuation 17, six forward returns and the conditions on a complete resolver. |
| 380–382 | What must a least counterexample satisfy? | [§52](sections/december_least.tex) bounds the cumulative correction by $5/4$ above an explicit height and derives the shortest representation test at each eligible prefix. It also gives a separate count on full binary refinements. |
| 383–393 | How long could a merger take? | [§53](sections/december_early.tex) bounds the odd-count excess. [§54](sections/december_late.tex) controls arbitrarily long incoming paths. [§55](sections/december_density.tex) and [§56](sections/december_delay.tex) bound the relative density of early success, including any further prescribed run of odd steps. |
| 394–402 | How can two ascents be compared? | [§57](sections/december_align.tex) gives the explicit finite families. [§58](sections/december_coalescence.tex) proves the affine coalescence theorem. [§59](sections/december_applications.tex) transfers it to actual Mersenne parameters and a separate comparison inside $S$. |
| 403–405 | Can one choose the smaller member before seeing the tail? | [§60](sections/december_bridge.tex) gives $(9x-103)/16$, the two continuations after the exact odd run and the equivalence of unrestricted $k,9k+2$ intersection with Collatz. |
| 406–409 | What happens beyond the free digits? | [§61](sections/december_descent.tex) proves the relative test in guide equation (6.11), first descent concentration and the progression theorem. The asymptotic threshold is ineffective. |
| 410–415 | What can be proved at individual exceptions? | [§62](sections/december_individual.tex) restricts repeated factors and unequal clocks. [§63](sections/december_allgaps.tex) constructs actual parameter classes delaying every smaller Mersenne comparison simultaneously. |
| 416–417 | How does one compute the next visit to 20 modulo 27? | [§64](sections/december_return.tex) proves termination of the search and exact preservation of cycles. See the [Lean project](../lean/README.md) for the executable map and its formal proofs. |

The development in Parts I–VII and the appendices retains the earlier hypotheses, conditional results and historical questions. The introduction and §51 point to the later answers. All 444 earlier statement environments and 423 proof environments are preserved verbatim.

## Reproduction and scope

Run from the repository root with Python 3 and either TeX Live with `latexmk` or Tectonic.

```sh
python3 research_report/check_sources.py
python3 tools/check_historical.py
bash research_report/build.sh
```

The [source manifest](source_manifest.json) pins 1,509 paths at [the research checkpoint](https://github.com/vkuncak/collatz/tree/b356cdfdd4a8b8b57424101dc4e7f3b4148c1eeb). The [build record](report_validation.json) covers all 192 TeX inputs, including all 537 statement and 513 proof environments of the preceding edition verbatim. The present totals are 544 and 520 respectively.

The [sparse verification](../lean/sparse_verification.txt) and [modification verification](../lean/modification_verification.txt) are separate Lean 4.37.0-rc1 runs. That earlier replay covers 38 modules. Part X uses [the shifted-run receipt](../lean/shift_verification.txt) and the separate [interval](../lean/prefix_merge_verification.txt) and [lifting](../lean/prefix_lift_verification.txt) replays. The [new proof notes and commands](../research_directions/sparse-descent-2026-12-12/README.md) identify the finite certificates and the ordinary mathematical arguments. Historical integrity checks do not rerun the historical Lean projects or any external verification of convergence.
