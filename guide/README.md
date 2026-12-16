# Collatz research guide

[Reading the input one bit at a time](binary_transducers.md)
computes any fixed number of shortcut or ordinary steps with
three integers. Why does the smallest machine still grow exponentially?

An optional [machine arithmetic detour](machine_words.md)
asks what changes when a numerator **wraps before division**.
The same step results from keeping $w-1$ bits **after**
the exact shortcut. [Chapter 1A](../lean/book/Chapter01A.html)
uses $M$ to locate the first possible disagreement and
a machine cycle to construct large exact gains.

[Three bits and a sharp deadline](high_band.md) shows how
a 64-bit search also bounds runs of patterns on **exact**
orbits of arbitrary size. A longest run has 95 values.
The exact interval and height results use the full numerator.

[A bit of the exact walk](digit_frequency.md) uses a
finite machine as an auxiliary calculation. It bounds
how often bit 31 must be set on a counterexample.
[What a single column can tell us](bit_readings.md)
explains how to reconstruct a start, detect eventual
periodicity, and force a visit to bit 63.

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

[The error in a parity prediction](score_paths.md) can
be bounded independently of time on any high path without
repeated inputs. This gives minimum fall count at every
record from $k=64$ and bounds on possible rival starts.

[An exact path and its binary columns](global_residue.md)
combines these ideas. Up to time $n\ge x>0$ the bitwise
OR of all values has a one in every position through
the top bit of the largest value. On a cycle one lap
suffices.

[Checking several earlier starts at once](inverse_sieve.md)
uses a small ternary table inside a binary sieve. It
illustrates how a convergence test can discard additional
starts and what needs care in unsigned arithmetic.

## Which comparison do we need?

* **An absolute interval and its all-time peak.** The
  [same proof](drop_scan.md) gives convergence through
  $2^{32}$ and the earliest all-time record. Five visits
  settle the inverse problem for every deadline from 189
  on. The numerical upper bounds use one native Lean check.
  The same check rules out [cycles with fewer than 33 landings](short_periods.md).
* **A first drop detected by parity.** An [integer counter](drop_scores.md)
  works through 125,742 steps for all starts at least two.
  The exact count of starts still waiting after 64 steps
  uses kernel checks alone. A [modular sieve](modular_screen.md)
  checks a whole group of starts by one cyclic lookup.
  [Counting by modular sums](count_dates.md) continues
  past the first 64 parities without enumerating the starts.
  [Reporting the survivors](stream_search.md) separates the
  costs of counting, listing and checking a proposed deadline.
* **A short deadline on a huge interval.** With 64-bit
  inputs, [71 residues and their pairs](peak_interval.md)
  settle the maximum through step 73. The kernel proof
  also gives every table size with this peak and the
  entire sequence of inverse estimates on the winning row.
* **A height at a specified time.** Compare the five-bit
  starts [27 and 31](../lean/book/results.html#r-fixed-time).
  Both reach 242, at times eight and five. Changing the
  column changes which one wins. Now [end the table
  at 27](missed_runs.md). Its endpoint at time eight
  detects three missed running records in a row.
  At any proposed date, [a test on three columns](record_window.md)
  settles two-fall runs such as the four records from 111.
  For [any fixed positive fall count](fall_lag.md), we need
  only polynomially many starting rows under a size condition.
* **The first visit to a specified height.** For 71 by
  step five, the [best multiplier](target_shifts.md)
  belongs to the least start 27. Dividing by that
  multiplier still gives the wrong starting row. See
  [how to correct a whole table](recovery_rows.md).
* **Rechecking starting rows.** To recover all discoveries
  through step 51 from starts below 28, add just
  [19, 23 and 27](outside_cost.md) to the inverse test.
  For a budget of eight falls even 27 alone suffices.
  Trying a few existing rows and increasing the number
  of rows allowed by the predictor are different operations.
* **A smaller visitor on one trajectory.** Add $2^n$
  to a fixed $x$ before running $n$ steps. The
  [race to 101](one_binary.md) shows how a smaller visitor
  can win before the larger start ever drops. For the
  odd map, [compare 7 with 29](odd_visitors.md) and
  count odd inputs instead of elapsed steps.
* **Accuracy on one fixed trajectory.** Leave $x$
  unchanged. Track the [least start of each successive
  height](exact_inverse.md) and compare it with the
  rounded estimate. A run of $5x+1$ correct answers
  forces a visit to one within the run. The
  [errors eventually repeat](repeating_error.md)
  even on a hypothetical escape.
* **Giving a missed height extra time.** Compare
  the [same peak at two cutoffs](miss_schedule.md).
  At cutoff 32 it is first predicted three dates
  late. At cutoff 28 it is never predicted.
* **Giving the estimate extra rows.** At the same
  deadline [one more bit](component_thresholds.md)
  covers every original visit when $k\ge500$. A single
  observation can then bound every future height.
  We can also [price each extra row](extra_rows.md).
  Some tables need eight through step 51 even with
  all the records right. For the question whether
  **any** allowance is needed, the [full period](discovery_period.md)
  is necessary at every deadline from five on.

[When the clocks agree](clock_agreement.md) relates the
second and third comparisons. At **any** positive start through
1,024 steps the multiplier test and both uniqueness
tests give the same answer. This leaves room for a
large rounding error even on the correct row.

[Where would the winners of one escape have to be?](escape_windows.md)
Every sufficiently late block of three bit lengths would
need at least five winning starts from its component.
Counting winning visits can also bound the step of the
last new value in a whole table.

The [research plan](../CONTINUATION.md#what-changes-in-the-research-plan)
explains why an excellent estimate for most entries can
still leave one record, or one infinite trajectory, unresolved.

## Research overview

Understanding the behavior of the iterates and their bounds is a research goal in its own right, alongside the convergence question. [How high, and after how many steps?](fall_clock.md) compares shortcut time, the number of falls and landing depth. It gives an exact rule for the last two possible peak times and a theorem on reaching a height as early as possible with the fewest falls. The same time table estimates the running maximum at every deadline within a factor of $9/4$ for large starting bands. [One path with both endpoints known](fall_clock.md#why-some-words-reach-a-higher-peak-sooner) gives a complementary peak bound. [The counter](fall_clock.md#can-an-integer-counter-select-the-peak) selects one candidate per row in very long blocks.

[An integer family](fall_clock.md#a-high-count-with-no-rounding-of-the-question) counts the different values at least $27^n$ reached in at most $4n$ steps from starts below $16^n$. The estimate for actual tables is uniform in the height threshold. [Almost all the values carry half the sum](fall_clock.md#almost-all-the-values-carry-half-the-sum) explains why a cutoff of $432^n$ has this property for $256^n$ starts and $8n$ steps. [A second rule](fall_clock.md#write-the-time-on-each-entry) uses the first time each value appears. For $2^t=o(tN)$ its limiting share is one half. Applying both rules to the same list gives [four equal shares](fall_clock.md#two-tests-give-four-equal-shares).

[The top three values](fall_clock.md#the-four-largest-entries) in the table with $2^t$ starts through $t$ steps occur only on the last row for $t\ge2$. Lower the target a little and [a binomial count](fall_clock.md#how-many-entries-come-close) gives the number of different high entries up to constant factors. Most of them first appear in a bounded number of final columns above the three-quarter threshold.

At the center, [the median time of first appearance](fall_clock.md#how-late-is-half-the-high-list) lies a square-root number of columns before the deadline. In a longer table [two groups of high values](fall_clock.md#same-proportions-very-different-sums) have asymptotically equal counts and the same limiting proportions at fixed multiples of the cutoff. Only the later group keeps a positive share of the high sum. In units of the threshold [the two means](fall_clock.md#when-the-two-averages-part-company) grow as a square root and linearly. The [mean at the central height](fall_clock.md#the-high-mean-from-the-cost-of-saying-yes) comes from the cost of classifying every value as small.

[Height and the time left](fall_clock.md#how-many-steps-are-left) compares the sum of distinct values above a cutoff with their total time left at first appearance. Their ratio in units of the cutoff tends to $\tfrac34\log 3-\log 2$ over a range including the central height. At the top three entries the limit changes to $19/9$.

[Which columns matter?](fall_clock.md#which-columns-matter) By halfway we eventually see almost all the distinct entries, half their sum and a vanishing share of their squares. The proof covers every real power $p\ge0$ and counts each value once, even when paths merge.

[Neighboring heights](neighbor_heights.md) compares all $2^t$ rows at time $t$. Almost all adjacent pairs have equal outputs by the earlier density result. The sum of their products is nevertheless only about a tenth of the sum of squares. Lean proves both limits and the three-step bounds. The tighter enclosure uses a separate integer calculation. The [isolation theorem](neighbor_heights.md#one-row-and-a-crowd-of-neighbors) gives a positive share of the squares to heights exceeding every neighbor in a fixed window by any prescribed factor.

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

[Adding the discovery layers](discovery_sums.md) A single sequence of finite integral means describes the whole power sum to within a vanishing error on the last column's scale, even when that scale shrinks. Counting by residues gives exactly the same finite sequence. [At power one](discovery_sums.md#a-second-term-for-the-sum-of-the-heights) the constant term is half a first moment. Below one the omitted tail detects the smaller threshold.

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

[Which estimates are exact?](exact_inverse.md) Only two
parity patterns suffice to test this on the least row.
The last height allowing an exact estimate from below
$2^k$ is exactly $3^k-1$, over **all** deadlines.

[The error on a fixed path](repeating_error.md)
is eventually periodic. Even the list of errors at
**newly discovered heights** becomes constant when
the table stays fixed.

[Which misses are permanent?](miss_schedule.md) One
delay per visible component gives the growth rates of
the predicted heights and the outstanding misses.

[When does a table see arbitrarily high values?](component_thresholds.md)
Every escaping component would have two thresholds.
A table ending with the least escaping start would
lose every sufficiently high record.

[Exact maxima between powers of two](extra_rows.md) explains why all the records can be right while the prediction misses other heights.

[One high endpoint and a whole run of records](missed_runs.md) gives an exact test and a search over fall positions. The cutoffs are sparse. Almost every bit length has examples.

[When can we trust every prediction?](discovery_period.md) uses two routes to 71 to explain why the shortest useful path can change the answer.

[One fifth in the last column](fall_clock.md#one-fifth-in-the-last-column) gives the exact limit for the share of the squares first seen at the last step. The [Lean proof](discovery_sums.md#why-do-cubes-answer-a-question-about-squares) covers the power limit and the distribution of time left. The joint law involving normal fluctuations remains [NoLean]. Lean verifies the [uniform distribution of the least starts](../research_report/biased_sources.md) even for biased parity words with an arbitrarily long prescribed prefix.

A [search by deadline](fall_clock.md#can-we-discard-almost-all-starts-before-following-the-long-part) keeps a sparse list for every later record. It leads to [the exact 64-bit maximum through step 73](fall_clock.md#a-calculation-with-64-bit-starts).

[Counting each visited state once](fall_clock.md#a-limit-we-can-prove-without-assuming-convergence) leads to a common limit for a growing number of shortcut steps. [Chapter 13](../lean/book/Chapter13.html) follows this count from eight starts to [two tail laws](fall_clock.md#why-there-really-is-a-tail) and [the time needed to see them](fall_clock.md#a-time-scale-for-seeing-high-values). Doubling a very high threshold roughly halves the limiting count above it per start. [The transition proof](fall_clock.md#the-precise-binomial-input) separates the classical binomial limit from the Collatz argument checked in Lean.

[How many small values must a short cycle contain?](short_values.md) Below 332,185,122,221 steps, a cycle with minimum at least $2^{71}$ needs at least 176,343,254 different odd inputs below $2^{75}$. The proof counts values by shifting the start of a cyclic word.

[When is the multiplier enough to find a smaller source?](inverse_word.md) The longer inverse word test and the test on a suffix give a formal list of possible step and odd counts for short cycles with large minima.

[How many jumps before a return to the start?](short_periods.md) Lean proves 17 with the standard axioms and 23 with one native calculation. Both use the local interval proof.

[How much do the added ones matter?](return_charge.md) A sharp local estimate yields a tradeoff between shortcut steps and visits to $20\bmod27$.

[What does a common return say about cycles and least counterexamples?](cycle_bound.md) This supplement separates the bound of 98 landings under two external inputs from the restricted convergence results beyond $2^{71}$.

[Where else is Collatz being formalized?](formalizations.md) This supplement to the related work follows [the papers behind the code](../research_directions/related-work-notes-2026-12-12/10-formalizations.md) and explains how to recognize a visit by its last three digits in base $3/2$.

[Can a trajectory climb higher by falling occasionally?](coordinated_climbs.md) The new supplement to the guide works through the twenty-step example, successive peaks and the question about a fixed power gain.

[Collatz in Lean](../lean/book/README.md) is an offline HTML textbook. Chapters 1–4 cover the maps, modular returns, sharp growth and certified search. Chapters 5–13 connect the research to its Lean statements.

[Read the guide](collatz_research_guide.md) · [Open the PDF](collatz_research_guide.pdf) · [Read the research report](../research_report/README.md) · [Run the Lean project](../lean/README.md) · [Resume the research](../CONTINUATION.md)

The **13 December 2026** edition includes sparse returns, finite tuples, finite horizons, signed mergers, inverse competition, exact image rates, prescribed arrivals, digit windows and cycle words. **The conjecture remains open.** The guide keeps original targets, actual parity guards and the difference between relative density and coverage of each input visible throughout.

## Where to start

| Goal | Guide | Full argument |
|---|---|---|
| Find the least source of one or two landings | [Worked supplement to §§4.40 and 7.6](landing_predecessors.md), outside the PDF | [48 rules](../research_directions/landing-weights-2026-12-13/MINIMUM.md), [two-return algorithm](../research_directions/landing-weights-2026-12-13/RECONSTRUCT.md) and [report supplement](../research_report/landing_predecessors.md) |
| Apply rule removal to arithmetic returns | Follow-up to §§4.40 and 7.6, outside the PDF | [Rank and six-class theorem](../research_directions/optimal-prefixes-2026-12-13/RANKING.md), [cycles and landings](../research_directions/optimal-prefixes-2026-12-13/CYCLE_RANKS.md) and [Lean checks](../lean/README.md#ranking-marked-returns) |
| Locate exceptional visits and test an ordinal rank | §§3.16, 4.39–4.40 and 6.24, S59–S62 and D26 | [Excursions](../research_directions/optimal-prefixes-2026-12-13/HYDRA.md), [finite tuples](../research_directions/optimal-prefixes-2026-12-13/TUPLES.md) and [Lean](../lean/README.md#finite-tuples-and-sparse-tests) |
| Compare a single source with all shorter rivals | §§4.36–4.38, S55–S58 | [Optimality](../research_directions/optimal-prefixes-2026-12-13/README.md), [examples](../research_directions/optimal-prefixes-2026-12-13/BEYOND.md) and [Lean](../lean/README.md#optimal-prefixes) |
| Check the relation to prior work and the density refinements | §§3.15 and 6.23, D24–D25 | [Literature](../research_directions/optimal-prefixes-2026-12-13/RELATED.md), [counts](../research_directions/optimal-prefixes-2026-12-13/UNIFORM.md) and [first entries](../research_directions/optimal-prefixes-2026-12-13/ENTRIES.md) |
| Follow a least source through first records | §§4.34–4.35, S51–S54 | [Competition](../research_directions/inverse-competition-2026-12-13/README.md) and [Lean scope](../lean/README.md#inverse-competition) |
| Understand the exact rates and the literature | §§3.14 and 6.21–6.22, D22–D23 | [Odd images](../research_directions/inverse-competition-2026-12-13/ODD_RATE.md) and [first records](../research_directions/inverse-competition-2026-12-13/RATE.md) |
| Prescribe exact first arrivals and growth words | §§4.31 and 6.19, S47 and D20 | [Report §82](../research_report/sections/sequence_patterns.tex) and [terminating replay in Lean](../lean/Collatz/Replay.lean) |
| Compute least record sources | §§4.32–4.33, S48–S50 | [Depth three](../research_directions/shifted-runs-2026-12-12/TRIPLE.md) and [every depth](../research_directions/shifted-runs-2026-12-12/STRIP.md) |
| Compare a cycle with an extremal word | §6.20, D21 | [Effective and asymptotic estimates](../research_directions/shifted-runs-2026-12-12/MECHANICAL.md) |
| Test a proposed ordinal rank | §7.10, R10 | [Digit profiles](../research_directions/shifted-runs-2026-12-12/WINDOW_RANK.md) and [formal scope](../lean/README.md#sequences-and-record-predecessors) |
| Understand verification costs and the 49-bit gap | §3.10 and §4.30 | [Matched measurements](../research_directions/certified-prefix-2026-12-12/COST.md) and [report §81](../research_report/sections/verification_cost.tex) |
| Compare a landing with a balance record | §§4.28–4.29 | [Report §79](../research_report/sections/shifted_sampling.tex) |
| Learn the shortcut map, actual words and induction | Chapters 1–3 and §4.1 | [Basic definitions in Lean](../lean/Collatz/Basic.lean) |
| Compute the first return to 20 modulo 27 | §4.18, Theorem S30, including examples and a proof of termination | [Report §64](../research_report/sections/december_return.tex) and the [Lean evaluator](../lean/Collatz/Return.lean) |
| Find the original nine paper reviews and their mathematical consequences | Chapter 3, the discussion after S27, and the height estimate after D17 | [Individual notes, proofs and checkers](../research_directions/related-work-notes-2026-12-12/README.md) |
| Compare the densities in the literature | §3.12 | [Report §67](../research_report/sections/landing_prior.tex) and [literature notes](../research_directions/sparse-formalization-2026-12-12/LITERATURE.md) |
| Compute $F$, the nested ternary tests and the adaptive first return | §§4.19–4.21, S31–S33 | [General theorem in Lean](../lean/Collatz/Sparse.lean) and [worked tests](../research_directions/sparse-formalization-2026-12-12/README.md) |
| Find a smaller adaptive source and test four initial halvings | §§4.22–4.23, S34–S35 | [Adaptive partners](../research_directions/sparse-descent-2026-12-12/adaptive/README.md) and [bounded mergers](../research_directions/sparse-descent-2026-12-12/inverse/README.md) |
| Eliminate four initial halvings and split the three-halving case | §4.24, S36–S37 | [First landings in Lean](../lean/Collatz/FourHalves.lean) and [adjacent-run notes](../research_directions/adjacent-runs-2026-12-12/README.md) |
| Omit every positive multiple of four and compute the resulting map | §4.25, S38–S39 | [Replacement, sharpness and the remaining candidates](../research_directions/three-halvings-2026-12-12/README.md) and [Lean dynamics](../lean/Collatz/Retained.lean) |
| Replace even sources, compute the inverse and keep one class or less | §§4.26–4.27, S40–S42 | [Sharp bounds and the 111 progressions](../research_directions/odd-landing-2026-12-12/README.md) and [compressed maps in Lean](../lean/Collatz/SingleClass.lean) |
| Compare the modified maps and the two new return tests | §§6.13–6.15, D14–D16 | [Formal modifications](../lean/MODIFICATION.md) and [proofs and commands](../research_directions/sparse-descent-2026-12-12/README.md) |
| Compare the lecture estimates and compute both time constants | §§6.16–6.18, D17–D19 | [Tao’s slides](https://terrytao.wordpress.com/wp-content/uploads/2020/02/collatz.pdf), [report §§77–78](../research_report/sections/landing_tao.tex) and [thin progressions](../research_directions/adjacent-runs-2026-12-12/RECORDS.md) |
| Test a possible least counterexample | §§4.14–4.15, S24–S26 | [Survivor study](../research_directions/survivor-constraints-2026-12-12/README.md) and [extended delays](../research_directions/affine-coalescence-2026-12-12/DELAYS.md) |
| Choose a smaller source and follow both remaining cases | §§4.16–4.17, S27–S29 | [Comparison](../research_directions/affine-coalescence-2026-12-12/BRIDGE.md) and [equivalence](../research_directions/affine-coalescence-2026-12-12/GLOBAL.md) |
| Compare Mersenne ascents and understand the exceptions | §§5.13–5.16, E24–E29 | [Explicit reductions](../research_directions/survivor-constraints-2026-12-12/GAPS.md), [individual restrictions](../research_directions/affine-coalescence-2026-12-12/POINTWISE.md) and [simultaneous delays](../research_directions/affine-coalescence-2026-12-12/ALL_GAPS.md) |
| Prove the long-ascent estimate and the coalescence law | §§6.8–6.12, D8–D13 | [Affine pairs](../research_directions/affine-coalescence-2026-12-12/COALESCENCE.md) and [progressions](../research_directions/affine-coalescence-2026-12-12/DESCENT.md) |
| Understand symbolic methods and continue the investigation | Chapters 7–9 | [Handoff](../CONTINUATION.md) and [branch history](../research_directions/BRANCHES.md) |

Chapter 10 registers 139 components. The [file index](source_index.md) and [manifest](source_manifest.json) cover all 2,424 tracked files outside the guide at the [report checkpoint](https://github.com/vkuncak/collatz/tree/fd7a73bc099b11c8e57a134a18887daa99a6d1e4). The guide's own generated files are checked separately. Chapter 11 and the [report catalogue](report_results.json) retain 544 statement and 520 proof environments from all 192 report inputs. These include definitions, examples, conditional results and remarks. Chapter 12 preserves the [bibliography](references.bib) and [source variants](bibliography_catalogue.json).

## Reproduce

Edit the chapter sources under [parts](parts/). Relative links there are interpreted from the assembled guide directory. From a Git checkout containing the pinned report commit, run the following commands at the repository root.

```sh
python3 guide/build.py
python3 guide/validate.py
python3 guide/catalogue.py --check
python3 guide/bibliography.py --check
```

Use Python 3, Pandoc, PyMuPDF and a complete TeX Live installation with `latexmk` or Tectonic. The `--markdown-only` option to `build.py` skips typesetting. See [verification](VERIFICATION.md) for the exact scope and [publication](PUBLICATION.md) for the earlier edition and commit history.
