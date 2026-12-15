# From simultaneous returns to cycle and size bounds

[How many small values must a short cycle contain?](short_values.md) Below 332,185,122,221 steps, a cycle with minimum at least $2^{71}$ needs at least 176,343,254 different odd inputs below $2^{75}$. The proof counts values by shifting the start of a cyclic word.

[Period bounds using just the local interval](local_periods.md) The results for 17, 23 and 33 visits work without Bařina’s external coverage.

[A sharp bound between visits](return_charge.md) If the minimum is at least $2^{71}$, a cycle with fewer than 539,722,056,247 shortcut steps would have at least 1,060,710,159 landings. The unrestricted estimate below must also cover much longer cycles.

[When is the multiplier enough to find a smaller source?](inverse_word.md) The longer inverse word test and the test on a suffix give a formal list of possible step and odd counts for short cycles with large minima.

[Guide](../guide/cycle_bound.md) · [Full period proof and replay](../research_directions/landing-period-2026-12-13/ACCOUNT.md)
· [Source comparisons](../research_directions/unequal-returns-2026-12-13/MINIMUM.md)

## The period bound in Lean

The [ordered-cut argument](../research_directions/landing-period-2026-12-13/ACCOUNT.md)
proves three implications at minimum at least $2^{71}$. The
[90-visit theorem](../lean-mathlib/CollatzAnalysis/VisitPrice.lean)
has no additional input. The [96-visit theorem](../lean-mathlib/CollatzAnalysis/RestartCost.lean)
takes only `Windows.Remaining`, the 810 larger tree checks.
The [98-visit theorem](../lean-mathlib/CollatzAnalysis/LongPeriods.lean)
takes a [different table](../research_directions/landing-period-2026-12-13/ACCOUNT.md#pricing-a-sixteen-row-calculation)
with 1,175 roots checked outside Lean (`Windows.Long.Remaining`).
[`LapPeriod.transfer`](../lean/Collatz/PeriodTransfer.lean)
adds the coverage premise when passing to arbitrary starting
points of nontrivial cycles, including the positive index map.

Choose the cut $w$ given by [the sharp correction proof](return_charge.md)
and let $r$ count steps from residue 26 back to 26 in that return.
Keep the list of pairs in order. With $J\le97$ the same list gives
$\Lambda<\sum 2/(w-1)$ and $(83/317)P<2J+\sum r$.
If a cut below a threshold controls climbs $j$ visits later
by $A+Dk^j$, where $k=317/200$, and there are $c>0$ such cuts,
then
$
   (83/317)P<2J+J(A+D)+\frac{D}{k-1}k^{1+J-c}.
$
The $i$th remaining cut is at most $i$ visits after the last
small cut, starting at a small one. This accounts for the
geometric sum without optimizing partitions. With the new
correction bound, counts at four thresholds reduce the final
Farey calculation from four transitions to three. The
[axiom checks](../lean-mathlib/visit_price_verification.txt)
include the logarithm estimate and the transfers for 90 and 96.
The [log for 98](../lean-mathlib/long_periods_verification.txt)
records the transfer for the longer table.

## External calculation for 98 [NoLean]

Using [Bařina’s interval](https://doi.org/10.1007/s11227-025-07337-0)
and [two full tree calculations](../research_directions/landing-period-2026-12-13/ACCOUNT.md#reproducing-the-check-for-98-nolean),
every nontrivial cycle has **at least 98 visits**. The two
programs agree on the [sixteen row summaries](../research_directions/landing-period-2026-12-13/windows98.txt),
including 1,398,234,645,602 nodes, at most seven visits and depth
at most 127. The [Lean table](../lean/Collatz/LongPlan.lean)
contains 1,239 roots. Kernel reduction handles the four largest
run lengths in each row. The remaining 1,175 and the published
interval are explicit hypotheses for `Lap.periods98`.

The key change in the estimate is to use the threshold
$45\cdot2^{69}$ directly and keep sixteen rows before applying
the geometric estimate. This gives a coefficient of $1.97$.
The additive term grows by a factor of at most $(317/200)^8$
because the [window rule](../lean/Collatz/WindowPlan.lean)
looks ahead at most eight visits. The proof rules out $J\le97$
for arbitrarily long shortcut periods. It uses no bound on
ordinary time between two visits.

## The shorter calculation for 96 [NoLean]

Let $P$ be the least shortcut period of a nontrivial positive
cycle, $O$ its odd count and $J$ its number of visits to
$S=20+27\mathbb N$. The proof of **$J\ge96$** uses the following.

* [Bařina](https://doi.org/10.1007/s11227-025-07337-0) for the
  verification below $M=2^{71}$.
* $|P\ln 2-O\ln 3|\ge 2^{-P/2^{79}}$ when $P\ge2\cdot10^{100}$
  and $P/2<O\le P$. Either the explicit estimate attributed to
  [Rhin via Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf)
  or [Marshall’s `effMeasure100`](https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/Gelfond/Main.lean#L20-L63)
  suffices. We now use the second route, proved in the [local
  port](../lean-mathlib/CollatzAnalysis/Gelfond/README.md). Only
  the convergence interval and the 810 remaining tree checks are external inputs.

For $O\ge10^{100}$, Marshall proves $|\Lambda|>\exp(-O/2^{80})$.
Use $O\le P$ and $1/2<\ln 2$ for the stated lower bound.
[`LandingLog.period_lt`](../lean-mathlib/CollatzAnalysis/LandingLog.lean)
uses $|\Lambda|\le333/m$ and $P\le2^{68}(\log_2(m+1)+2)$ with
$m>0$ to deduce $P<2\cdot10^{100}$. Otherwise
$\log_2(m+1)<10+P/2^{79}$, contradicting the latter inequality.
The [axiom queries](../lean-mathlib/landing_log_verification.txt)
include the estimate and this reduction. [`Account.reduction`](../lean-mathlib/CollatzAnalysis/BasicAccount.lean)
derives both coarse inequalities from the same ordered cuts. The
original route and separate finite computation are recorded below.

The [earlier result of 90](../research_directions/landing-dynamics-2026-12-12/CYCLES.md)
controls $\Lambda=P\ln 2-O\ln 3$ by a sum of reciprocal minima
over sections of the cycle. A second inequality reduces a bound on
$P$ to one on the total time spent taking odd steps at residue 26.
At a cut of potential $H$, the earlier geometric estimate for this
time over $d$ visits is $(H+2)(k^d-1)/(k-1)$ with $k=317/200$.

We now exploit the dependence between runs, following an idea from
[Alick and Marshall](../research_directions/related-work-notes-2026-12-12/10-formalizations.md#two-other-projects-that-inform-the-period-bound)
while changing the count from local minima to section visits.
Put a cut where the section minimum is below $19M\cdot2^{s_\ell}$
for $s_\ell=0,4,8,15$. Twelve bounded calculations let us restart
the geometric estimate with a smaller coefficient. The new bound
on the loop time until the next cut after $d$ visits is
$$
                     10^7+\frac{4.7}{k-1} k^{d+\ell}.
$$
Two implementations, lifting binary digits of an odd factor and
inverting the parity word, agree on all 282,857,881,702 nodes.
A rational calculation then uses seven comparisons between adjacent
Farey fractions to exclude every $P$ when $J\le95$. See
[the finite tree](../research_directions/landing-period-2026-12-13/windows.txt)
and [exact arithmetic](../research_directions/landing-period-2026-12-13/check_period.py).
The computation requires neither an upper bound on the size of a
cycle element nor an assumption about typical paths.

## The restart implication in Lean

[Three modules](../lean/windows_verification.txt) prove the
low-bit invariant, score inequalities and the restart implication
using only integer arithmetic. The register gives one fewer
reliable bit per division. The height comparison is exponentiated
in base two after scaling by 1000. The proof permits restarting
at any position and gives the exact index $I\in[12,19]$ with
$I-\ell$ new visits and $B_I+2000<4700 k^I$.
[The formal input](../lean/Collatz/WindowSchedule.lean) is
success at 810 specific roots. Another 48 short roots were
checked by kernel reduction. See [the scope and remaining computation](../research_directions/landing-period-2026-12-13/PERIOD.md#what-lean-checks-for-the-finite-windows).
The full numerical bound still uses external computation.

## Restricted bounds on failures

[The Lean module](../lean/Collatz/MinimumStarts.lean) assumes
`Spread.CheckedThrough B`. A failure $y\in S$ has $16y\ge27B+50$
by the four-step predecessor. Suppose $x>y$ in $S$ meet with equal
visit counts, the path from $x$ has two rises before every fall,
and $y$ uses exactly five extra falls. Then failure of $x$ implies
$262144x\ge531441B+1012358$. At $B=2^{71}$ this gives
$x\ge531441\cdot 2^{53}+4>2^{72}$. The implication includes
meetings outside $S$.

Under the [later-return hypotheses](../research_directions/unequal-returns-2026-12-13/LATER.md)
with seven extra falls, counting visits excludes the second
candidate in the ten-bit table. The surviving equation forces
$x\equiv-7\bmod243$, so an earlier three-step predecessor already
gives $128x\ge243B+562$ for any such failure. These bounds apply to
specified classes. A least failure in the section admits no smaller
section source with a common future. The interval supplied by
Bařina remains an input to each numerical conclusion.

[12 Lean checks](../lean/minimum_starts_verification.txt) ·
[Further discussion of first meetings](coordinated_climbs.md).
