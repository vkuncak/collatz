# A cycle, a smaller source and an interval

[How many small values must a short cycle contain?](short_values.md) Below 332,185,122,221 steps, a cycle with minimum at least $2^{71}$ needs at least 176,343,254 different odd inputs below $2^{75}$. The proof counts values by shifting the start of a cyclic word.

[Period bounds using just the local interval](short_periods.md) The results for 17, 23 and 33 visits work without Bařina’s external coverage.

[A sharp bound between visits](return_charge.md) If the minimum is at least $2^{71}$, a cycle with fewer than 539,722,056,247 shortcut steps would have at least 1,060,710,159 landings. The unrestricted estimate below must also cover much longer cycles.

[When is the multiplier enough to find a smaller source?](inverse_word.md) The longer inverse word test and the test on a suffix give a formal list of possible step and odd counts for short cycles with large minima.

There are two different uses of the word *return*. Return to a
particular number and you have found a cycle. Return to the set
$S=20+27\mathbb N$ and you have completed one jump. A hypothetical
nontrivial positive cycle must visit this set. How many jumps
would it take for such a cycle to repeat?

## What Lean can prove about landing periods

Let $J$ count visits in one period, counting the starting point
only once. Under the same assumptions $J$ also counts steps of
the first-return map `landing` and steps of `indexStep` on
positive indices, our $F$. The [transfer](../lean/Collatz/PeriodTransfer.lean)
proves this even if we start the cycle far from $S$.

| At least this many visits | What the proof for all nontrivial cycles uses |
|---:|---|
| [17](short_periods.md) | Standard Lean axioms and the local interval proof through $2^{22}$ |
| [23](short_periods.md) | The same interval and one `native_decide` check of 385 trees |
| [90](../lean-mathlib/CollatzAnalysis/VisitPrice.lean) | Published convergence below $2^{71}$ |
| [96](../lean-mathlib/CollatzAnalysis/RestartCost.lean) | The published interval and 810 externally checked trees |
| [98](../lean-mathlib/CollatzAnalysis/LongPeriods.lean) | The published interval and 1,175 externally checked trees in a different table |

The last three results can instead be read as theorems about
any particular cycle with minimum at least $2^{71}$. In that
case the interval premise drops out. In particular **90**
requires no search given the minimum. The two larger calculations
are alternatives. Each has its own [explicit hypotheses](../research_directions/landing-period-2026-12-13/ACCOUNT.md#exact-scope-of-the-proof).

Here is the idea behind the estimates. Write down one point
on each return before its long climb, and record how many steps
that climb spends at residue 26. A point far from zero gives a
small [correction to the multiplier](return_charge.md). A small
point starts a new bound on the sizes of later climbs. Keep the
points in cycle order. To estimate the cost at a large point,
count the visits since the last small one. For instance, in
*small, large, large, small, large* the distances for the large
points are 1, 2, 1. They are bounded by 1, 2, 3, the indices of
those points among the large ones. This is all the
[counting proof](../lean-mathlib/CollatzAnalysis/CountCuts.lean)
needs, even if many short returns are interleaved with long ones.

## The two external inputs [NoLean]

For the bound of **98**, [Bařina’s verification](https://doi.org/10.1007/s11227-025-07337-0)
gives the required lower bound on the minimum. Two programs
[checked the same 1,239 trees](../research_directions/landing-period-2026-12-13/ACCOUNT.md#reproducing-the-check-for-98-nolean)
by different methods. Lean checks the argument and 64 of the
trees. It takes success on the other 1,175 as a premise. This
is a lower bound on the least period of $F$ away from its stopping
value. It gives no new interval of consecutive convergent starts.

One difficulty is that a single jump can take many steps. For
example a large climb can spend $r$ steps at residue 26, going
from $27\cdot2^ru-1$ to $27\cdot3^ru-1$ with $u$ odd. If the
start is bounded and $r$ is almost as large as possible, $u$ must
be small. For $u=1$ there is no remaining freedom in the next
steps. More generally, try both choices for one binary digit of
$u$ at a time. Each choice determines one more step. Stop testing
a branch the moment the bound on subsequent growth is good
enough. This can happen between visits to $S$.

This is where [the idea from the other formalizations](formalizations.md#following-several-climbs-in-succession)
enters. The count of local minima in those projects differs from
our count of visits to $S$. The [report](../research_report/cycle_bound.md)
explains the finite checks. There is also an analytic issue. The
period and the odd count would make $P\ln2-O\ln3$ extremely small.
How small could it be? [Lee Marshall’s proof](../lean-mathlib/CollatzAnalysis/Gelfond/README.md)
answers this for huge counts. We replayed it locally. The [Lean
application](../lean-mathlib/CollatzAnalysis/LandingLog.lean)
reduces the arithmetic to periods below $2\cdot10^{100}$ once two
coarse inequalities hold. The [new proof](../research_directions/landing-period-2026-12-13/ACCOUNT.md) derives both inequalities in Lean. This is small enough to handle by
comparing a few rational fractions. No enumeration of that many
periods is needed.

## What makes a low-bit check safe?

Suppose you know only the last ten bits of an integer. Addition
and multiplication preserve those ten bits. After halving you
know nine, so you can still read the next parity. We keep the
residue modulo 27 separately. A [node in the search](../lean/Collatz/WindowBits.lean)
also describes how exposing the next bit of an unknown factor
changes the current value. This lets us follow all the integers
represented by that node.

In the calculation for **96**, the [Lean proof](../lean/Collatz/WindowSchedule.lean) shows
that after a successful check we can restart even between visits.
A window pays for one to eight visits. Stop once the total row
number reaches 12. It is then at most 19. The next part of the
argument has a smaller growth bound than it would have had at
the beginning. There are 858 trees to check. Lean evaluates
48 short ones and takes success for the remaining 810 as an
explicit assumption. The two external programs handle all 858.

For **98** we extend the table to sixteen rows, using a more
accurate estimate of the initial height. This lowers the
coefficient in the bound on a climb $j$ visits later from
$4.7$ to $1.97$. Since $1.97(317/200)^{97}\le 4.99\cdot10^{19}$,
two more visits now fit under the same limit. The price is
nearly five times as many search nodes.

## What can a meeting with a smaller start exclude?

Suppose a trajectory from $y<x$ meets the one from $x$. If $x$
never reaches 1, neither does $y$. So $x$ cannot be the least
failure. When both are in $S$ the same argument excludes a least
failure **in the section**. By contrast $y$ might join a cycle
from outside, so the difference in their arrival times tells
us no period.

A further saving comes from starting four steps earlier. Every
$27k+20$ is reached from $16k+11$. Check $k=0$ to see the word
$11\to17\to26\to13\to20$. Adding $16k$ to the first number adds
$27k$ to the last. Thus the entire verified interval through
$2^{71}$ also covers many larger numbers in $S$.

Combine this observation with [the shortest delay](coordinated_climbs.md#how-much-can-a-smaller-start-catch-up).
It gives the equality
$$
       T^7(43598459+68024448n)=T^{25}(21505819+2^{25}n).
$$
The start on the right is below $2^{71}$ whenever $0\le n<2^{46}$.
So all $2^{46}$ starts on the left reach 1, including some above
$2^{72}$. There are gaps of more than 68 million between them.
This is why the calculation does not establish a longer initial
interval of convergence.

[General lower bounds under the five- and seven-fall hypotheses](../research_directions/unequal-returns-2026-12-13/MINIMUM.md)
· [Lean proofs with the interval assumption](../lean/Collatz/MinimumStarts.lean).
