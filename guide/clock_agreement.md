# When do three tests agree?

[Chapter 33](../lean/book/Chapter33.html) · [Full proof](../research_report/clock_agreement.md) ·
[What the computation checks](../research_report/clock_agreement.md#verification-and-dependencies)

Suppose we visit a height $y$ from a positive number $x$.
It takes $n$ shortcut steps, with $h$ odd inputs and
$e=n-h$ falls. How good is this visit?

| Test | Which competitors do we consider? | What does passing mean? |
| --- | --- | --- |
| Multiplier | Everyone who reaches $y$ in time | We have the largest multiplier, taking the smaller start on a tie. |
| Time | Starts at most $x$ with at most $n$ steps | Ours is the only visit. |
| Rises | Starts at most $x$ with at most $h$ odd steps | Ours is the only visit, even allowing unlimited time. |

Time and Rises also exclude a second visit from $x$
itself. The multiplier of a path of $s$ steps with $a$
odd inputs is $3^a/2^s$.

**Theorem (Lean with one native check).** All three answers
agree in **each** of the following ranges.

* Every positive start and at most **1,024 shortcut steps**.
* Every positive start and at most **341 falls**, even if
  there are many more than 1,024 rises.
* Every positive start below $2^{20}$ and **any duration**.

This allows agreement by failure. The [path from 15](multiplier_order.md)
takes six steps to reach 20. The path from 7 gets
there in five, with the same four rises. The visit
from 15 fails all three tests.

## Why this matters when looking backwards

From 27 the first five steps go
$$
           27,\ 41,\ 62,\ 31,\ 47,\ 71 .
$$
With four rises the multiplier is $81/32$. It is
the largest available by that deadline. Dividing 71
by this multiplier and rounding down predicts **28**.
The least start is **27**.

Two things could make a prediction too large. Choosing
the best multiplier might lead to a different starting
row. Even on the correct row, this division ignores
the ones added in $3x+1$.

**Theorem (same native check).** For **every target**
through deadline 1,024, the least start attaining the
best multiplier is the actual least start. Any error
comes entirely from the omitted additions, as at 71.
This also holds with no time limit on the deadline
if the predicted row is below $2^{20}$, or the least
start plus 85 is below $2^{20}$.

The [proof](../research_report/clock_agreement.md#a-general-equivalence-with-periodicity)
handles two different times. If the least start
arrives first, a later visit from a larger row
cannot both win the multiplier test and be first
in its own table. If the best multiplier arrives
first, the least start must match that multiplier
to win at its own arrival.

For starts below $2^k$ the test using the actual
winning row therefore recovers every height seen by
time $n$ if $n\le1024$ or $k\le19$. In particular
it recovers the [running maximum](fall_clock.md)
of the $k$-bit starts for $k>0$. The shortcut of
using 28 instead of 27 still fails for the table
ending at 27.

## Why powers of two and three both appear

Shifting the input by $2^n$ preserves the first $n$
parities. Shifting the target by $3^n$ preserves the
best multiplier by the deadline. Do these shifts also
preserve the answers about **actual starts**?

**Theorem (core Lean).** Fix any horizon $N$. The following
are equivalent, even including zero.

* For all $n\le N$, the Time test at $x+2^n$ agrees
  with the Time test at $x$ for every start $x$.
* For all $n\le N$, the numerical error at $y+3^n$
  agrees with the error at $y$ for every target $y$.

[The proof](../lean/Collatz/PeriodLink.lean) uses no
computation. Both assertions hold through $N=1024$
by the separate checked theorem.

## How can a finite check settle infinitely many starts?

If a smaller visitor spoils a winning visit, it must
start less than $e$ rows below us. If instead a larger
start first beats us in the multiplier comparison,
it must start less than $e$ rows above us. These facts
come from counting additions at the [falls](visitor_sum.md).

A comparison of [two pairs of powers](../lean/Collatz/TwoPowers.lean)
then excludes large starts. In the remaining table
below $2^{20}$, just 6,298 endpoints required examining
nearby rows. Once a row returns to or below its start,
all three tests have failed permanently. The [finite
check](../lean/Collatz/VisitorNative.lean) uses compiled
Lean evaluation. The [independent check](../research_directions/inverse-error-2026-12-15/check_visits.py)
uses integer arithmetic in Python.

## Back to odd jumps

In the [odd-map comparison](odd_visitors.md), could
the least positive member fail while every sufficiently
large member passes? This cannot happen through
**646 odd jumps**, for any valuation word. A passing
word with $h\le646$ rises needs $2^n\le3^h<2^{1025}$,
so the time theorem applies. The same exclusion
holds for arbitrary depth with at most 341 falls.

**Open question** Can the tests ever disagree?
The [summable bound](visitor_sum.md) on exceptions
for the odd map leaves room for isolated exceptions.
Agreement at every depth would still leave the
question of whether each individual start eventually
loses.
