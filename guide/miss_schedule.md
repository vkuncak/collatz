# A missed height can be late or lost forever

[Chapter 38](../lean/book/Chapter38.html) · [Proof and Lean names](../research_report/miss_schedule.md) ·
[Errors at first discovery](repeating_error.md)

Choose a cutoff $N$ and start all rows $0\le x<N$. Each
shortcut step advances every row. A height enters the table
the first time any row reaches it. A second calculation
tries to predict this set. For a height $y$ divide $y$ by
the greatest multiplier of any visit by the current date
and round down. Predict membership if the result is below
$N$. Every prediction is sound. The problem is the heights
it leaves out.

## One peak in two tables

| Starts | First visit to 4,616 | First positive prediction |
| --- | --- | --- |
| Below 28 | From 27 at date 45 | Never |
| Below 32 | From 31 at date 42 | At date 45, using 27 |

Here $T^3(27)=31$. The two rows from then on visit the
same heights, three steps apart. Row 31 reaches the peak
sooner, setting a new five-bit running maximum. But the
rounded inverse of that path is already at least 32.
The prediction has to wait for row 27. At the smaller
cutoff even row 27 is too costly.

The [Lean proof](../lean/Collatz/ThreeLater.lean) covers
**47 distinct heights** on the common path, from 137 to
46, including the peak. All have this same difference
between the two tables.

## Count the outstanding misses

Count distinct heights seen by date $t$ but still absent
from the prediction at $t$. This counts a height once,
even if many starts have reached it. All subtractions in
the formulas stop at zero.

| Cutoff | Outstanding at $t$ | Late behavior |
| --- | --- | --- |
| 28 | $\min(54,t-4)$ | 54 are missed forever |
| 32 | $\min(3,t-8,58-t)$ | All recovered by date 58 |

In the second table there are exactly three outstanding
misses from dates 11 through 55. Each new one replaces
one that was repaired. A long stretch with a constant
count need not mean the underlying heights stay fixed.
[Lean checks both formulas at every deadline](../lean/Collatz/TwoTables.lean).

## What happens for an arbitrary cutoff?

Two starts are in the same component if their paths ever
meet. A component escapes if its trajectories eventually
exceed every bound. Whether there is even one such component
is open. Call a row **active** if on its own path its height
divided by its multiplier stays strictly below $N$ forever.
This ratio can only increase. Call a component **visible**
if it contains an active row from the table.

**Theorem (core Lean).** For every fixed $N$, from some
date on each escaping component present in the table gives
one new height per date.

* In a visible component there is one delay $d\ge0$.
  Every sufficiently late discovery at $n$ is predicted
  for the first time at $n+d$.
* In an invisible component every sufficiently late
  discovery is missed forever.

If $q$ of the escaping components in the table are invisible,
the number of outstanding misses eventually increases by
**exactly $q$ per step**. The count of distinct predictions
grows by one per visible escaping component. These are exact
increments, with no averaging over dates or starting values.

The two small tables have rate zero. The example explains
how the permanent stock of old misses and a stream of
temporary misses can behave differently. The general theorem
applies even if some row never comes back.

The next question is the **least** cutoff that would
make an escaping component visible. The [earlier comparison of rivals](rival_ranges.md)
bounds the best possible starting estimate from a fixed
source. It gives a way to approach the cutoff question.
