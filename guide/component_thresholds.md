# Can an estimate miss every high record?

[Chapter 39](../lean/book/Chapter39.html) ·
[Proofs and Lean references](../research_report/component_thresholds.md)

For each $x=0,\ldots,N-1$, write down $x,T(x),T^2(x),\ldots$
using the shortcut map. Keep the columns through time $t$.
We have two ways to ask how high we went.

1. Take the largest entry of this rectangle.
2. For each proposed height $y$, find the greatest
   multiplier $3^h/2^s$ among visits to $y$ in at most
   $t$ steps. The start of a visit can be any natural
   number. Here $h$ counts odd steps. Divide $y$ by this
   multiplier, round down, and keep $y$ if the result is
   less than $N$. Take the largest height kept.

Every height kept really does appear in the rectangle.
At $N=32$ method 2 misses the record **4,616** when
it first appears at step 42. At step 45 it catches up.
At $N=28$ the same height appears at 45 and is
[missed forever](miss_schedule.md).

## Where two tests of boundedness disagree

**Theorem (core Lean).** If any trajectory is unbounded,
there is a fixed table whose actual maximum grows without
bound but whose entire set of predicted heights eventually
stops changing. Take the table that ends at the **least**
unbounded start $x$. From some date on every step adds
one new height, always on row $x$. All sufficiently high
running records in this table are missed forever.

Here is the reason. Call two starts part of one component
if their paths ever meet, possibly at different dates.
An unbounded path cannot repeat in a deterministic system
on the natural numbers. It eventually stays above every
bound. Call such a path escaping.

Each escaping component has two thresholds. The first
comes from its smallest starting number $a$. The second
comes from a start $b$ in the component whose multiplier
wins every comparison, even against arrivals allowed
extra time. The [integer estimate on that path](repeating_error.md)
settles to some $D$. We have $a\le b<D$. The strict step
uses the [classification of exact estimates](exact_inverse.md).

| Table size | What happens in this component |
| --- | --- |
| $N\le a$ | No row belongs to it. |
| $a<N\le D$ | Actual heights are unbounded. Predicted heights are bounded. |
| $D<N$ | Both sets contain arbitrarily large heights. |

At $N=x+1$ only the component of $x$ can escape.
It is in the middle line. A new height need not be
a new maximum, but an unbounded maximum must set new
records infinitely often.

In particular, **all trajectories are bounded** if and
only if at each fixed cutoff there is a height above
which every new running record is eventually predicted.
A nontrivial cycle would also be bounded.

## One more bit at the same deadline

Return to tables with $N=2^k$. Write $R(k,t)$ for
the running maximum and $P(k,t)$ for the largest
prediction. The first is the maximum of the
[fixed-time maxima](fall_clock.md) $M(k,i)$ for $0\le i\le t$
when $k>0$.

**Theorem (core Lean).** For $k\ge500$ and every $t$,
$$
                  P(k,t)\le R(k,t)\le P(k+1,t).
$$
In fact the larger table predicts **every height** seen
in the smaller table at the original deadline. Adding
one bit is convenient. Increasing the table by any fixed
positive fraction suffices once it is large enough.
The proof uses the [uniform bound on inverse errors](rival_ranges.md).
An escaping component could contribute to the growth
in outstanding misses at **at most one** of these binary
cutoffs.

There is a consequence for future heights. Choose $m$,
and look at just one time $t>29^m+2\cdot27^m$. If
$P(k+1,t)<32^m$, every start below $2^k$ stays below
$3^{5m}$ forever. The [count of possible new discoveries](../lean/book/results.html#r-volume-height)
prevents further discoveries after another $5m$ steps.
During those steps a height below $2^{5m}$ can grow
at most to $3^{5m}-1$.

Having such a certificate for every $k\ge500$ is
equivalent to boundedness of all starts. Finding it
could be expensive. We do not know whether such an
$m$ always exists.

**Open question** How many extra rows are needed if
we only want to recover each new running record by
its original date? The added rows can also introduce
new, larger heights. Recovering a particular height and
computing the exact old maximum are different tasks.

**Partial answer.** [The exact early maximum](extra_rows.md)
shows a separation. Through time 51 some arbitrarily
large tables need eight extra rows for all heights
and zero for records.
