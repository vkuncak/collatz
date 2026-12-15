# Which starting rows are worth trying again?

[Chapter 43](../lean/book/Chapter43.html) ·
[Proofs and Lean names](../research_report/outside_cost.md) ·
[The earlier list](fall_charges.md#what-if-we-only-want-the-highest-value)

At time zero write down the numbers $0,\ldots,N-1$.
One step of $T$ advances every row. A halving counts
as a **fall**. To predict whether $y$ has appeared by
time $n$, divide $y$ by the largest multiplier $3^h/2^s$
on any path to $y$ of length $s\le n$ with $h$ rises,
and round down. Predict yes when the answer is below $N$.
Each positive prediction is correct.

Which rows should we run forward to catch the missing values?

| Goal | Look back from the cutoff by | At most this many extra rows |
| --- | --- | --- |
| Every height through step $n$ | $\lfloor n/5\rfloor$ | $\lfloor(n+15)/20\rfloor$ |
| Every visit using at most $b$ falls, by its deadline | $\lceil b/2\rceil$ | $\lceil b/8\rceil$ |
| Running maximum below $2^k$ through the [last date with $b$ falls](fall_clock.md), $k>0$ | $\lceil b/2\rceil$ | $\lceil b/8\rceil$ |

In each interval **only try starts congruent to 3 modulo
4** and satisfying $3x+1\ge2N$. Count the visits of each
such row up to the deadline. The second guarantee concerns
coverage. The test can also include heights visited with
more falls. In the last line the winning row at the first
time of a record is what connects the clocks. Finding the
largest predicted height is still a separate computation.

For $N=28$ and $n=51$ the last ten rows start at 18.
Only 19, 23 and 27 qualify. For a budget of eight falls
we need only 27. For example 27 reaches 71 at step five,
but the estimate is 28. Three different questions arise.

* **Is 71 there?** Yes. Trying 27 gives a witness.
* **Did the path lose to a larger multiplier?** No. The
  first visit has one fall, and we prove below why it wins.
* **How many extra rows does the prediction itself need?**
  For 71 at step five, one. For all discoveries, see the
  [cost of enlarging the cutoff](extra_rows.md).

## The last exit

For a missed height, start the walk again at the last state
$x<N$. This only shortens the walk. All steps after that
start land at or above $N$. This also holds without a
restart for **every** visit at the first date a height is seen.

Let $d=N-x$. A miss requires at least $3d+1$ rises and
$2d-1$ falls, hence at least $5d$ steps. For the example
$27,41,62,31,47,71$ the counts are four and one, both sharp.
A missed path needs at least two steps. Unless both
are rises, the path would already be back inside the table. This explains
the residue condition in the search.

Why can a fall here cost so little? Divide the shifted
height $z+1$ by the path multiplier. A rise leaves this
quotient unchanged. Just before a fall $z\ge2N$. As long
as the quotient is at most $N+1/2$, the fall can increase
it by at most half a unit. The [proof](../research_report/outside_cost.md#half-a-row)
tracks the allowance through the very last step.

## The path can be right and the prediction wrong

Suppose a height appears for the first time, from $x<N$,
after $f\le2(N-x)$ falls. Its path already has the best
possible multiplier among all visits by then, even from
outside the table. It can miss by one past the table edge.
If the earliest tie also goes to $x$, this is a
[winning path](../lean/Collatz/ShortWinner.lean)
with the usual least-start convention.

With one or two falls, a strict new running maximum
is missed **if and only if** the path is from $N-1$.
In that case the visit is unique by its date and the
estimate equals $N$. A fall-free record is always predicted.
This gives the same conclusion as the
[first run of misses](missed_runs.md) even at later dates
where the one-fall argument no longer applies. It requires
a bound on the actual falls of a record holder.
