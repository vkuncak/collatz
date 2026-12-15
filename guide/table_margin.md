# Which tables could contain the worst misses?

[Chapter 30](../lean/book/Chapter30.html) ·
[Detailed proofs](../research_report/table_margin.md) ·
[How fast can the error grow?](error_law.md)

Suppose we follow the first $N$ starting values, counting
from zero, up to a deadline $t$. We would like to know
whether a height $y$ appears. Find the best multiplier
$p=3^h/2^s$ among all arrivals by $t$ and divide $y$ by it.
Rounding down gives an estimate $D$ of the least start $x$.
If $D<N$, we can safely say yes. If $x<N\le D$ we miss
a height. The error $D-x$ counts how many table sizes
could have this problem for this height and deadline.

## A small example distinguishes the questions

From 27 the fifth step reaches 71. At this deadline the
least start is 27 and the estimate is 28.

| Number of rows | Does 71 appear? | Is it predicted? |
| --- | --- | --- |
| 27 | No | No |
| 28 | Yes | No |
| 29 | Yes | Yes |
| 32 | Yes | Yes |

At 28 rows, checking the last row repairs this miss. At
32 rows **every** visit by time five is predicted. Yet
that 32-row table contains all the examples we need to
measure the worst error through time five for tables of
**any** size. The worst error is one.

## A finite search for a uniform guarantee

Fix a largest table size $M$ and latest time $n$. How many
final rows must we reserve to be sure that **every visit**
to a missed height starts in those rows? Use the same number
for all cutoffs $N\le M$ and all deadlines $t\le n$.

1. For each $t$ from zero to $n$, try starts $v$ below
   both $M$ and $2^t$.
2. At the height $T^t(v)$ find the estimate $D$ for deadline $t$.
3. Keep the largest of zero and all the differences
   $\min(D,M)-v$.

The answer is **exact** for that guarantee. It may overestimate
the work of finding just one visit to each height. With no
limit on table size, take $M=2^n$. The answer is then the
largest error through time $n$. The algorithm uses fewer
than $2^{n+1}$ profiles, each of which has its own cost.

Why do those starts suffice? At a worst miss take a visit
from the least possible input. Move the deadline back to
the visit time. The estimate can only increase. If this
input lies beyond the first binary period, the [binary
minimum theorem](one_binary.md) says its word wins.
A winning word gives the **same difference** when we
move it back to the first representative. The smaller
input also fits at least as much of the interval below $M$.

See [the core search](../lean/Collatz/RowMargin.lean)
and [the unconditional proof](../lean-mathlib/CollatzAnalysis/FiniteMargin.lean).
The move to an earlier deadline is important. This
algorithm finds the running worst error.

## A size restriction invisible at any fixed deadline

The universal upper rate for the error per step is
$c=1/(6\ln3)$. Suppose a sequence of examples approaches
that rate. Then **the least possible starting values
eventually exceed every fixed power of the deadline**.
This is a [theorem in Lean with Mathlib](../lean-mathlib/CollatzAnalysis/TableSize.lean).

Here is the mechanism.

* Take a first visit from the least input. Its states
  are distinct. Many small states on the way to the
  target require many different short parity blocks,
  since $k$ parities recover a number below $2^k$.
* [Near equality](error_law.md) requires the rise
  counts to follow a rounded straight line at all but a
  small fraction of times. Where the counts agree,
  the states are small compared to the input plus the
  deadline. The ideal line has only $k+1$ block types.
* A count that is off can change the two bits on either
  side. Counting the possible sets of changes shows that
  the actual blocks cannot be numerous enough if
  $k$ is only a constant times the logarithm of the
  deadline. See [the weighted count](../research_report/table_margin.md#a-count-allowing-unevenly-distributed-edits).

For tables with at most $n^A$ rows, some constant $d_A>0$
therefore lets us reserve at most $(c-d_A)n$ final rows
for all sufficiently large $n$. The **same rows** in a
given table suffice for every deadline through $n$.
Together with the predictions this recovers first dates
and running maxima. To obtain the maximum at time $t$
alone, we still need to track visits at that exact time.

**Open question** For fixed $A>1$, can we use a number of
rows growing more slowly than $n$, in the sense that its
ratio to $n$ tends to zero? We can already do this for
$A\le1$. Choosing new inputs with $n$ remains different
from following one particular positive integer.
