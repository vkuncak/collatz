# A single height test for a whole run of missed records

[Chapter 41](../lean/book/Chapter41.html) · [Proofs](../research_report/missed_runs.md) ·
[Why the early records are safe](extra_rows.md)

Follow 27 for eight steps.

$$
  27\to41\to62\to31\to47\to71\to107\to161\to242.
$$

With 28 rows (starts 0 through 27), the old peak is 80,
from 15. The inverse estimate already misses 71.
At time six, 107 is a **new record**. The estimate misses
that too, and the next two records, 161 and 242. There
is only one visit to each of these heights by its date.
In each case the best multiplier points us to start 28,
one beyond the end of the table.

With 32 rows, 31 reaches 242 at step five. Even the question
whether 107 sets a record has a different answer. To compare
fixed-time maxima with running records, we need the table
boundary as well as the clock.

## Detecting the run

Given $N$ rows, find $k$ with $2^k\le N<2^{k+1}$.
The [early maximum](extra_rows.md) shows that the first
possible missed record is at step $k+2$. A run of length
$L+1$ means each step $k+2$ through $k+2+L$ sets a new
strict maximum and the prediction misses it at that date.

Read off the trailing zeros of $N$. Write $N=2^a m$
with $m$ odd and $2^r\le m<2^{r+1}$. Thus $k=a+r$.
**A run of at least $L+1$ occurs exactly when**
$$
       a\ge2,\qquad 3m\ge 2^{r+2},\qquad
       2^{r+2+L}\mid 3^a m+1 .
$$
For 28 take $a=2$, $m=7$, $r=2$. The number on
the right of the divisibility test is 64. We can take
$L=2$ but not $L=3$. The next step halves 242.

Why does this work? Two halvings would leave us below
the previous peak. With one halving the error is at
most one row, so a missed record has to come from
the very last row. The size test lets it overtake
the previous peak. The divisibility test says how long
the next climb continues. And each missed record gives
the comparison needed to repeat the argument.

## From this table to a whole band of starts

Fix $k\ge1$ and $L\ge2$. Take **any** $(k+1)$-bit $x$.
If
$$
           2^L(T^{k+2+L}(x)+1)>3^{k+L},
$$
the table ending on that row has $x+1<2^{k+1}$ and
misses at least $L+1$ records from time $k+2$.
The converse holds too. This connects a single value
of $T$ to many comparisons against earlier times,
other rows and all possible inverse paths.

Replace $T^{k+2+L}(x)$ by the fixed-time maximum
$M(k+1,k+2+L)$. The test now asks whether **some**
table size in $[2^k,2^{k+1})$ has the run. If so,
the largest successful table ends on the unique
winning row of the full bit band.

For example, among $2^{22}$ possible table sizes,
exactly two miss records at steps 24, 25 and 26.
The [Lean search](../lean/Collatz/RunSearch.lean)
tries 24 possible fall positions.

| Rows | Last start | Height at time 26 |
| ---: | ---: | ---: |
| 7,456,540 | 7,456,539 | 94,143,178,826 |
| 7,643,136 | 7,643,135 | 96,499,056,779 |

So $M(23,26)=96\,499\,056\,779$. The proof only has
to evaluate the winning path after the search.

## How rare is this?

Three different ways of counting give useful answers.

* **Keep doubling seven rows.** Starting at two
  doublings, exactly one out of every four exponents
  gives a missed record at the first possible date.
  Exactly one out of eight gives at least two in a
  row, one out of sixteen at least three, and so on.
  This gives arbitrarily long runs.
* **Count table sizes.** In the $2^{b-1}$ cutoffs
  with $b$ bits, at most $b+1$ give a run of three or
  more. The successful cutoffs have natural density zero.
* **Count bit lengths.** For any fixed run length of
  at least three, the bit lengths containing **some**
  successful cutoff have natural density one. This
  follows from the earlier supply of [one-fall
  starts near the top](../lean/book/Chapter05.html).
  [Mathlib proofs of both densities](../lean-mathlib/CollatzAnalysis/RunDensity.lean).

One extra prediction row covers every record in each
run. This explains how a small error can repeatedly
hide the maximum. It does not imply the estimate will
stay wrong at later deadlines or that a fixed starting
number can escape. For the difference see
[delay and permanent misses](miss_schedule.md).
