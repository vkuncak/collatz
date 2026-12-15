# How long can one row keep setting records?

[Chapter 45](../lean/book/Chapter45.html) · [Proof and scope](../research_report/record_window.md)

Start the shortcut $T$ on each of $0,\ldots,N-1$. A record is
a largest entry in its column, strictly higher than every
earlier entry. A **miss** means that the inverse estimate using
the best multiplier by that date puts the source at $N$ or
higher. The actual visit is there for us to see.

## An example with 112 rows

Row 111 runs through
$$
111,167,251,377,566,283,425,638,319,479,719,1079.
$$
There are two falls, from 566 and 638. Is 1079 a record at
step eleven? If it is, the [last row theorem](outside_cost.md)
already tells us that the inverse test misses it.

* Through step seven the maximum is $3^6-1=728$.
* After step seven every row has at least one fall.
  A row with two or more cannot compete before eleven.
  A rival with one fall can matter only at nine, ten or eleven.
* All such rivals have one fall by step nine. The eight
  possible locations of that fall give the least possible
  starts $510,169,283,359,239,159,447,127$. All exceed 111.
  We can discard them without computing their heights.
* At eleven a rival with three falls is too low. One with
  exactly two that first passes 1079 would have to be the
  last row itself.

The resulting records are $1079,1619,2429,3644$.
Why does the run stop? Each odd record forces another
miss at the very next step. Here $1079+1=2^3\cdot135$.
There are three more rises and then a fall. A different
row would need a third fall to avoid being forced onto
this same last row, and that would put it too low.
[Lean checks the example](../lean/Collatz/SecondTest.lean)
by kernel reduction.

## The general test

For $2^k\le N<2^{k+1}$, we can decide if a two-fall
record at $t$ begins a run of at least $L+1$ missed
records. Require $N\ge8$, $t\ge k+4$ and two falls
on row $N-1$. Write $y=T^t(N-1)$. Require $y\ge3^k$
and $2^L\mid y+1$. Try at most $k+2$ modular roots for
the one-fall rivals as in [Chapter 45](../lean/book/Chapter45.html).
For each one below $N$ require all three entries at
$t-2,t-1,t$ to be strictly below $y$.

This is an exact test at **any** proposed date. In
particular it can find a later run after a break in
the [initial run](missed_runs.md). It answers a question
about maximum heights. For a uniform convergence bound
the [drop certificate](drop_scan.md) still has to cover
each start.
