# Comparing record dates by counting falls

[Guide](../guide/fall_lag.md) · [Chapter 46](../lean/book/Chapter46.html) ·
[Proof dependencies](../lean/fall_clock_verification.txt)

## Linear allowance outside the table

**Theorem.** Suppose $v<N$ and $T^jv\ge N$ for $1\le j\le i$.
For $0\le a\le\min(f_i(v),N+1)$, where $f_i$ counts even
inputs, we have
$$
            2^i(T^iv+1)\le3^{i-a}(v+1+a).
$$

For $i=0$ this is equality. If $a$ falls were already
available at $i-1$, apply $2(Tz+1)\le3(z+1)$.
Otherwise the last step was a fall to $z\ge N$ and
with $R=2^{i-1}$, $Q=3^{i-a}$ induction gives
$R(2z+1)\le Q(v+a)$. Since $v+a\le2N\le2z+1$ we have
$R\le Q$, which pays for the extra unit. See
[FallLag](../lean/Collatz/FallLag.lean), `linear_credit`.
Compare the general allowance $2^a$ in
[OneFall](../lean/Collatz/OneFall.lean) and the
[half-unit estimate](outside_cost.md), which needs an extra
condition on the distance of the start from the boundary.

## Two cutoffs

**Theorem.** Let $2^k\le N<2^{k+1}$, $D\le N$, $x<N$,
$y=T^t x$, $b=f_t(x)>0$. Assume
$$
             2(N+b)\le3D,\qquad 8(N+b-1)\le9D.
$$
Then $y$ is a strict running record by date $t$ in the
$N$-row table and is missed by the inverse test at cutoff
$D$ if and only if the following hold.

1. $t\ge k+2$, $y\ge3^k$ and $2^t y\ge3^{t-b}D$.
2. For every $v<N$ with $v\equiv3\bmod4$ and $3v+1\ge2N$
   test the following comparisons.
   * For $k+2\le i\le t$ with $a=f_i(v)<b$ and
     $t-i<3(b-a)$, require $T^i v<y$.
   * For $f_t(v)=b$ and $2D\le2v+b+1$, require $T^t v\le y$.

Here a strict running record must first occur at $t$, be
largest at $t$ and exceed all earlier entries. The inverse
condition is $2^t y\ge D P_t(y)$ with the unrestricted
[profile](corner_records.md). When $D<N$ the larger table
may itself predict the record.

**Necessity.** Through the complete blocks only the all-odd
winner can set a record. Through $k+1$ the maximum is
$3^k-1$. The candidate supplies the multiplier $3^{t-b}/2^t$.
If a path with fewer falls ties at $t$, then its multiplier
is at least three times this one. The candidate stayed
outside, so the linear allowance gives
$2^t y<3^{t-b}(N+b)\le3^{t-b+1}D$, contradicting the miss.
See [RecordRivals](../lean/Collatz/RecordRivals.lean), `missed_clear`.

**Sufficiency.** Start a rival again at its last visit below
$N$. For such a path the first two steps require the stated
congruence and the first-step size restriction. A rival
reaching at least $y$ must be past $k+1$. If it saves
$r=b-a>0$ falls, then
$$
   2^{3r}(v+1+a)\le3^{2r}D .
$$
Indeed $8(v+1+a)\le9D$ and $8\le9$. If $i+3r\le t$,
advance the linear ceiling to that date and on to $t$,
obtaining $2^t(T^iv+1)\le3^{t-b}D$, impossible.
For at least $b$ falls at an earlier date use
$2(v+1+b)\le3D$ with one column to spare. For $b+1$
or more at $t$ use $v+1+(b+1)\le3D$ directly. For $b$ at
$t$ the half-unit estimate excludes $2v+b+1<2D$.
The remaining tests now force the same date, height and
fall count. A restart would have shortened the path, so
this holds for **every** visit at least $y$ by $t$.
Any predicting path has source below $D$ and hence belongs
to the table. Its multiplier cannot give a prediction.
See [RecordWindow](../lean/Collatz/RecordWindow.lean),
`visit_key` and `test_rivals`.

## Searching for a missed record

Set $D=N$. The size conditions become $2b\le N$ and
$8(b-1)\le N$. The second comparison needs at most
$\lceil b/8\rceil$ starts by the [last-exit argument](outside_cost.md).
The candidate itself must be one of these.

The first comparison only requires $f_{k+1}(v)<b$ with
$v\equiv3\bmod4$. Fixing the first two parities as rises
leaves $k-1$ parity choices. At depth $d$ the two lifts
differ in their current value by the odd number $3^{h_d}$,
so either parity can be prescribed uniquely. Split the
list by its last choice. The recursion is Pascal's,
giving $\sum_{j=0}^{b-1}\binom{k-1}{j}$ entries before
filtering. The Lean proof uses the recursion directly and
certifies the upper bound $k^{b-1}$. The same list works
for all $t$. It can overlap the list of possible winners.
The count concerns distinct rows, with no claim about
bit complexity or caching. See [RivalRows](../lean/Collatz/RivalRows.lean)
and [RecordSearch](../lean/Collatz/RecordSearch.lean),
`low_rows`, `watch_size` and `find_record`.

[RecordExamples](../lean/Collatz/RecordExamples.lean)
checks a failure at $(N,t,b)=(28,11,3)$ and successes at
$(32,14,3)$ and $(105,22,6)$. In the last example only
row 103 can win and the record is 1079. The last-row
restriction in [the two-fall test](record_window.md)
does not persist at arbitrary fall counts.

## Comparison and scope

The parity correspondence is classical. See [Terras](https://doi.org/10.4064/aa-30-3-241-252)
and [the book's comparison](../lean/book/related-work.html).
The step here is to use the date of a rival and the error
in the inverse comparison together. This removes the need
to compute the inverse profile in this problem, unlike
[repairing it](outside_cost.md). It makes no claim about
typical first-drop times or a uniform bound on the number
of falls. The formal proofs use the core project.
