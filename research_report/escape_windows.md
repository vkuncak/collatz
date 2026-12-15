# What one escape would force in every large band

[Guide](../guide/escape_windows.md) · [Chapter 34](../lean/book/Chapter34.html) ·
[Log](../research_directions/inverse-error-2026-12-15/README.md) ·
[Verification](#verification)

We retain the shortcut $T$, writing $h_s(v)$ for
the number of odd inputs in $s$ steps from $v$. A visit
$(v,s)$ **wins** at its endpoint $T^s(v)$ if it has
the greatest multiplier $3^{h_s(v)}/2^s$ among **all**
visits there by time $s$, with ties awarded to the
smallest start. We call $v$ a permanent multiplier
winner if it wins for every $s$ (`AlwaysWins`). This
differs from winning against visitors with unlimited
time (`Best`) and from being permanently **first**
among starts in a given finite table (`FirstRows.Permanent`).

Two starts lie in the same component if their forward
paths meet, possibly at different times. All conclusions
here are proved in core Lean. No numerical result of
[Chapter 33](clock_agreement.md) or existence result of
[Chapter 31](bounded_winners.md) is used.

## A single interval reproduces all high visits

Put
$$
        N=\lfloor3m/2\rfloor,\qquad
        I_m=[m,\lfloor5m/3\rfloor]\cap\mathbb N.
$$

**Theorem.** Suppose $m\ge2^{500}$. For every $x<N$
and every $n$ with $y=T^n(x)\ge N$ there is $v\in I_m$
and $s\le n$ such that $T^s(v)=y$ and $(v,s)$ wins.

**Proof.** Take the first visit $(z,i)$ to $y$ from
the table $[0,N)$, settling ties by least row. Then
$0<i\le n$. We have $T(z)\ge N$, since otherwise we
could start there and take one fewer step. Hence
$3z+1\ge2N$ and $z\ge m$.

Choose the least start $v$ attaining the greatest
multiplier by time $i$. Its visit, at time $s\le i$,
wins at its own deadline. If $v<N$, first arrival gives
$s=i$ and $z\le v$. Otherwise $v>z$. By [the fixed
bound on competitors](rival_ranges.md),
$$
  v\le\frac{10}9\max(z,3\cdot2^{499})\le\frac{5m}3 .
$$
The proof does not require $x$ to escape and imposes
no upper bound on $n$.

**Same date or earlier.** For any $N>3\cdot2^{499}$,
if $s=i$ then $v=z$. Indeed if $v>z$, winning the tie
rule requires a strictly larger multiplier. At the
same time that costs a factor of at least three.
But [the high path estimate](../lean/Collatz/RivalRange.lean)
on the first visit gives
$$
  3^{h_i(v)}v\le 2^iy\le(10/9)\,3^{h_i(z)}z .
$$
Thus the only alternative to the original visit
is $v\ge N$ and $s<i$. See `first_leaves`, `window_visit`
and `same_or_above` in [VisitWindow](../lean/Collatz/VisitWindow.lean).

## One permanent winner in the original component

**Theorem.** For $m\ge2^{500}$ and $x<N$,
$$
 x\text{ escapes}\iff
 \exists v\in I_m\ \text{in the component of }x
            \text{ winning at every deadline}.
$$

**Proof.** A loss persists by appending a common
suffix. For any finite list of rows, take the largest
first loss time among rows ever losing, or zero if
none loses. Above the greatest height of this finite
table through that date, only permanent winners can
win. If $x$ escapes, choose such a high visit and
apply the preceding theorem. Its replacement reaches
the very same height. For the converse a positive
row winning at all times escapes by the [word criterion](multiplier_order.md),
and escape passes along a common future.
The existence of a last loss time for a finite list
gives no algorithm for finding it.

Write $W(m,L)$ for rejection of every $v\in I_m$ by
time $L$. It is decidable for given $m,L$. A single
instance with $m\ge2^{500}$ certifies boundedness of
**all** starts $x<N$. Thus boundedness of every
trajectory is equivalent to
$$
       \forall J\ \exists k\ge J,\ L,\quad W(2^k,L).
$$
The forward implication uses finiteness and persistence.
On a successful test at $m=2^k$, $k>0$, we need $L\ge k$.
The row $3\cdot2^{k-1}-1$ wins its first $k-1$ rises.
See `window_escape`, `sparse_lengths` and `window_wait`
in [WindowTest](../lean/Collatz/WindowTest.lean).

## Bounds on height and discovery time

**Theorem.** Assume $W(m,L)$ and $m\ge2^{500}$. Count
winning **visits**, with repetitions across rows,
$$
   D=\sum_{s=0}^{L-1}\#\{v\in I_m:(v,s)\text{ wins}\}
       \le L\,|I_m|.
$$
For the lower table $[0,N)$ the following hold.

* At most $N+D$ distinct values ever occur.
* All of them occur by time $D$, possibly on other rows.
* Each individual row repeats by time $N+D$.
* If $m=2^k$, then for all $x<N$ and $n\ge0$,
  $T^n(x)\le R(k+1,\min(n,L-1))$. Here $R$ is the
  [running maximum](fall_clock.md) over starts with
  exactly $k+1$ bits.

**Proof.** Every value at least $N$ must occur among
the $D$ visits, by replacement and persistence. The
table already has $N$ values at date zero. Its number
of new values per column is [nonincreasing](fall_clock.md#one-row-per-escaping-component),
since a rival can extend a path. More than $D$ columns
adding at least one new height each are impossible.
The bound on repetition follows by applying the
pigeonhole principle separately to each trajectory.

When $m=2^k$, all of $I_m$ lies in the next bit
length. A value below $N$ is bounded by the initial
value $N$ in that band. A replacement takes at most
$n$ steps and strictly fewer than $L$. This proves
the maximum bound. It does not identify the row for
$M(k+1,n)$, the maximum **in** the last column.
See [WindowHeights](../lean/Collatz/WindowHeights.lean),
especially `short_table`, `last_window_date`,
`window_repeat` and `window_max`.

## Two permanent winners near a cutoff

**Theorem.** In an escaping component meeting $[0,N)$
take its permanent first row $z$ for this table.
For $m\ge2^{500}$ it can be paired with a permanent
multiplier winner $v$ in that component, with
$m\le z\le v\le5m/3$. For every positive integer $q$,
once $m$ is sufficiently large we can require
$$
                    q(v-z)\le z .
$$
The threshold depends only on $q$. If $m>2^{500}$,
either $z=v$ or $z<N\le v$ and $v$ reaches a common
height strictly earlier.

**Proof.** Use [the permanent representative](fall_clock.md#one-row-per-escaping-component).
Choose a sufficiently high visit from $z$ as in the
preceding escape proof. Its own date $i$ is the first
from this table. This produces a permanent $v$ attaining
the best multiplier by $i$. Any smaller start than $z$
visiting by $i$ would contradict first arrival, so $z$
is the least actual start at that deadline. Our
[relative error bound](rival_ranges.md) applies to
every maximizing source. This proves the uniform
estimate. The alternatives follow from `same_or_above`.
At the stated strict threshold $N>3\cdot2^{499}$.

**Corollary.** For positive integers $a,b$ with
$a/b>3/2$, for every sufficiently large $m$ every
escaping component represented below $N$ has a permanent
multiplier winner in $[m,(a/b)m)$. Indeed take $q=3b$,
use $z<3m/2$ and $3b+1\le2a$. See `window_pair`,
`close_pair` and `in_every_interval` in
[WindowPair](../lean/Collatz/WindowPair.lean).

For **first visits alone** one needs no correction.
For every $m$, $x<N$ escaping gives a row $z$ in
$[m,N)$ that stays first in its own table $[0,z]$.
The permanent first row in $[0,N)$ does this by its
first step. This simpler result concerns `OwnRow`.
No global equality of the two contests is assumed.

## Five in three consecutive bit lengths

**Theorem.** For all sufficiently large $k$, each escaping
component meeting $[0,2^k)$ contains at least five distinct
permanent multiplier winners in $[2^k,2^{k+3})$.

**Proof.** For $a/b>3/2$ put $r$ consecutive intervals
between $b^r t$ and $a^r t$, with endpoints
$a^j b^{r-j} t$ for $j=0,\ldots,r$. The intervals are
closed on the left and open on the right. Once $b^r t$
exceeds the threshold above, each contains a winner
from the same component. Take $a=193,b=128,r=5$.
Then $193^5<8\cdot128^5$. For $k\ge35$ take
$t=2^{k-35}$.

**Equivalent test.** All trajectories are bounded if
and only if at arbitrarily large $k$ some deadline
leaves **at most four** winning rows in $[2^k,2^{k+3})$.
If bounded, each finite block eventually has no winners.
Conversely an escaping $x$ contradicts any such test for
sufficiently large $k$ with $x<2^k$. This counts all
survivors without testing which components they belong
to. It is an absolute bound. Even an exponentially small
fraction could leave far more than four survivors. See
`own_interval`, `geometric_rows`, `many_winners`,
`five_winners` and `four_left` in
[WindowCount](../lean/Collatz/WindowCount.lean).

## Comparison and scope

[207, §1 and corollary](https://rstation.ai/problems/collatz/papers/207/v1)
uses a representative minimizing corrected height in an
escaping component. The [one-copy test](one_binary.md)
identifies the absence of smaller visitors to the binary
lift with winning on the original row. Our interval
theorems require many such rows **in one component**,
with no common deadline for a competitor to arrive from
arbitrarily far away. Only the test at the row's own
date must keep succeeding. This is consistent with
uniqueness of the [unrestricted best source](multiplier_order.md).

The criteria do not give a practical verification
algorithm at the very large thresholds involved.
Boundedness would still allow nontrivial cycles.
No priority claim is made.

**Open question** Can we force a row winning both tests
for all times in the same component? If a pair differs
the two starts straddle a very short interval containing
the cutoff. Can many cutoffs exhibit this behavior?

## Verification

In `lean/` use the pinned toolchain and run

```sh
lake build Collatz.WindowHeights Collatz.WindowCount
lake env leanchecker -v Collatz.VisitWindow Collatz.WindowTest Collatz.WindowHeights Collatz.WindowPair Collatz.WindowCount
```

The [clock receipt](../lean/fall_clock_verification.txt)
includes the declarations above. No native evaluation
axiom is used in their proofs.
