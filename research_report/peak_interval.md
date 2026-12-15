# A kernel certificate for an exact interval of record cutoffs

[Guide](../guide/peak_interval.md) · [Chapter 47](../lean/book/Chapter47.html) ·
[Kernel dependencies](../lean/record64_kernel_verification.txt) ·
[Original compiled check](../lean/record64_verification.txt)

All times in this note count the shortcut $T$. The original
[deadline search](fall_clock.md#the-64-bit-example) classified
paths by their ability to beat an earlier record. Here we
already know a good winning row. How much less work can
we do by comparing directly to it?

## A congruence and two finite tests

Take $s$ steps and $3r=1+2^s q$. For a parity word define
$C$ by starting at zero on the empty word and prefixing
a rise by $C\mapsto2r C$ or a fall by $C\mapsto1+2C$.
Then $2^s\mid x+1+C$ for the word of $x$.
Indeed $2(Tx+1)$ is $3(x+1)$ on a rise and $x+2$
on a fall. Multiply the shorter divisibility by $2r$
or by 2 respectively. For a single fall we get $(2r)^i$.
For two falls the result is
$$
                (2r)^i+2(2r)^j,\qquad 0\le i\le j\le s-2 .
$$
The indices count rises before each fall. See
[FallSum](../lean/Collatz/FallSum.lean), `scaled_word`,
`sum_single` and `sum_pair`.

Write $u_i=(2r)^i\bmod2^s$ for $0\le i<s$ and
$A(c)=2^s-(c\bmod2^s)$. For $N<2^s$ every $x<N$
satisfies $x+1=A(C)$. There are two sufficient checks.

* $A(u_i)>N$ for every $i$. No row below $N$ has
  exactly one fall. Zero falls are excluded by $N<2^s$.
* $A(u_i+2u_j)\notin(D,N]$ for every pair $i,j$.
  Every two-fall row below $N$ starts below $D$.

The square of pairs includes extra pairs. Thus failure
of this test alone does not imply a counterexample.
[ResiduePairs](../lean/Collatz/ResiduePairs.lean) and
[TwoFallCover](../lean/Collatz/TwoFallCover.lean)
prove `no_single`, `no_pair` and `fewer_cut`.

## Why the single cut is sufficient

**Theorem.** Suppose $2^k\le N<2^{k+1}$, $D\le N$,
$8(N+1)\le9D$ and $t\ge k+2$. Suppose $x+1=D$,
$y=T^t x\ge3^k$ and $2^t y\ge3^{t-2}D$.
If at $s=t-2$ all $v<N$ have at least two falls,
and all with exactly two satisfy $v<D$, then $y$ is
a strict record in the $N$-row table with a unique
visit $(x,t)$ by the deadline. The inverse estimate
misses it at cutoff $D$.

Apply the [two-cutoff theorem](fall_lag.md#two-cutoffs)
with $b=2$. Any one-fall challenger after $k+1$ must
have $i\ge t-2$. This is impossible. A two-fall
challenger at $t$ has two at $t-2$, so $v<D$. The
remaining condition $2D\le2v+3$ forces $v=x$.
See `two_clear` and `two_max`. The proof can infer the
candidate's fall count from the comparison itself.

## The full plateau

Put
$$
\begin{aligned}
 D &=18045084708591108096,\\
 N &=18850102353639809023,\\
 H &=14347569155284272339461489915042.
\end{aligned}
$$
**Theorem.** For $0\le v<m$ each of the following is
equivalent to $D\le m\le N$.

1. The maximum at step 73 is $H$.
2. The maximum through step 73 is $H$.
3. The height $H$ sets a strict running record at step 73.

In the largest table there is a unique visit by that date
from $D-1$ at step 73. For $k=64$, $t=73$, $s=71$,
$r=(2^{71}+1)/3$ the two residue tests pass. One direct
trajectory supplies $H$ and all size conditions hold.
The previous theorem proves uniqueness. Smaller tables
with $m<D$ lose that visit. The start $N$, present
as soon as $m>N$, reaches
$14987635218707152666383881925614>H$ at step 73.
The interval contains exactly 805,017,645,048,700,928
integers, including $2^{64}$. Taking that table and
restricting to its upper half, which contains $D-1$,
gives $M(64,73)=R(64,73)=H$, strictly greater than
every earlier column. See [PeakInterval](../lean/Collatz/PeakInterval.lean)
and [Peak64](../lean/Collatz/Peak64.lean), `plateau64` and
`maximum64_kernel`.

## Inverse estimates on all prefixes

Any rival reaching the same intermediate value by its
date could continue to the record. Thus every prefix
through 73 is unique by its own date among starts
below $N$. Moreover, the [short multiplier criterion](outside_cost.md)
applies at 73 since there are only two falls.
For each prefix a better multiplier would also extend
to a better one at the final date. This comparison
allows **all** starting numbers. Hence the inverse
estimate on each prefix is obtained exactly by dividing
by the multiplier of this row. The 74 integer quotients are
$D-1$ for $0\le i\le21$ and $D$ for $22\le i\le73$.
In particular the inverse test predicts $H$ by time
73 exactly for $m>D$. See [Inverse64](../lean/Collatz/Inverse64.lean),
`first64`, `predict64` and `cutoff64`.

## Comparison with existing methods

The finite coding is classical ([Terras](https://doi.org/10.4064/aa-30-3-241-252)).
Compare [Bernstein's non-iterative formula](https://cr.yp.to/papers/231.pdf)
and the [Bernstein–Lagarias conjugacy](https://doi.org/10.4153/CJM-1996-060-x).
Here it is convenient to shift by one and record the sparse
**even** positions. The use of the congruence together with
a bound on rival dates and the resulting exact interval
of cutoffs are the additions to the project.

The earlier computation runs 37,694 surviving trajectories
from 64 to 73 using a native axiom. Here 71 residues and
5,041 arithmetic comparisons of pairs cover the distant
rows. The lower and upper endpoints need one actual path
each. The second verification uses only the standard Lean
axioms. Compare the [two receipts and reproduction commands](../lean/README.md#checking-the-64-bit-record).
Neither proof establishes convergence of the 64-bit band.
