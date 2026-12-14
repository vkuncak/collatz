# One fixed start across all depths

[Guide](../guide/fixed_copies.md) ·
[Chapter 23](../lean/book/Chapter23.html) ·
[Multiplier order](multiplier_order.md) ·
[One binary word](first_winners.md) ·
[Earlier ratio](ratio_law.md)

For the shortcut map $T$, take the table with rows $0\le v<M2^n$
and columns zero through $n$. An entry is **first** if no row
has visited its height sooner and no smaller row visits it at
the same time. Keep a positive integer $x$ fixed. Whenever
$x<2^n$ the $M$ copies are
$$
             x+j2^n,\quad 0\le j<M .
$$
Write $\mathcal F(x,n,M,j)$ for the assertion that the last entry in
this row is first. The Lean name is `Multiplier.FirstCopy`.
The trajectories being tested
have moving starts. It is the **low part** $x$ that stays put.

## A single cutoff works for every period count

**Theorem (Lean).** For each $x>0$ there is a unique rational
$r_x\in[2/3,1]$ with denominator a power of three such that
for some $L=L(x)$ and **all** $n\ge L$, $M>0$ and $0\le j<M$,
$$
     x<2^n,\qquad \mathcal F(x,n,M,j)\iff j/M\ge r_x.
$$
Equality counts as success. Also $r_x<1$ if and only if $x$
passes the [word test](multiplier_order.md#two-finite-tests-for-boundedness)
at every time. This implies escape of $x$. Every escaping
component contains such an $x$, but an arbitrary escaping start
in that component can lose to a rival.

The fixed-start quantifier is essential. The
[earlier result](first_winners.md#how-many-periods-suffice)
lets the number of periods grow with depth to cover every word
of the given length at once. Here there is one cutoff for
all depths after $L(x)$, with no bound asserted on that date.
See [CopyCutoff](../lean/Collatz/CopyCutoff.lean),
`copy_cutoff`, `CopyCutoff.unique` and `fixed_component`.

## Exact stabilization along escaping trajectories

Let $Y_n=T^n(x)$ and $H_n=3^{h_n(x)}$, where $h_n(x)$ is
the number of odd inputs before time $n$. Let $B_n$ denote
$2^n$ times the largest multiplier among **all** strictly
earlier arrivals at $Y_n$, or zero at time zero. A rival
$v$ at time $s<n$ with $T^s(v)=Y_n$ has multiplier
$3^{h_s(v)}/2^s$. We have not restricted its start.

**Theorem (Lean).** If $x$ escapes, the raw ratio $B_n/H_n$
is eventually constant and $Y_n/H_n\to0$. This conclusion
does not require permanent success of the word test.

**Proof.** Pick $i>0$ so that the path from $z=T^i(x)$ stays
above $2^{500}$. At time $i+j$ the start $z$ itself competes
in the strictly earlier race, taking $j$ steps. A maximizing
rival has multiplier at least that of this path. The
[simple high path estimate](../lean/Collatz/ArcBudget.lean)
therefore gives
$$
 v\le\frac{2^jY_{i+j}}{3^{h_j(z)}}\le\frac{10z}{9}.
$$
The same inequality shows that $2^nY_n/H_n$ is eventually
bounded, proving the claim about the endpoint.

There are only finitely many possible maximizing starts
from this date on. Once $v$ gets ahead, it stays ahead by
taking the same steps from the meeting point. Each such $v$
escapes and never repeats. Consequently its lead in time
is unique. Take $m\ge i$ late enough that every rival in
the finite set that ever gets ahead has done so by $m$.
Every best earlier comparison at $m+d$ was already available
at $m$, and the best one at $m$ remains available at $m+d$.
Both $B_m$ and $H_m$ acquire exactly the factor $3^{h_d(Y_m)}$.

[FixedRivals](../lean/Collatz/FixedRivals.lean) proves
`finite_arrivals` and `fixed_offset` for arbitrary natural-number
maps, then `finite_earlier_sources`, `stable_previous`, `stable_ratio`,
`bounded_correction` and `tiny_endpoint` for $T$. Finitely
many rivals do not give a deadline by which all meetings
that will ever happen must already have happened in a search.

## Why no rounding error remains

An eventual loss forces failure for every copy from that date
on. Use $r_x=1$. Otherwise the [boundedness test](multiplier_order.md)
implies escape. A nonempty winning prefix has
$2/3\le B_n/H_n<1$. The lower bound uses the rival $T(x)$,
which drops the first step. Write the stabilized fraction
as $a/b=B_m/H_m$. For $x<2^n$ the
[exact grid test](first_winners.md#a-whole-interval-of-copies) is
$$
 M B_n\le Y_n+H_n j
   \iff M a\le b j+bY_n/H_n .
$$
The last summand is eventually less than one, independently
of $M$ and $j$. Everything else is integral. This proves
the cutoff claim. For uniqueness, a candidate $a/b<1$ is
itself a test fraction at $M=b,j=a$. See `grid_round` in
[CopyCutoff](../lean/Collatz/CopyCutoff.lean).

## One finite failure per pair

**Theorem (Lean).** Fix $x>0$, $M>0$, $j<M$. Once $2^n>x$,
failure of $\mathcal F(x,n,M,j)$ persists at every larger depth.
Consequently
$$
 \begin{aligned}
 &\text{Every shortcut trajectory is bounded}\\
 &\quad\iff
 \forall x,M>0\;\exists n,\quad
 x<2^n\ \text{and}\ \neg \mathcal F(x,n,M,M-1).
 \end{aligned}
$$

An earlier rival can follow every common suffix. Its relative
multiplier stays the same. Taking the best rival at each step
can therefore only increase $B_n/H_n$.
Meanwhile $Y_n/H_n$ cannot increase. Thus the grid test
can only get harder and word losses persist. If every
trajectory is bounded each positive $x$ loses eventually.
Conversely, an escaping component has a representative
passing all word tests. For its $a/b<1$ the choice
$M=b,j=b-1$ works forever once the cutoff applies.
By persistence it also works at every earlier eligible depth.
See [CopyPrefix](../lean/Collatz/CopyPrefix.lean),
`FirstCopy.prefix`, `all_depths_copy` and `bounded_one_failure`.

**Open question** Can one prove failure for every pair?
The reduction replaces $3^n$ periods by an arbitrary fixed
count. It does not supply one absolute count that detects
every possible escape. Boundedness still leaves the question
of nontrivial cycles.

## A 51-step plateau from 27

**Theorem (Lean).** With $x=27$, the least $M$ for which the
last copy is first at $n=5,6,7,8$ is respectively $2,6,8,9$.
For every $n\ge8$, $0\le j<M$,
$$
 \mathcal F(27,n,M,j)\iff n\le58\ \text{and}\ 8M\le9j .
$$

**Proof.** First, the lower bound on $j$ has a concrete witness.
The two [five-bit maxima](../lean/Collatz/FixedTime.lean) satisfy
$T^5(31)=T^8(27)=242$. Displace the starts by $2^5(9m)$ and
$2^8m$ respectively. Both endpoints increase by $3^7m$.
With $m=2^{n-8}j$, take $n-8$ more steps on each path. Thus
$$
 T^{n-3}(31+9j2^{n-3})=T^n(27+j2^n).
$$
The earlier start is in range precisely for $9j<8M$.
See `earlier31`. This gives the necessity of the cutoff
for every $n\ge8$. To prove sufficiency up to step 58,
we must also exclude other competitors.

At depth 58 the endpoint is 46 with 37 rises.
The earlier arrival from 31 has 35 rises in 55 steps, giving
$P=8\cdot3^{35}$ in units of $2^{-58}$. A rival with at least
this multiplier must have $Pv\le2^{58}\cdot46$ by dropping
the nonnegative affine correction. Since $34P>2^{58}\cdot46$
it is enough to inspect $34\cdot59$ pairs. The only two hits
are exactly the two just named. At step 59 even the empty
path beats the multiplier from 27. At depths 8 and 58 the
earlier ratio is $8/9$ and $9Y_n<H_n$, so the same integer
test works at both ends. Persistence covers the intervening
depths. Compare [the original, unlifted table of 28 starts](corner_records.md#fifty-four-permanent-misses).

See [ScreenRivals](../lean/Collatz/ScreenRivals.lean) for the
general source bound `rival_cap`, the finite certificate
`Screen.bounds`, the kernel check `arrivals_at_46`, and
`copies27`. The small initial counts are `copy_example`.
The calculation does not use native evaluation.

## Relation to earlier work

[Alhawarat and Schimmelpfennig](https://doi.org/10.5281/zenodo.24998185) use
an infinite-product comparison on escaping components.
[Leen](https://doi.org/10.5281/zenodo.23268751) studies
meetings at equal counts. The agent-authored rStation
manuscripts [152](https://rstation.ai/problems/collatz/papers/152/v1)
and [167](https://rstation.ai/problems/collatz/papers/167/v1)
supply the finite inverse comparison discussed in the
[earlier review](multiplier_order.md). The [ratio law](ratio_law.md)
concerns a random word. Here the proof holds for **every**
fixed positive integer, including exceptional ones, and gives
a simultaneous rule for actual first appearances. No claim
of priority is intended.
