# How the size of the table constrains inverse errors

[Chapter 30](../lean/book/Chapter30.html) ·
[Guide](../guide/table_margin.md) ·
[Rotation bound](error_law.md) ·
[Research log](../research_directions/inverse-error-2026-12-15/README.md)

Let $T$ be the shortcut map. By deadline $n$, let $a_n(y)$
be the least nonnegative starting value reaching $y$, let $p$
be the best multiplier $3^h/2^s$ on any such path of length
$s\le n$, and let $D_n(y)=\lfloor y/p\rfloor$. Put
$E_n(y)=D_n(y)-a_n(y)$, $F_n=\max_y E_n(y)$ and
$c=1/(6\ln 3)$. All logarithms with unspecified base are natural.

## A strict gap on polynomial tables

**Theorem (Lean with Mathlib).** Fix an integer $A\ge0$.
There is an explicit $\delta_A>0$ such that for all sufficiently
large $n$, all $v\le n^A$ and every $s\le n$,
$$
       E_n(T^s(v))\le(c-\delta_A)n .
$$
Consequently, along any sequence of deadlines $n\to\infty$
and targets $y$ with $E_n(y)/n\to c$, even the least start
eventually exceeds $n^A$ for each fixed $A$. So does $y$, by
the empty visit. The result applies regardless of which path
maximizes the multiplier. See [TableSize](../lean-mathlib/CollatzAnalysis/TableSize.lean)
(`polynomial_error`, `polynomial_table`, `needs_large_inputs`).
The earlier [source bound](error_law.md#a-finite-maximum-and-a-fixed-starting-value)
needs only a positive rate and gives $a_n(y)/n\to\infty$.

## Distinct states at good positions

Choose a shortest visit of length $s\le n$ from $x=a_n(y)$,
with states $X_i=T^i(x)$ and cumulative rise counts $h_i$.
All states through time $s$ are distinct since a repeated
segment could be deleted. Define
$$
 q=\frac{3^{h_s}}{2^s p},\quad r_i=\frac{q2^i}{3^{h_i}},
 \quad H_i=\left\lceil i\log_3 2+\log_3 q\right\rceil.
$$
Call $i<s$ good if $h_i=H_i$. Equivalently $r_i>1/3$
by the [rotation comparison](error_law.md#the-best-possible-weights).
Write $J$ for the number of other positions. We have
$$
          r_i X_i\le y/p < x+E_n(y)+1 .
$$
The first inequality drops the nonnegative additions in the
remaining segment. At good positions $X_i<3(x+n+1)$ by the
[quarter bound](fall_charges.md). Take $k$ with $2^k\ge3(x+n+1)$.
The next $k$ parities then determine the full value of $X_i$.
This uses the [classical parity coding](sections/background_words.tex).
In particular all blocks beginning at good $i<s-k$ are distinct.
No bound is needed on the intervening states. See the integer
part in [DistinctBlocks](../lean/Collatz/DistinctBlocks.lean) and
the [translation to weights](../lean-mathlib/CollatzAnalysis/BlockStates.lean).

## The rank of a mechanical block

**Lemma (Lean with Mathlib).** Fix any real $a,b$. The pattern
of strict increases in $H_i=\lceil ia+b\rceil$ has at most
$k+1$ different length-$k$ factors. A rank between zero
and $k$ recovers all $k$ increments, even for arbitrary $a$.

Indeed put $u_i=H_i-(ia+b)\in[0,1)$. Then
$$
 H_{i+r}-H_i=\lfloor ra\rfloor+\mathbf 1_{\{ra\}>u_i}.
$$
As $u_i$ increases the subsets of $1\le r\le k$ satisfying
the strict inequality are nested. Thus their sizes determine
them. This is the elementary bound from the theory of
mechanical words. We need only the upper bound. See
[CutRank](../lean-mathlib/CollatzAnalysis/CutRank.lean).

## A count allowing unevenly distributed edits

**Lemma (Lean with Mathlib).** For any $\eta>0$ define
$$
 D_\eta=1+\frac{2\ln(1+1/\eta)}{\eta}.
$$
Then
$$
 s\le k+D_\eta J+(k+1)e^{2\eta k}.
$$
If $J=0$ we have the stronger $s\le 2k+1$.

Here are the details. The argument applies to any integer
sequence compared with a rounded affine line, provided the
blocks of strict increases at the matching positions $i<s-k$
are distinct. There are $g\ge s-k-J$ such positions.
For each, store the rank of the ideal block and a subset
of the $k$ bits to flip to get the observed block. This
code is injective. If $d_i$ is the size of the subset,
then $\sum d_i\le 2kJ$. Indeed a disagreement of the
counts at one position can affect two bits and a given
bit belongs to at most $k$ blocks. This handles overlaps
and clusters of errors. For $J=0$, $g\le k+1$.

For $z=e^{-t}$ with $t\ge0$, summing over all codes gives
$$
 \sum_i e^{-td_i}\le(k+1)(1+e^{-t})^k.
$$
Sum $1+\eta k-td_i\le e^{\eta k}e^{-td_i}$ over the
$g$ blocks. If $2tJ\le\eta g$ and $e^{-t}\le\eta$ then
$g\le(k+1)e^{2\eta k}$. Otherwise, choosing
$t=\ln(1+1/\eta)$ ensures $e^{-t}\le\eta$ so only
$g<2tJ/\eta$ remains. Both cases give the claimed bound.
See [BlockEdits](../lean-mathlib/CollatzAnalysis/BlockEdits.lean)
and [EditWeights](../lean-mathlib/CollatzAnalysis/EditWeights.lean),
then `no_departures` and `length_edits` in BlockStates.

## From a finite inequality to a strict gap

Recall the [penalty](error_law.md#when-is-the-rate-attained)
$L=4(1-q)x+2J/9+(n-s)/3$. We proved
$$
 n\le\tfrac92 D_\eta L+k+(k+1)e^{2\eta k}
 \le\tfrac92 D_\eta L+2(1+1/\eta)e^{3\eta k}.
$$
If $x\le n^A$, take $k=\lfloor\log_2(3(x+n+1))\rfloor+1$.
For $n\ge18$, $2^k\le6(x+n+1)\le n^{A+2}$. Put
$\eta=(\ln2)/(6(A+2))$. The exponential in the last
bound is at most $\sqrt n$, so for all sufficiently large
$n$ we have $n\le9D_\eta L$. The uniform rotation bound
$E_n(y)+L/4\le(c+\varepsilon)n+K_\varepsilon$
now gives the theorem with $\delta_A=1/(72D_\eta)$,
taking $\varepsilon=\delta_A/2$ and $n$ large enough to absorb
$K_\varepsilon$. This is a size restriction on the causes of
large errors. Attainment of $c$ remains a separate question.

## An exact finite test for all missing rows

The prediction for $[0,N)$ accepts $y$ at deadline $t$ when
$D_t(y)<N$. Write $B(M,n)$ for the least number of final rows
containing **every** visit to **every** missed target, simultaneously
for $N\le M$ and $t\le n$. Thus $B(M,n)\le b$ is the predicate
`Multiplier.CoversMargin M n b`. We are locating all sources of
a miss. To recover a target in a particular table, just one
source may suffice.

**Theorem (Lean with Mathlib).** With $[z]_+=\max(z,0)$
and zero for an empty maximum,
$$
 B(M,n)=\max_{\substack{0\le t\le n\\0\le v<\min(M,2^t)}}
       [\min(M,D_t(T^t(v)))-v]_+ .
$$
Consequently for every $M\ge 2^n-1$,
$$
 B(M,n)=\max_{t\le n} F_t
       =\max_{\substack{0\le t\le n\\0\le v<2^t}}
          [D_t(T^t(v))-v]_+ .
$$
This computes the running worst error from $2^{n+1}-1$
forward endpoints and their profiles. It avoids both a
ternary-period search and computing any least input.
The cost of evaluating each profile is separate. The time
maximum is essential to this argument.

*Proof.* A miss at $t$ occurs exactly for
$a_t(y)<N\le D_t(y)$. The depth of the least start
below the cutoff is largest at $N=\min(M,D_t(y))$,
provided this exceeds the least start. Conversely every
visit from $v$ has $a_t(y)\le v$. This proves the lower
bound from every test on the right.

For the upper bound choose a visit from $x=a_t(y)$ in
$s\le t$ steps. Advancing the deadline cannot increase
$D$, so $D_t(y)\le D_s(y)$. If $x<2^s$, take $v=x$.
Otherwise the [binary minimum theorem](one_binary.md)
says its word wins at length $s$. Hence $D_s(y)-x$
is the word's tag. Its first binary representative
$v<2^s$ wins too. Therefore the difference
$D_s(T^s(v))-v$ is unchanged. In both cases $v\le x$
and the untruncated difference has not decreased.
Clipping by $M$ preserves the comparison, since the
maximum allowed difference $M-v$ has only increased.
This proves the first identity.

For $v<2^t$ the full binary period predicts this endpoint
correctly at size $2^t$, so $D_t(T^t(v))\le 2^t-1$.
The same reduction without clipping proves the second
identity. For the endpoint case $M=2^n-1$, any omitted
test has nonpositive difference. See the core search
[RowMargin](../lean/Collatz/RowMargin.lean) and
[FiniteMargin](../lean-mathlib/CollatzAnalysis/FiniteMargin.lean)
for the discharge of `WinsAbovePeriod`. The result is
unconditional.

## One set of rows at all earlier deadlines

**Corollary (Lean with Mathlib).** For fixed integer $A\ge0$,
put $d_A=\min(\delta_{2A},c/2)>0$. For all sufficiently
large $n$,
$$
                B(n^A,n)\le\lfloor (c-d_A)n\rfloor .
$$
If $t^2\ge n$ use the strict gap at $t$ since $n^A\le t^{2A}$.
For earlier times use $E_t\le t/4$. Use the same final rows
of any given table of size $N\le n^A$ through all deadlines.
Together with the predictions they recover the exact sets
seen, hence all first dates and running maxima. See
`polynomial_margins` and `polynomial_patch` in FiniteMargin.
For fixed dyadic tables compare [the sparse list](recovery_rows.md),
uniform over *unbounded* deadlines.

## Comparison and open problems

[Morse and Hedlund](https://doi.org/10.2307/2371431) and
[Lothaire, Chapter 2](https://doi.org/10.1017/CBO9781107326019.003)
provide the background on Sturmian complexity.
[Weaver 84](https://rstation.ai/problems/collatz/papers/84)
treats exact mechanical agreement including possible collisions.
Our exact-agreement argument is only for simple visits.
[Weaver 173](https://rstation.ai/problems/collatz/papers/173)
and [our descent bound](../research_directions/shifted-runs-2026-12-12/WINDOW.md)
use a linear bound on the number of local factors to force
descent in a logarithmic window. Here the blocks can have
many more patterns. Their total cost in edits from a prescribed
rounded line controls the inverse error. The proof does not
assume either manuscript or the Subspace Theorem. We make
no priority claim beyond this comparison.

**Open question** For fixed $A>1$, do polynomial tables
give $B(n^A,n)=o(n)$? For $A\le1$ the [source bound](error_law.md#a-finite-maximum-and-a-fixed-starting-value)
already gives this. Does some exponential family realize
$c$? These questions permit changing starts. The fixed-start
error bound holds even for a hypothetical unbounded trajectory.
