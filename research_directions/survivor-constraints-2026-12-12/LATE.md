# Arbitrarily late visits and a density theorem for unrestricted arms

For the shortcut map $T$, write $o_t(v)$ for the number of odd inputs
in the first $t$ steps from $v$. A **distinct endpoint** is counted once,
regardless of the number of times or ways in which it is reached.
This distinction lets us bound an infinite union of visits including
possible repeated laps around a cycle.

## Lemma 2. A small set contains every late endpoint in the height range

Set $H=2^n$, $L=\lfloor n/4\rfloor$, $K=H^{0.99}$, $U=4H^{1+1/2000}$.
Then
$$
\#\{z\le U:\ z=T^d y,\quad 1\le y\le 2H,\quad d\ge L\}
=O(n H^{0.995}).
$$
Here and below orbit inputs are positive integers. There is **no upper
bound on $d$**. The implicit constant is absolute.

**Proof.** Call $v\le U$ exceptional if $T^L v>K$. A word of length
$L$ with at most $0.59L$ odd inputs has
$$
T^L v\le3^{0.59L}(U/2^L+1)<K
$$
for all sufficiently large $n$, since $\log_2 3<1.6$ and
$1.0005-(1-1.6\cdot0.59)/4=0.9865$.
Each binary word occurs exactly once per full interval of $2^L$
consecutive sources. This follows by induction since a shift by $2^L$
changes the endpoint by an odd number. Including the last partial
interval, Hoeffding's inequality gives at most
$$
(U+2^L)\exp(-2(0.09)^2L)=O(H^{0.995})
$$
exceptional integers, since $0.00405/\ln 2>0.0055$.

Count endpoints $\le K$ and exceptional endpoints directly. For any other
such $z$ choose an actual path to it as in the statement.

* If the path has visited $[1,K]$ by the meeting, start at its **last**
  such visit. This gives one of at most $\lfloor K\rfloor$ starting states.
* Otherwise $y$ is exceptional because $d\ge L$ and $T^L y>K$.
  Use $y$ as the starting state.

From each chosen state follow the orbit until its next visit to $[1,K]$
(or forever if it has none). Before that visit there are at most $L$
positions above $K$ occupied by nonexceptional integers $\le U$.
Indeed the **first** such integer forces a visit to $[1,K]$ within
$L$ steps. No upper bound on intermediate excursions is used. Summing
proves the claim. $\square$

This is the step that permits ordinary-integer conclusions. Counting
formal words, or assigning a small measure to a countable union of
3-adic balls, would not by itself give an upper bound on natural density.

## Theorem 2. Computable density for any fixed forward word

Let $P$ be an infinite positive arithmetic progression on which the same
length-$A$ forward word is actual, with $B$ odd inputs. Put
$z=T^A x=(3^B x+C)/2^A$ on $P$, $C\ge0$. For $S=20+27\mathbb Z_{\ge0}$
the set
$$
\{x\in P:\ \exists\, y\in S,\ 0<y<x,\ d\ge0,\ T^d y=z\}
$$
has a computable relative natural density in $P$. When $P\subseteq S$,
this includes every smaller-$S$ meeting at any source time $\le A$
by extending both arms to $A$.

More precisely, for each inverse word of length $d$ with $k$ odd
inversions, write
$$
y=\rho x+\beta,\quad
\rho=2^{d-A}3^{B-k},\qquad
\beta=\rho C/3^B-C'/3^k.
$$
Here $C'$ is the nonnegative numerator offset of the reversed forward
word on the $y$-arm, so $C'< 3^k 2^d$ by the elementary geometric
bound on the affine offset. Keep the words with $\rho<1$ or
$\rho=1,\ \beta<0$. Take the relative measure of the union of their
terminal congruences $y\equiv20\bmod 27$ on $P$, including integrality.
Measure means uniform fractions of the free progression parameter
modulo powers of three, followed by increasing finite unions.
This measure equals the stated natural density.

**Proof.** On integer $z$ each terminal congruence is a single linear
congruence $2^d z-C'\equiv20\cdot3^k\bmod 3^{k+3}$. Terminal integrality
gives an actual positive path by reversing the operations as in
[Theorem 1](EARLY.md). For fixed words kept by the test, the strict size
inequality holds eventually. Thus finite unions give lower bounds on
the lower relative density. Each is computed by finite congruences.

On a dyadic block $H\le x<2H$ the affine map to $z$ is injective and,
for fixed $P,A$, has $z\le U$ eventually. By Lemma 2 the endpoints
coming from $d\ge L$ contribute $o(H)$ starts. For $d<L$, a slope
$\rho>1$ differs from 1 by at least $2^{-A}3^{-k}$. Then $y<x$ would
force $x<2^A6^d$, impossible for large $n$ since $\log_2 6<3$.
The equality case is decided exactly by the sign of $\beta$.

For each such short word, counting the allowed congruence on any
subinterval of the dyadic block introduces at most one extra start.
The total rounding error is at most $2^L$ since there are fewer
than $2^L$ possible words. Apply this error bound only to the words
outside a fixed finite truncation, counting the finite union itself
without overlaps. To verify summability, write $P=x_0+p\mathbb Z_{\ge0}$
and $e=v_3(p)$. The common word implies $2^A\mid p$. At $q=k-B>0$
each word costs at most $3^{e-3-q}$ in relative measure by the
congruence. The admissible lengths satisfy $d\le A+\kappa q$ where
$\kappa=\log_2 3$. With $b=8/3$ one has
$$
\binom{d}{B+q}\le b^d(3/5)^{B+q},
$$
by the binomial theorem. Summing over lengths gives the bound
$$
\frac85\,3^{e-3} b^A (3/5)^B \theta^q,
\qquad
\theta=b^{8/5}/5<1
$$
on the total relative cost at $q$, using $\kappa<8/5$.
Nonpositive $q$ give only finitely many eligible words.
So the discarded cost tends effectively to zero. The errors on dyadic
blocks, including a last partial block, sum to $o(H)$ up to height $2H$.
Let the finite truncation grow. Both density bounds coincide. $\square$

The fixed-word arithmetic comes from the [compiler](../sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md).
The extra statement here concerns all incoming words together. The
algorithm need not be fast. Its truncation may grow with the source
word. [The annulus calculation](DENSITY.md) gives much stronger uniform
bounds in that case.
