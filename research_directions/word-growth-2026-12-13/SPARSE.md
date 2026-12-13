# A short positive sum limits how high a start can climb

Let $\lg=\log_2$, $\kappa=\lg3$, $\Delta=1-\kappa/2$.
Fix two integers $J,m\ge0$. Count visits to $20\bmod27$ at
times $1,\ldots,t$, with repetitions and excluding the start.
Time counts shortcut steps. The estimates here use the rational
$S$-adic Subspace Theorem. Lean takes the needed instance
[as an explicit argument](../../lean-mathlib/CollatzAnalysis/Positive.lean).

## Theorem

If $x=\sum_{i=1}^m 2^{a_i}3^{b_i} c_i$ with nonnegative integer
exponents and **positive integer** $c_i$, then simultaneously at
all times with at most $J$ visits, as $x\to\infty$,
$$
 \boxed{T^t(x)\le x^{1+o(1)} \left(\prod_i c_i\right)^{\kappa-1}.}
$$
This holds uniformly over the representations and includes fewer
than $m$ summands. The cutoff is ineffective. The number of summands
and visits must remain bounded.

* If $x$ has a bounded number of nonzero binary digits or a bounded
  number of nonzero ternary digits, the upper exponent is **one**.
  A ternary digit 2 can go into $2^{a_i}$. The exponent is sharp
  since $t=0$ is allowed.
* In particular, $2^k+1$ has upper exponent one. In contrast,
  $2^k-1$ reaches $3^k-1$ in $k$ steps. Among these steps there
  are at most two visits, since after three rises the residue is
  26 and further rises preserve it. Allowing subtraction in the
  displayed expansion would invalidate the theorem.
* A jump ending at $y$ with $4y+1=3^h u$ gives
  $T^t(y)\le y^{1+o(1)}u^{\kappa-1}$ at every time with at most
  $J$ further visits. In particular the upper exponent from the
  endpoint of any [perfect jump](COST.md#all-equality-cases)
  is one. This also covers the [near-gap family](COST.md#the-gap-is-sharp).
  There is no conflict with the [second logarithm](SHORTEST.md).
  A factor which is a power of $\log y$ fits into $y^{o(1)}$.

The first two bullets use the expansion of $x+1$ obtained by adding
a distinguished term 1 to the given sum. The third uses
$4(y+1)=3+3^h u$ and the more general version below.

## Why the very small term matters

Use $N=X+\sum_i Y_i$ with $X=3^h u$ and $Y_i=2^{a_i}3^{b_i}c_i$,
all terms positive. For a fixed bound on the number of terms,
$$
 v_2(N)\le\lg u+\sum_i\lg c_i+o(\lg N).
$$
Equivalently, for an arbitrary sum we can choose the term with the
smallest $a_i$ and add just $\min_i a_i$ to $\sum_i\lg c_i$.
Unlike the [signed argument](BOUNDED.md#2-the-arithmetic-step),
we do not require any summand to dominate.

Here are the details of the reduction to the usual Subspace Theorem.
Take the form $L=l_0 X+\sum_i l_i Y_i$ with fixed integer
coefficients $l_0>0$, $l_i\ge0$. Replace the first coordinate form
at 2 by $L$, leaving all the others there and all those at 3 and
infinity unchanged. The system at 2 is independent because $l_0$
is nonzero. When $2^t\mid L$, the product of local absolute values
is at most $u\,2^{-t}\prod_i c_i$. For $u\le2^U,c_i\le2^{C_i}$
and a common height bound $2^H$ on all coordinates, a violation of
$$
 rt\le r\left(U+\sum_i C_i\right)+H
$$
makes the product less than $2^{-H/r}$. The Subspace Theorem
gives finitely many exceptional hyperplanes once $\max(X,|L|)$
is sufficiently large, since this implies a large vector for fixed
coefficients. This is exactly the input `SubspaceHeight`.
For the one-dimensional case no exception is needed at large
height since $v_2(l_0 X)\le v_2(l_0)+\lg u$.
For the underlying theorem and primitive-vector reduction see
[the report](../../research_report/sections/paper173_algebra.tex),
[Bilu's exposition](https://arxiv.org/abs/0907.2098) and
[the previous formulation](BOUNDED.md#2-the-arithmetic-step).

### How to eliminate a relation without losing positivity

Orient an exceptional relation $E=e_0 X+\sum_i e_iY_i=0$ so
$e_0\le0$. Some $e_j$ is positive since the coordinates are
strictly positive. Among those, minimize $l_j/e_j$. Use the new
form
$$
 L'=e_jL-l_jE.
$$
It has zero coefficient on $Y_j$, strictly positive coefficient
on $X$, and every other coefficient is nonnegative by minimality
or by $e_i\le0$. On the exceptional set its value is $e_jL$.
Thus both the divisibility and the large-value condition survive.
The cost of the removed column was nonnegative. Induct on the
number of auxiliary terms, taking the maximum of the finitely
many new cutoffs. Taking $L=N$, $H=\lceil\lg N\rceil$ and
arbitrarily large fixed $r$ proves the assertion.

[Positive.lean](../../lean-mathlib/CollatzAnalysis/Positive.lean)
checks the orientation, choice by rational ratios, elimination,
induction over exceptional subspaces and passage to sums of
bounded length. `SubspaceHeight.atTwo` also recovers the earlier
arithmetic hypothesis when the first term is largest.

## The orbit calculation

Allow a nonnegative binary shift $a$ and a positive expansion of
$2^a(x+1)$ with distinguished term $3^h u$ and at most $m$
other terms as above. Let $C=U+\sum C_i$ be the total cost in bits.
The [shared Lean operations](../../lean/Collatz/Sums.lean) compose
such an expansion with affine pieces.

Write $z=T^t(x)$, $A$ for the number of $26\to26$ steps and
$P=t-A$. The [piece decomposition](BOUNDED.md#1-pieces-separated-by-the-visits)
has at most $d=4J+4$ pieces. Multiply the initial expansion by
$3^{\text{total rises}}$, and add the corrections, each multiplied
by $2^{a+\text{earlier steps}}3^{\text{later rises}}$. The
result is exactly $2^{a+t}(z+1)$. Each correction costs at most
its piece length plus nine bits, and all self pieces cost zero.
For large $z$, the positive sum bound now gives
$$
 r(a+A)\le r(C+9d)+a+t+\lfloor\lg(z+1)\rfloor+1 .
$$
This is `sparse_visits_int`. The previous
[time bound](BOUNDED.md#formal-real-estimates) gives
$t\le32(\lg(x+1)+D)$ with $D=1+9d$. The piece count also gives
$$
 \lg(z+1)+\Delta P\le\lg(x+1)+(\kappa-1)A+D.
$$
Take $r\ge72$ with $r\epsilon\ge72$. Then, for $z$ above a fixed
cutoff depending on $\epsilon,J,m$, Lean proves
$$
\begin{aligned}
 A+(1-\epsilon)a &\le C+\epsilon\lg(x+1)+2D,\\
 \lg(z+1)+\Delta P+(\kappa-1)(1-\epsilon)a
 &\le(1+\epsilon)\lg(x+1)+(\kappa-1)C+3D .
\end{aligned}
$$
The shift is unrestricted. For the initial theorem take $a=0$,
$u=1,h=0$ and all costs rounded up. A bounded number of roundings
is harmless. A small endpoint satisfies the initial theorem directly.

[Sparse.lean](../../lean-mathlib/CollatzAnalysis/Sparse.lean)
contains `sparse_estimate` with the finite constants, `sparse_log`,
`sparse_start`, `two_power_plus_one`, `after_landing_log` and
`after_pure_power`. See the [shared checks](../../lean/sums_verification.txt)
and [Mathlib statements and checks](../../lean-mathlib/verification.txt).

## What this changes for the growth question

An excursion of order $x^{\kappa-o(1)}$ at bounded visits requires
$\prod c_i\ge x^{1-o(1)}$ in **every** bounded positive expansion
of $x$. The ordinary single cofactor $c=x$ gives the reverse bound.
For instance, a macroscopic block of zero bits precludes such growth.
Writing $x=2^{j+\ell}q+r$ with $0\le r<2^j,\ q>0$ gives cost at
most $\lg x-\ell+O(1)$ by using $q,r$ as cofactors and omitting
$r$ when zero. The same reasoning works in base three.

For a fixed power gain above $\kappa$ the number of visits must
already diverge. The next question is how to use a similar cost for
the **word correction itself**, where the number of pieces can grow.
The estimate here does not allow an increasing dimension in the
Subspace Theorem.
