# Ordering competing paths by odd count

A simple arc means a finite stretch of the positive shortcut
trajectory whose inputs are distinct. Suppose all its inputs
are coprime to 3 and at least $2^{71}$. With natural logarithms,
its additive correction satisfies

$$
 S=\sum_{x\text{ odd input}}\log\left(1+\frac1{3x}\right)
 < \frac1{10},\qquad \exp S<\frac{10}9.
$$

This is a finite estimate with an explicit height hypothesis.
For a nonconverging trajectory in the section $9n-1$, the height
hypothesis follows from
[Barina's verification below $2^{71}$](https://doi.org/10.1007/s11227-025-07337-0),
an external computation. A divergent trajectory is injective,
so the estimate holds over its full length by the same proof.
A cycle permits one traversal. Repeated laps incur repeated
corrections.

The [earlier bound](../survivor-constraints-2026-12-12/SHORTEST.md)
gives $21/100$ for distinct odd values on one orbit above the
lower threshold $3\cdot2^{69}$. Here all inputs must meet the
height threshold. The improvement comes from reusing cumulative
counts for **all low odd counts together** and summing over a
finer grid of heights.

## What the estimate buys

Let two paths from $X$ and $Y$ have the same endpoint and balance
$B$. Write $h_X,h_Y$ for the odd counts and $S_X,S_Y$ for the
corrections. Each path has length $2h-B$. Multiplication of the
shortcut factors gives

$$
 \frac XY=(4/3)^{h_X-h_Y}\exp(S_Y-S_X).
$$

If $h_X>h_Y$ and the path from $X$ is a simple arc as above, then

$$
 X/Y>(9/10)(4/3)^{h_X-h_Y}\ge6/5.
$$

The path from $Y$ needs no simplicity or height assumption. In
particular, two such paths from the section with starting indices
$m,n$ and with $h_{9m-1}>h_{9n-1}$ satisfy $5m\ge6n$ by
integrality.

For a fixed $n$ in every $K_k$, consider any simple prefix with
the stated height bound. Every alternative path from the section
meeting this prefix's endpoint with the same balance has **at
least as many odd inputs**. Indeed, [synchronization](ONE.md)
gives $n$ minimal among all those sources. A path with fewer
odd inputs would violate the displayed ratio. This comparison
allows arbitrarily large earlier overshoots in the alternative
path. It applies at every time of a divergent trajectory under
the verification assumption. No uniform length cutoff on the
original prefix is needed.

For a nontrivial shortcut cycle with $q$ odd inputs and
[record period](../shifted-runs-2026-12-12/RECORD.md) $r$, one
traversal gives the stronger phase restriction

$$
 0<q-r\log_{4/3}2<\frac{1}{10\log(4/3)}<0.348.
$$

## Cumulative counts on one arc

For an integer $X$ write $A(X)$ for the number of inputs on
the arc below $X$, and $B(X)$ for the odd ones. Both vanish at
$X=2^{71}$. The estimate also holds for the entire set of distinct
values on a nonconverging orbit of units, by taking its preperiod
and one lap or by passing to the limit through finite arcs.

Fix $t\ge1$ and $0\le j\le t$. Among arc inputs below $X$,
those with at most $j$ odd steps in the next $t$ steps land below

$$
 U=\left\lceil3^j X/2^t+(3/2)^j\right\rceil.
$$

Indeed the largest additive term at fixed parity counts comes
from placing all odd inputs last, giving at most $(3/2)^j-1$.
Discard at most the final $t$ inputs of the arc. Each remaining
endpoint lies on the same arc and these endpoints are distinct,
since the inputs of the arc are distinct. Hence $A(U)+t$ bounds
the entire low-count part.

For the other inputs each parity word specifies a class modulo
$2^t$. Among numbers below $X$, such a class has at most
$L=\lceil X/2^t\rceil$ representatives. Every third consecutive
representative is divisible by 3, so at most
$M=L-\lfloor L/3\rfloor$ are admissible. Thus

$$
 A(X)\le A(U)+t+M\sum_{i>j}\binom ti,\qquad
 B(X)\le A(U)+t+M\sum_{i>j}\binom{t-1}{i-1}.
$$

The second count fixes the initial bit to one. In each sum
$i\le t$. The minimizing choices of $t,j$ may differ.

## Exact finite calculation

Starting at $X_0=2^{71}$ take in increasing order the thresholds

$$
 X=3r\cdot2^q,\qquad 8\le r\le15,\quad q\ge66,\quad
 X_0<X\le X_N=3\cdot2^{600}.
$$

For each threshold use $q\le t\le q+5$ and

$$
 \lfloor3t/5\rfloor-5\le j\le\lfloor63t/100\rfloor.
$$

Round $U$ up to the first earlier grid point at least $U$.
Skip a choice if there is no such point. Retain the best bound
from the two inequalities separately, starting with the trivial
bound $X$. Write $\widehat B$ for the resulting bound.

The identity $1/x=\int_x^\infty y^{-2}\,dy$ gives
$S\le\frac13\int_{X_0}^\infty B(y)y^{-2}\,dy$.
On each grid interval use the count at its upper end.
The [rational check](check_correction.py) verifies

$$
 \frac13\sum_{i=1}^N\widehat B(X_i)
   \left(\frac1{X_{i-1}}-\frac1{X_i}\right)
 <0.0996.
$$

## Tail beyond the grid

For $X=3\cdot2^k$ with $k\ge600$, take $t=k$ and
$j=\lfloor61k/100\rfloor$. Use $A(U)\le U\le4\cdot3^j$
and $M=2$. Weighting binary words of odd count $i$ by $(3/2)^i$
bounds the high count sum by $(5/2)^k(2/3)^{61k/100}$.
Both $3^{61/100}$ and $(5/2)(2/3)^{61/100}$ are less than
$2\rho$ for $\rho=49/50$. Since $k\le(2\rho)^k$, this gives
$B(3\cdot2^k)\le7(2\rho)^k$.

Integrating over each remaining dyadic interval by its upper
endpoint count bounds the remaining contribution by

$$
 \frac79\sum_{k>600}\rho^k
 <\frac79\frac{\rho^{600}}{1-\rho}<0.0003.
$$

This proves the claimed logarithmic estimate. Even the coprimality
assumption can be omitted. Before entering the units permanently
there can be at most one odd input, which costs at most
$1/(3\cdot2^{71})$ within the remaining margin. The power series
gives $\exp S\le1/(1-S)<10/9$. Run
`python3 check_correction.py` for the exact inequalities and
the finite sum. The proof is independent of the Lean development.
