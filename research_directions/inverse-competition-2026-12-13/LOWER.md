# Many least sources at a fixed record depth

Use the [record clock](../shifted-runs-2026-12-12/RECORD.md)
starting at $9n-1$. Write $K_k$ for the least positive sources of
positive outputs of $P^k$. Its [natural density exists](../shifted-runs-2026-12-12/STRIP.md).
Put
$$
 \alpha=\log_3 2,\quad \delta=2\alpha-1,\quad
 \rho=2^{H_2(\alpha)-1},\quad
 \eta=\rho^{1/\delta}=0.8759303612\ldots,
$$
where $H_2$ is binary entropy in bits.

**Theorem.** There is an absolute $c>0$ such that
$$
 d(K_k)\ge c\,\eta^k k^{-3/2}\qquad(k\ge1).
$$

The proof counts many paths with growing prefix multipliers. They
need not start at least sources. We show that on a large subfamily
only boundedly many starts can have a given output. Taking the least
source of each output can only move it to the left.

## A weighted ballot estimate

Use independent bits of probability $\alpha$ for one, write $o_j$
for the first $j$ bits' odd count, and put $S_j=o_j-\alpha j$.
For $Z=S$ or $Z=-S$, and any fixed $\lambda>0$, $b\ge0$,
$$
 \mathbb E\left[e^{-\lambda Z_j}\,
 \mathbf 1_{\{Z_i\ge-b,\ 1\le i\le j\}}\right]
 \ll_{\lambda,b}(1+j)^{-3/2}. \tag{1}
$$

For $b=0$, prefix weights cannot tie since $\alpha$ is irrational.
The [ballot factorization](../sparse-formalization-2026-12-12/VASILYEV.md#the-ballot-estimate)
gives the generating function for the left side, including the
constant one,
$$
 \exp\!\left(\sum_{j\ge1}\frac{u^j}{j}
 \mathbb E[e^{-\lambda Z_j}\mathbf 1_{\{Z_j>0\}}]\right).
$$
Indeed one weights each letter by its probability times
$u e^{-\lambda\Delta Z}$ in that same two-variable identity.
Each binomial atom is $O(j^{-1/2})$ by Stirling's formula and
the positive endpoint weights form a geometric progression. Thus
the coefficients in the exponent are $O((j+1)^{-3/2})$.
This estimate survives exponentiation. The convolution of
$a_j=(j+1)^{-3/2}$ with itself is at most $C a_j$ by splitting
at the midpoint, so the exponential series is bounded termwise
using $a^{*m}_j\le C^{m-1}a_j$ for $m\ge1$.
For $b>0$ prepend a fixed number of positive increments with sum
greater than $b$. Their probability and weight cost a fixed factor.
This proves (1).

## Short terminal interval and bounded carry

For a given $k$, take $t$ least with
$2\lceil\alpha t\rceil-t=k$. Such a time exists since the expression
starts at zero, has increments $\pm1$ and tends to infinity. Then
$t=k/\delta+O(1)$. Put $r=\lceil\alpha t\rceil$ and require
$$
 E=\{o_t=r,\ S_i>0\text{ for }1\le i\le t\}.
$$
Every word with $r$ ones has a cyclic shift with strictly positive
prefixes, by cutting after the minimum of $S_i$ for $0\le i<t$.
Conditional on the count, rotations preserve the uniform law.
Stirling's formula therefore gives $\Pr(E)\gg t^{-3/2}$.

On $E$ write $j$ for the first hit of $k$ by $2o_i-i$.
We restrict to $t-j\le L$ for an absolute constant $L$.
Indeed, a hit at $j=t-m$ forces
$S_j=S_t+\delta m/2<1+\delta m/2$ and the last $m$ bits
have equal counts. The latter has probability at most
$\gamma^m$, $\gamma=2\sqrt{\alpha(1-\alpha)}<1$.
By independence and (1), for any $\lambda>0$,
$$
 \Pr(E,\ j=t-m)\ll_\lambda
 (1+t-m)^{-3/2}(\gamma e^{\lambda\delta/2})^m .
$$
Take $\lambda$ small enough that the base is below one. Since
$(1+t)/(1+t-m)\le 1+m$, summing over $m>L$ discards at
most a quarter of $\Pr(E)$ for a sufficiently large fixed $L$.

Also
$$
 \mathbb E\left[\mathbf 1_E\sum_{i=0}^{t-1}3^{-S_i}\right]
 \ll t^{-3/2}. \tag{2}
$$
For each split at $i$, reverse the last $t-i$ increments and
negate them, getting a walk $Z_h=S_{t-h}-S_t$ independent of
the first $i$ bits. On $E$ this walk stays above $-1$ and
$Z_{t-i}=S_i-S_t\le S_i$. Bound
$3^{-S_i}\le 3^{-S_i/2}3^{-Z_{t-i}/2}$ and apply (1) on each
side with $\lambda=(\log 3)/2$. The convolution bound proves (2).
Thus an absolute bound $C$ on the sum in (2) discards at most
another quarter of $\Pr(E)$.

## Transfer to least sources

The retained words have probability $\gg t^{-3/2}$. All have
the same $r$, so switching back to fair bits multiplies their
probability by
$$
 \frac{2^{-t}}{\alpha^r(1-\alpha)^{t-r}}\asymp\rho^t.
$$
This fair probability is their exact natural density among $n$.
Indeed each parity word prescribes one residue of $9n-1$ modulo
$2^t$, hence one residue of $n$. All positive lifts follow the
word without reaching 1, since $3^{o_i}/2^i>1$ at every
nonempty prefix.

Fix the physical output $y=9P^k(n)-1$ and the time $j$. If
$p_1<\cdots<p_h$ are the odd input positions before $j$,
numbered from zero, then $h=(j+k)/2$ and
$$
 9n-1=\frac{2^j y}{3^h}-\sum_{a=1}^h\frac{2^{p_a}}{3^a}.
$$
The sum is $\tfrac13\sum_a 3^{-S_{p_a}}\le C/3$.
Thus at most $1+C/27$ integers $n$ occur per $(j,y)$. There
are at most $L+1$ times. Among retained starts up to $X$,
the number of different outputs is at least their count divided
by $(L+1)(1+C/27)$. Each has a distinct least source at most $X$.
Passing to densities and using $\rho^t\asymp\eta^k$ proves the claim.

## A related stronger avoidance property

The [rStation manuscript 178/v1, Theorem 1](https://rstation.ai/problems/collatz/papers/178/v1)
states that starts $x$ avoiding a meeting with **any** smaller
positive source at **any** visitor time through shortcut time $t$
have natural density $\asymp\rho^t(t+1)^{-3/2}$. This statement
would also imply the lower bound. For fixed $t\ge2$ and all
sufficiently large such $x$, the first two bits must be $11$
and $o_t>\alpha t$, since otherwise a drop would occur by $t$
(the finitely many word offsets are fixed). Write $x=4n-1$,
so $T^2x=9n-1$. For $t=\lceil(k+2)/\delta\rceil$ the section path
then reaches record $k$ by step $t-2$. A smaller competing $m$
would make $4m-1$ a smaller visitor to that same state. This
gives $n\in K_k$. The direct proof above needs no external
inverse-tree estimate and does not establish that stronger avoidance
statement. This is a written proof, separate from the Lean theorems.
