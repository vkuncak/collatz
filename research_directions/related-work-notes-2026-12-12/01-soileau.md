# 1. Soileau's Collatz averages and a test at one angle

Kerry M. Soileau, [*A Necessary Condition on the Collatz Conjecture*](https://arxiv.org/abs/2310.06090v2),
revised 16 August 2025. Equation numbers refer to
[arXiv v2](https://arxiv.org/pdf/2310.06090v2).

**Assessment.** The Cesàro limit in Theorem 5.2, equation (5.8), is
correct once the constant term is treated consistently. Under the
Collatz conjecture the convergence is even uniform in the angle. Going
in the other direction, one real parameter and one angle suffice.
For example, at $c=1/2$ the assertion $\limsup_N M_N(\pi)=4/3$ is
equivalent to the conjecture. We give the converse and a quantitative
version below as deductions for this project, without a priority claim.

## What is being averaged?

Use the ordinary map $C(m)=m/2$ for even $m$ and $C(m)=3m+1$ for odd
$m$. Include $C(0)=0$. Write $z=e^{i\theta}$. On absolutely summable
Fourier coefficients define

$$
L\left(\sum_{m\ge0}a_m z^m\right)=\sum_{m\ge0}a_m z^{C(m)}.
$$

Thus each step moves the coefficient at $m$ to $C(m)$, adding
coefficients that meet. For instance, both $1$ and $8$ go to $4$.
The triangle inequality shows that this operation has norm at most one
on $\ell^1$. For $|c|<1$ put

$$
f_0(\theta)=\frac1{1-cz},\qquad f_j=L^j f_0,\qquad
M_N(\theta)=\frac1N\sum_{j=1}^N f_j(\theta)
=1+\sum_{m\ge1}c^m\frac1N\sum_{j=1}^N z^{C^j(m)}.
$$

For $m=3$ the exponents in the inner sum begin
$10,5,16,8,4,2,1,4,2,1,\ldots$. The first six terms contribute at
most $6/N$ in absolute value to the average. Each complete block
$1,4,2$ has mean

$$
P(\theta)=\frac{z+z^2+z^4}{3}.
$$

If every positive start reaches 1, this argument applies separately
to each $m$. In the coefficient norm, replacing one monomial by $P$
costs at most two. After removing the initial segment and complete
blocks there are at most two terms left. Thus each inner average
tends to $P$ in $\ell^1$, and $2|c|^m$ dominates its weighted error.
Summing gives (5.8),

$$
M_N(\theta)\longrightarrow F_c(\theta)
=1+\frac{c}{1-c}P(\theta).
$$

The coefficient norm bounds the supremum over all $\theta$.
The same proof works uniformly for $|c|\le r$ for any fixed $r<1$.

Averaging matters even for $m=1$. Take $c=1/4$ and $\theta=\pi$.
The term from $1$ in $f_j(\pi)$ repeats $1/4,1/4,-1/4$.
All starts $m\ge2$ together contribute at most $1/12$ in absolute
value. The resulting intervals around $1+1/4$ and $1-1/4$ are
disjoint, so the raw iterates fail to converge unconditionally.

## Reading the formulas in v2

* Equations (2.1)–(2.2) start at frequency 1. The geometric series
  on p. 3 includes frequency 0. The rational expressions in
  (2.5)–(2.6) vanish at $c=0$ and give the positive-frequency part.
  For instance the full first iterate is
  $1+c^2z/(1-c^2z)+cz^4/(1-c^2z^6)$, by summing separately over
  positive even and odd starts. With the stated $f_0$ in §5, add
  the constant 1 in (5.2) and (5.5). The series in (5.9) then
  represents $M_N-1$, whose limit is computed in (5.12). Equation
  (5.13) still lacks the constant present in (5.8). Starting with
  $cz/(1-cz)$ removes the 1 everywhere, including the limit.
* Lemma 3.1 orders complex partial sums by minimum and maximum and
  overlooks the possible empty remainder. Bound the absolute value
  of any remainder by the sum of absolute values over a period.
* In Lemma 4.1 the finite sum estimate drops the factors $|z|^j$.
  The stated disk $|z|<1/\rho$ can include $|z|\ge1$ when $\rho<1$.
  For a fixed $z$ in that disk, the tail is bounded uniformly in
  $n$ by $K\sum_{j>J}(\rho|z|)^j$. Each of the finitely many terms
  through $J$ tends to zero with its factor $z^j$ included.

## Earlier operator formulations

The closest comparison is John Leventides and Costas Poulios,
[*Koopman Operators and the 3x+1-Dynamical System*](https://doi.org/10.1137/20M1348182),
[§6 of arXiv v1](https://arxiv.org/pdf/2010.12987v1#page=14).
They use the shortcut map $T$ on positive integers, combining
each odd step with the halving immediately after it. Consequently
the cycle $1,4,2$ becomes $1,2$. Lemma 6.1 assumes
no divergent trajectories and gives the $\ell^1$ limit for arbitrary
summable initial coefficients. Each cycle receives the total weight
of its basin, spread equally over its points. Corollary 6.4,
(1) $\Leftrightarrow$ (2), gives the Collatz equivalence for the
target $(e_1+e_2)/2$ times the total mass. Here $e_j$ denotes a unit
mass at $j$. The ordinary map gives equal weights on $1,4,2$ and our
choice of $f_0$ adds a separate fixed mass at zero.

A useful observation just before their Lemma 6.1 explains why the
norm matters. On a trajectory without repetitions the time average
from a unit mass assigns weight $1/N$ to each of $N$ distinct
points. It converges to zero at every individual coordinate and
retains norm one. Such an orbit would therefore prevent convergence
in $\ell^1$. This also explains why merely proving existence of
coordinatewise limits would leave the escape question open.

For the power series operation $z^m\mapsto z^{T(m)}$ see also
[M. C. Siegel, p. 8, operator $P_3$](https://arxiv.org/pdf/1909.09733v3#page=8)
and [Mikhail Neklyudov, §1](https://arxiv.org/pdf/2106.11859v9#page=1).
The order of operations matters. Moving the coefficient at $m$ to
$T(m)$ gives the sum over preimages at each destination. Composing
the coefficient sequence with $T$ gives $a_{T(m)}$ at $m$.

## The converse from one Fourier coefficient

Fix real $0<c<1$. Let $B$ be the set of positive starts that never
reach 1. The coefficient of $z$ measures visits to 1. Their limiting
frequency is $1/3$ for $m\notin B$ and zero for $m\in B$. Dominating
by $c^m$ gives unconditionally

$$
\lim_{N\to\infty}\widehat M_N(1)=\frac13\sum_{m\notin B,\ m\ge1}c^m.
$$

Equality with $\widehat F_c(1)$ forces $B$ empty by positivity.
Even pointwise convergence to $F_c$ at almost every angle would give this
equality by dominated convergence in the Fourier integral, since
$|M_N|\le1/(1-c)$.

## The converse from the single value at $\pi$

At this angle the observable is $+1$ on evens and $-1$ on odds.
The cycle average is $1/3$. An orbit avoiding 1 needs enough odd
steps to compensate for repeated halvings. Every odd input before
the first 1 is at least 3, so its growth factor is at most $10/3$.
This forces a strict gap from the cycle average over long prefixes.

More precisely, write $x_j=C^j(m)$ and let $h_m$ count the terms
before the first 1 among $x_1,x_2,\ldots$, with $h_m=\infty$ if
there is none. Thus $h_1=2$ and $h_3=6$. Write $s=\min(N,h_m)$ and
let $a$ count odd inputs among $x_1,\ldots,x_s$. Then

$$
1\le x_{s+1}\le x_1(10/3)^a2^{-(s-a)}
=x_1(20/3)^a2^{-s}.
$$

Set $\gamma=\log_2(20/3)$ and $\delta=2/\gamma-2/3\approx0.06407$.
Taking logarithms gives $a\ge(s-\log_2 x_1)/\gamma$. Since
$20/3<8$, we have $1/\gamma>1/3$, the cycle's fraction of odd
inputs. Each additional odd input lowers the sum of signs by two.
This bounds the deficit from the cycle average by

$$
\delta s-\frac{2\log_2 x_1}{\gamma}
\le\sum_{j=1}^s\left(\frac13-(-1)^{x_j}\right)
=2a-\frac{2s}{3}\le\frac{4s}{3}.
$$

For $m=3$ and $N\ge6$, the prefix contains only one odd input,
so its deficit is $-2$. The logarithmic correction allows for
these initially even stretches. Any remaining terms after the
prefix begin at 1. Their deficits repeat
$4/3,-2/3,-2/3$, so every partial sum lies in $[0,4/3]$. Put

$$
W_N=\sum_{m\ge1}c^m\min(N,h_m),\qquad
A_c=\frac2\gamma\sum_{m\ge1}c^m\log_2 C(m).
$$

Here $A_c$ is finite since $C(m)\le4m$. Summing the bounds gives

$$
\delta W_N-A_c
\le N\left(1+\frac{c}{3(1-c)}-M_N(\pi)\right)
\le\frac43\left(W_N+\frac{c}{1-c}\right).
$$

Now $W_N/N\to\sum_{m\in B}c^m$ by domination. Consequently

$$
\limsup_N M_N(\pi)\le F_c(\pi)-\delta\sum_{m\in B}c^m.
$$

Thus reaching the target even along a subsequence forces every
positive start to reach 1. The forward implication proved above gives
the claimed equivalence. In particular, a single counterexample
$m$ would lower the upper limit by at least $\delta c^m$. This
positive quantity can be extremely small. Numerical agreement at a
fixed precision therefore gives limited information about large
starting values.

Finally, the absolute error at $\pi$ is $O_c(1/N)$ exactly when
$\sum_{m\ge1}c^m h_m<\infty$. Indeed, the two bounds characterize
boundedness of $W_N$, and monotone convergence identifies its limit.
The same criterion holds for uniform error in $\theta$. Necessity
follows at $\pi$, and the block argument bounds the uniform error by
$\sum_{m\ge1} c^m(2h_m+4)/N$ when this sum is finite. This rate
requires control of the weighted hitting times beyond the individual
convergence argument.
