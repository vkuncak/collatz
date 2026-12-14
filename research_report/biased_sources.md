# What can a prefix predict about the starting number?

[The power limit](power_limit.md) · [Guide](../guide/fall_clock.md#why-the-least-start-matters) ·
[Lean modules and checks](../lean-mathlib/README.md#biased-parity-words)

Consider the parity word of a shortcut trajectory. A word of
length $i$ specifies one least nonnegative start $X$ below
$2^i$. The endpoint $Y$ from this start is less than $3^h$,
where $h$ is the number of rises. We ask about the **real
fractions**
$$
 S=X/2^i,\qquad R=Y/3^h.
$$
An arbitrary initial word fixes arbitrarily many **low** bits
of $X$. How much does that tell us about the high bits?

## Uniformity with an arbitrary prefix

Choose each fresh letter independently with fixed rise probability
$0<q<1$. Let $u$ have $n$ fresh letters. For either $F=S$ or
$F=R$,
$$
 \sup_{w,\,0\le a\le1} |\Pr(F(wu)<a)-a|\ \longrightarrow\ 0.
$$
There is **no length restriction** on the prescribed word $w$.
The fractions use the full length and rise count of $wu$.
For example, even prescribing a million initial consecutive
rises leaves this same convergence guarantee. No claim of
uniform individual residue probabilities is involved. For a
fair coin and no prefix the source probability at each integer
is exactly $2^{-n}$. For $q=9/10$ the probability of the top
integer $2^n-1$ is $(9/10)^n$.

The Lean statements use $z=q/(1-q)$ as the relative weight
of a rise. See [`source_uniform`](../lean-mathlib/CollatzAnalysis/SourceUniform.lean)
and [`endpoint_uniform`](../lean-mathlib/CollatzAnalysis/EndpointUniform.lean)
in the namespace `CollatzAnalysis.Mixing`. They need just $z>0$.

## Choosing the cutoff after seeing the first letters

Split the fresh letters into a revealed word $u$ of length $n$
and a hidden word $v$ of length $\ell$. For each $u$ choose a
cutoff $a(u)\in[0,1]$. Define
$$
 E=\mathbb E_u\left|\Pr_v\{S(wuv)<a(u)\}-a(u)\right|.
$$
In particular errors at different prefixes cannot cancel.
Put
$$
 \ell=r+m+3,\quad M=2^\ell,\quad K=2^r,\quad
 D=M/K,\quad P=M/4,\quad b=\max(q,1-q).
$$
For all $r,m,n\ge0$ the following estimate holds
([`predict_binary`](../lean-mathlib/CollatzAnalysis/PredictSource.lean)).
$$
 \boxed{E\le \frac2K+K\left(2b^{\ell/2}
       +\frac{P}{\sqrt{(n+1)q(1-q)}}\right).}
$$

Given an error tolerance, first take $r$ large. For every
sufficiently long hidden suffix, take the revealed part
sufficiently long depending on that suffix length. This
gives the claim uniformly over all $w,a$
([`prediction_uniform`](../lean-mathlib/CollatzAnalysis/SourceUniform.lean)).
For the first theorem fix a sufficient hidden length, use a
constant cutoff and integrate over the revealed letters as
well. This works for every sufficiently large total length.

## Why the estimates hold

Write $H=h(wu)$. The [digit identity](../lean/Collatz/SourceDigits.lean)
says that $S(wuv)=(j+S(wu))/M$ where the integer $j$ is given by
$$
 j\equiv A X(v)+B\pmod M,\qquad A=3^{-H},\qquad B=-A Y(wu).
$$
The dependence between $A$ and $B$ rules out just treating
the translation as uniform. We use a separate uniform
translation to obtain a deterministic inequality for **every**
actual translation.

### Two independent hits after averaging

Let $I_D$ be the indicator of the residues $0,\ldots,D-1$ and
$\rho=D/M$. Put
$$
 C_a(s)=\mathbb E_v I_D(s+a X(v)),\qquad
 R_a=\operatorname{avg}_s|C_a(s)-\rho|.
$$
All auxiliary averages over $a,s$ below are over the entire
ring of $M$ residues. Each $C_a$ has mean $\rho$ in $s$.

Suppose $x\not\equiv y\bmod D$. Then
$\gcd(x-y,M)\mid D$ since both moduli are powers of two.
The average over $a$ of $I_D(s+a(x-y))$ is $\rho$ for
**every** $s$. Indeed the difference between its values at
$s+1$ and $s$ is the difference of the probabilities of
landing at $0$ and $D$ at the next position. Translating $a$
by a solution of $j(x-y)=D\bmod M$ equates the two probabilities.
The mean over $s$ determines the common value. Translating
$s$ by $-ay$ now gives
$$
 \operatorname{avg}_{a,s} I_D(s+ax) I_D(s+ay)=\rho^2 .
$$
For an exceptional pair in the same class modulo $D$, bound
the product by one indicator. At most $K$ possible sources
in that class have to be considered, each of probability at
most $b^\ell$ by injectivity. On expanding the square using
two independent suffixes this gives
$$
 \operatorname{avg}_a R_a^2
 \le\operatorname{avg}_{a,s}(C_a(s)-\rho)^2
 \le \rho K b^\ell=b^\ell .
$$
See [`spread`](../lean-mathlib/CollatzAnalysis/CircleAverages.lean),
[`pair_exact` and `deviation_bound`](../lean-mathlib/CollatzAnalysis/CirclePairs.lean).

### Removing the auxiliary translation

For $0\le k\le M$ and any $B$,
$$
 |\Pr_v(aX(v)+B\bmod M<k)-k/M|\le D/M+(M/D) R_a.
$$
To prove the upper bound, if $B+x$ lies in the first $k$
residues and $s+x$ in the first $D$, then $B+D-s$ lies in
the first $k+D$ (or the entire circle when $k+D>M$).
Average over $s$ and then $x=aX(v)$. The left product
averages to $\rho$ times the probability of interest. The
right product averages to at most $\rho(k+D)/M+R_a$, by
substituting $\rho$ for $C_a(s)$. Divide by $\rho$. Apply
the upper bound to the complementary interval for the lower
bound. Bracketing a real cutoff between consecutive grid
edges costs at most another $1/M$. See
[`smooth`](../lean-mathlib/CollatzAnalysis/CircleSmooth.lean) and
[`real_window`](../lean-mathlib/CollatzAnalysis/SourceWindow.lean).

### Sampling the multipliers by counting rises

[The order of 3](../lean-mathlib/CollatzAnalysis/OddMultiplier.lean)
modulo $M$ is exactly $P$. Over those $P$ powers, the average
of $R_a$ is at most $2b^{\ell/2}$ by Cauchy–Schwarz and the
second moment above.

How close is the average at the actual random exponent?
For any $P$-periodic $g$ with $|g|\le1$, put
$A_n(j)=\mathbb E g(j+h(u))$. Then
$$
 A_{n+1}(j)=(1-q)A_n(j)+qA_n(j+1).
$$
The mean $\bar g$ around the circle is unchanged. The sum
of squares decreases in one step by
$$
 q(1-q)\sum_{j<P}(A_n(j+1)-A_n(j))^2.
$$
By telescoping along at most one turn and Cauchy–Schwarz,
the squared difference of any two entries at step $i$ is
at most $P$ times the sum of squared differences between
neighbors at step $i$. The same bound applies to
$(A_n(j)-\bar g)^2$ for all $n\ge i$, since later entries
and the mean are convex combinations. Sum this inequality
over $0\le i\le n$. The total energy available is at most
$P$. Hence
$$
 |A_n(j)-\bar g|\le P/\sqrt{(n+1)q(1-q)}
$$
for **every** $j$. Use $g(H)=R_{3^{-H}}$ and start at
$j=h(w)$. Now $1/M+D/M\le2/K$ gives the boxed bound.
See [`energy_drop`](../lean-mathlib/CollatzAnalysis/RiseMixing.lean)
and [`walk_bound`](../lean-mathlib/CollatzAnalysis/RiseRate.lean).

### Passing from a source to its endpoint

The [shift estimate](../lean/Collatz/PrefixOrder.lean) gives
$0\le R(wu)-S(wu)\le 2^{-h(wu)}\le 2^{-h(u)}$.
The last expression has expectation $(1-q/2)^n$.
For fixed $\delta>0$, replacing the cutoff $a$ for $R$ by
$a-\delta$ for $S$ costs at most $(1-q/2)^n/\delta$ in the
lower estimate. For the upper estimate use $R\ge S$. Take
$n$ large and then $\delta$ small. This proves endpoint
uniformity with the same freedom to prescribe the prefix.

## A shrinking interval [NoLean]

The finite bound gives more than a qualitative limit.
Put $a=-\log_2 b$ and $\eta=a/(4(2+a))>0$. For total fresh
length $t$, choose
$$
 \ell=\left\lfloor\frac{\log_2 t}{2+a}\right\rfloor,\qquad
 r=\lfloor a\ell/4\rfloor,\quad n=t-\ell .
$$
Eventually $\ell\ge r+3$. All three error terms are
$O_q(t^{-\eta})$. Indeed $K$ is comparable to $t^\eta$,
$b^{\ell/2}$ to $t^{-2\eta}$ and $P/\sqrt{n+1}$ to
$t^{-2\eta}$. Thus even at a cutoff $t^{-\lambda}$ for
$0<\lambda<\eta$, the error is little-oh of the expected
probability. The same holds for the endpoint by taking
$\delta=t^{-\eta}$ above. The explicit estimate has a Lean
proof. This choice of parameters and its consequences are
written.

For an arbitrary fixed bias, the result permits a logarithmic
number of extra steps past the binary length in a **word
count with weights**. The distinct-value problem also involves
a moving cutoff imposed by competing words. To use this scale
there, one needs control of how late a competitor can first
change that cutoff.

## What we reuse

The probability calculation is related to [Dietzfelbinger's
multiply-shift method](https://doi.org/10.1007/3-540-60922-9_46).
See [Thorup, §3.3, Theorem 3.5](https://arxiv.org/abs/1504.06804v9)
for the independent uniform seeds and extra precision that give
strong universality. We use the same divisibility idea with
equal input and working precision. We allow exceptional pairs
and bound their total probability. Neither seed in the actual
Collatz application is sampled as in that theorem.

Our earlier [shared-prefix count](../research_directions/word-growth-2026-12-13/HASH.md)
removes an auxiliary translation using a common residue
condition and counts successful **lengths** for an arbitrary
set of suffixes. Here sliding the windows removes the translation
for any input law with a small largest atom. The actual
multiplier comes from fresh letters within one length. The
[Fourier proof](power_limit.md#the-source-fills-its-interval)
also gives the joint normal limit. That joint conclusion remains
outside the Lean proof.
