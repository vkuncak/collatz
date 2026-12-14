# Winning at the critical bias

**Question.** Competing against the empty path already requires
a nonnegative log multiplier at every time. Does comparison
with all the other starts change the order of the survival
probability at zero mean?

## The table

Use the shortcut $T$ and exactly $n$ steps from $0\le x<2^n$.
Each parity word occurs once. Compare with arrivals at the
same endpoint from **all** nonnegative starts in at most $n$
steps. Prefer the larger multiplier, then the smaller start.
Write $L_n$ for a winning word (`Multiplier.Live`) and $B_n$
for the ballot condition below. Losing persists on extension.
The [word test](multiplier_order.md) is independent of the
binary lift. [At four steps](../lean/Collatz/WinningRows.lean)
the winning starts grouped by rise count $0,\ldots,4$ are
$\varnothing,\varnothing,\varnothing,\{7,11\},\{15\}$.
This gives $W_4(p)=2p^3(1-p)+p^4$.

With independent rises of probability $p$, write $W_n(p)=\Pr_p(L_n)$.
Lean uses the odds $z=p/(1-p)$ in `Survival.wins`. Set
$$
 \kappa=\log_2 3,\qquad \alpha=1/\kappa,\qquad v=\kappa-1.
$$
After $h$ rises in $n$ steps the log multiplier in bits is
$S_n=\kappa h-n$, denoted $D$ in [the packing proof](surviving_words.md).
The ballot condition $B_n$ says $S_i\ge0$ for all $0\le i\le n$.
Every winner satisfies it by comparison with the empty path.
Throughout this note unless specified otherwise $p=\alpha$.
The increment $X$ takes values $v,-1$ with mean zero and
variance $v$.

## Two bounds at every positive time

**Theorem (Lean).** At $p=\alpha$ define
$$
 H_n=\mathbb E[(1+S_n)\mathbf1_{L_n}],\qquad
 \Lambda=\inf_{n\ge0} H_n.
$$
Then $H_n\downarrow\Lambda>0$. For $b=1+4(1+z)$ and
every $n\ge1$ we have
$$
 \frac{\Lambda^2}{2+2b}
 \ \le\ \sqrt n\,W_n(\alpha)\ \le\ b.
$$
See [CriticalOrder](../lean-mathlib/CollatzAnalysis/CriticalOrder.lean),
`critical_lower`, `critical_upper` and `critical_order`. This
gives the order at the point left between the exponential
bound below the [threshold](surviving_words.md) and the
[positive limit with exponentially small error](late_rivals.md)
above it. In particular the mean score of a winning word,
$H_n/W_n-1$, is of order $\sqrt n$. These are statements
about weighting whole tables by parity. Uniform sampling of
the starting rows has $p=1/2$.

For the upper bound take $r=1/\sqrt n$ and let
$\lambda(r)=\mathbb E e^{-rX}$. From
$e^r\ge(1+r/2)^2$ and $e^{-rv}\ge1-rv$ we have
$\lambda(r)\ge1+r^2/(4(1+z))$. Hence
$\lambda(r)^n-1\ge1/(4(1+z))$. The
[potential bound](../lean-mathlib/CollatzAnalysis/CriticalDrift.lean)
gives
$$
 (\lambda^n-1)W_n \le \lambda^n(1-e^{-r}).
$$
It uses only the ballot restriction and $W_j\ge W_n$ for
$j\le n$. See [CriticalUpper](../lean-mathlib/CollatzAnalysis/CriticalUpper.lean).

## Squaring the score

A winning parent has $1+S_n\ge1$. Both children have
nonnegative credit $1+S_{n+1}$ even before the test, and
the expected credit equals the parent's. Thus rejection
can only decrease $H_n$ ([CriticalScore](../lean-mathlib/CollatzAnalysis/CriticalScore.lean)).
Before rejection the conditional second moment of that
credit increases by $v$. Consequently
$$
 \Lambda^2\le H_n^2 \le W_n\mathbb E[(1+S_n)^2\mathbf1_{L_n}]
 \le W_n\left(1+v\sum_{i<n} W_i\right).
$$
The middle inequality is Cauchy–Schwarz. The sum in
parentheses is at most $(2+2b)\sqrt n$ by the upper
bound and $1/\sqrt i\le2(\sqrt i-\sqrt{i-1})$ for $i\ge1$.
See [CriticalVariance](../lean-mathlib/CollatzAnalysis/CriticalVariance.lean)
and `sqrt_sum` (namespace `CollatzAnalysis.Survival`).

## Time spent near zero

It remains to prove $\Lambda>0$. Choose $0<s<\log 2$
small enough that $\beta=2(1-\alpha)e^s<1$. Strict
convexity gives $\lambda(s)>1$. Define
$$
 u_j=\mathbb E[e^{-s(1+S_j)}\mathbf1_{B_j}],\qquad
 V_j=\Pr(B_j)-u_j .
$$
At a ballot parent the expected value of
$1-e^{-s(1+S)}$ on its two children drops by
$(\lambda(s)-1)e^{-s(1+S_j)}$. Discarding nonballot children
only helps since the last step can subtract at most one.
Therefore
$$
 (\lambda(s)-1)u_j\le V_j-V_{j+1},\quad
 \sum_{j\ge0}u_j\le\frac1{\lambda(s)-1},\quad
 \Pr(B_j,S_j\le g)\le e^{s(1+g)}u_j.
$$
[LowVisits](../lean-mathlib/CollatzAnalysis/LowVisits.lean)
proves the bound for every finite partial sum, which suffices.
This replaces the geometric decay in prefix length used for
positive drift.

## Keeping the affine offset bounded

Write $T^n(x)=2^{S_n}(x+A_n)$, so $A_n=C/3^h$.
A rise adds $2^{-S_j}/3$ to $A$ at time $j$. Equivalently
$A_n+2^{-S_n}=1+R_n$ where $R_n$ adds $2^{-S_j}$
on falls (`risk_exact`). This latter increasing expression
is used in Lean. At ballot parents
$$
 (1+S_j)2^{-S_j}
 \le \frac{2}{\log 2-s} e^{-s(1+S_j)}.
$$
The expected ballot credit cannot increase in one step.
Multiply it by $1+R_j$, allow the extra $2^{-S_j}$ at
either child, and sum. The resulting expectation at time
$n$ is at most $1+2/((\log 2-s)(\lambda(s)-1))$.
Meanwhile $\mathbb E[S_n\mathbf1_{B_n}]$ is nondecreasing,
since deleting negative children helps. Its value at one
step is $\alpha v>0$. For a sufficiently large fixed
integer $K$, removing words with $A_n\ge K$ therefore
leaves
$$
 D_n=\mathbb E[(1+S_n)\mathbf1_{B_n,A_n<K}]\ge c>0
 \qquad(n\ge1).
$$
See [CriticalBudget](../lean-mathlib/CollatzAnalysis/CriticalBudget.lean),
`budget_floor`. This estimate keeps the score weight when
truncating the offset.

## Comparing with every rival

Apply the [packing inequality](surviving_words.md) to the
remaining words. The chosen winner has score at least as
large, so the same count works with terminal credit.
If $m$ initial steps are discarded and $g$ extra falls
are saved, the discarded prefix is ballot with score at
most $g$. This gives
$$
 D_n\le K\sum_{g+m\le n}[2(1-\alpha)]^g
 \Pr(B_m,S_m\le g)\,H_{n-g-m}
 \le K e^s\sum_{g+m\le n}\beta^g u_m H_{n-g-m}.
$$
See [ScorePacking](../lean-mathlib/CollatzAnalysis/ScorePacking.lean)
and [PositiveReserve](../lean-mathlib/CollatzAnalysis/PositiveReserve.lean).
Both kernels on the right have finite total. Therefore
$$
 \Lambda\ \ge\
 \frac{(1-\beta)c(\lambda(s)-1)}{K e^s}>0
$$
for the chosen $K>0$. Lean uses $K+1$ in the denominator
to avoid a separate positivity check. The proof needs no
assumption on correlations between different rivals.

## Removing delays from a lower bound

**Sequence lemma (Lean).** Suppose $h_n$ decreases, $h_n,u_n\ge0$,
$\sum_{m<N}u_m\le U$ for all $N$, and $0\le\beta<1$.
If $\sum_{g+m\le n}\beta^g u_m h_{n-g-m}\ge c$ for every
sufficiently large $n$, then $Uh_i\ge (1-\beta)c$ for every
$i$. Sum through $N$. The two delays together increase the
total of $h$ by a factor at most $U/(1-\beta)$. The first
$i$ terms count for a bounded amount and each remaining term
is at most $h_i$. Divide by $N$ and pass to the limit.
[SeriesTransfer](../lean-mathlib/CollatzAnalysis/SeriesTransfer.lean)
uses only finite sums and the Archimedean property.

## Relation to earlier work

The square root scale for a centered walk staying positive is
classical. Compare [Iglehart (1974)](https://doi.org/10.1214/aop/1176996607)
on conditioned paths and [Denisov, Sakhanenko and Wachtel (2018)](https://doi.org/10.1214/17-AOP1248)
on first passage across deterministic boundaries.
Here even a path far above zero can lose to another start.
The application needs the lower bound for this stricter
history-dependent test.

For the Collatz comparison see [rStation 167](https://rstation.ai/problems/collatz/papers/167/v1)
on inverse survival, [178](https://rstation.ai/problems/collatz/papers/178/v1)
on smaller visitors at fair bits and [187](https://rstation.ai/problems/collatz/papers/187/v1)
on saved steps. These are agent-authored manuscripts.
Their ballot and offset estimates motivate the comparison.
At fair bits the final score is penalized exponentially
under the centered change of measure. Here that penalty is
absent. The fair-bit order alone gives no lower bound of
order $n^{-1/2}$ at the centered bias. The extra argument
is that the expected credit retained against all rivals stays
positive. We make no priority claim.

## The exact constant

**Theorem (Lean).** Under the same hypotheses, put
$c=\Lambda/\sqrt{\pi v/2}>0$. Then
$$
 \lim_{n\to\infty}\sqrt n\,W_n(\alpha)=c,\qquad
 \lim_{n\to\infty}\frac1{\sqrt n}\sum_{i<n}W_i(\alpha)=2c .
$$
In particular
$$
 \frac{\mathbb E[S_n\mid L_n]}{\sqrt n}
 \longrightarrow \sqrt{\pi v/2}.
$$
Indeed the unconditional contribution from winning scores is
$H_n-W_n\to\Lambda$, so the unknown factor $\Lambda$ cancels
in the ratio. All these statements are in
[CriticalConstant](../lean-mathlib/CollatzAnalysis/CriticalConstant.lean).
The proof below is independent of the two preliminary rate
estimates. Among the results above it needs the positive
reserve and convergence of the credit.

## A stopped exponential average

For $r>0$, set $f_r(x)=(1-e^{-rx})/r$,
$q=1/\lambda(r)\in(0,1)$ and
$D_n(r)=\mathbb E[f_r(1+S_n)\mathbf1_{L_n}]$.
Here $q$ discounts each step in time. It is unrelated
to the probability of a fall. Define
$$
 R_n=q^n D_n(r)+\frac{1-q}{r}\sum_{i<n}q^i W_i.
$$
**Lemma (Lean).** $0\le R_n-R_{n+1}\le H_n-H_{n+1}$.

To check this at one parent, average over its two children
**before** the winning test. With $x=1+S_n$ we have
$$
 q\,\mathbb E f_r(x+X)=f_r(x)-(1-q)/r.
$$
Thus $R_n-R_{n+1}$ consists exactly of the rejected children's
contributions, discounted by $q^{n+1}$. For those children
$x+X\ge0$ and $0\le f_r(x+X)\le x+X$. Our original
first moment bounds the whole loss.
See [DiscountScore](../lean-mathlib/CollatzAnalysis/DiscountScore.lean).

At fixed $r$, $D_n(r)\le1/r$ and hence
$$
 R_0-H_0+\Lambda\le \frac{1-q}{r}\sum_{j\ge0}q^j W_j
 \le R_n
$$
for every $n$. As $r\downarrow0$, $R_n\to H_n$ for each
fixed $n$. Now take the infimum in $n$. The middle expression
tends to $\Lambda$. This is a way to stop the exponential
martingale using only finite averages and ordinary limits.
See [DiscountSeries](../lean-mathlib/CollatzAnalysis/DiscountSeries.lean),
`running_range` and `discounted_limit`.

Since $\mathbb E X=0$ and $\mathbb E X^2=v$,
$1-q\sim vr^2/2$. Continuity and the intermediate value
theorem show that all $q$ sufficiently near one from below
are covered by arbitrarily small positive parameters.
[CriticalTilt](../lean-mathlib/CollatzAnalysis/CriticalTilt.lean)
proves
$$
 \lim_{q\uparrow1}\sqrt{1-q}\sum_{n\ge0}W_n q^n
 =\Lambda/\sqrt{v/2}.
$$

## A sequence theorem for square root growth

**Theorem (Lean).** Let $0\le u_n\le1$ and suppose that
$\sqrt{1-q}\sum u_n q^n\to A\ge0$ as $q\uparrow1$. Then
$$
 \frac1{\sqrt n}\sum_{i<n} u_i\longrightarrow
 \frac{2A}{\sqrt\pi}.
$$
If $u$ is nonincreasing then also $\sqrt n\,u_n\to A/\sqrt\pi$.
This is the square root case of Karamata's Tauberian theorem
with monotone density. See Bingham, Goldie and Teugels,
[*Regular Variation*, §1.7](https://doi.org/10.1017/CBO9780511721434).
We prove the special case without taking a Tauberian result
as a hypothesis. Here is a short proof map.

1. [SeriesSamples](../lean-mathlib/CollatzAnalysis/SeriesSamples.lean).
   Take $q=e^{-a/n}$ for a fixed $a>0$. The series divided
   by $\sqrt n$ tends to $A/\sqrt a$.
2. [GaussianPolys](../lean-mathlib/CollatzAnalysis/GaussianPolys.lean).
   Write $t_i=e^{-i/n}$. Taking $a=j+1$ for each monomial
   $t^j$ of a polynomial $P$ and using the Gaussian integral
   gives
   $$
     \frac1{\sqrt n}\sum_{i\ge0} u_i t_iP(t_i)
     \longrightarrow
     \frac A{\sqrt\pi}\int_{\mathbb R}e^{-x^2}P(e^{-x^2})\,dx.
   $$
3. [IntervalPolys](../lean-mathlib/CollatzAnalysis/IntervalPolys.lean)
   and [RootPartial](../lean-mathlib/CollatzAnalysis/RootPartial.lean).
   The cutoff $t>e^{-1}$ means $i<n$ on the left and $|x|<1$
   on the right. Replace the indicator by upper and lower
   continuous ramps whose transitions are arbitrarily close
   to $e^{-1}$. They vanish near zero. Divide each by $t$,
   extend by zero and approximate uniformly on $[0,1]$ by
   polynomials, adding or subtracting the approximation error.
   Multiplying back by $t$ leaves an integrable error on the
   Gaussian side. The length of $(-1,1)$ gives the factor two.
4. [RootDensity](../lean-mathlib/CollatzAnalysis/RootDensity.lean).
   Put $U(n)=\sum_{i<n}u_i$. For a decreasing sequence
   $U(m)-U(n)\le(m-n)u_n$ on **both** sides of $n$.
   Use $m=\lfloor an\rfloor$ with $a>0$, $a\ne1$.
   The secant multiplied by $\sqrt n$ tends to
   $2A/(\sqrt\pi(\sqrt a+1))$. Send $a$ to one from each
   side. The theorem is `CollatzAnalysis.Survival.root_tauberian`.

## How long until the first loss?

Let $\tau$ be the first index of rejection. Thus
$\Pr(\tau>n)=W_n$. An integer input can be tested up to
$n$ by counting successful times $0,\ldots,n-1$
([`waitLoss`](../lean/Collatz/WaitingRows.lean)). For instance
$15$ first loses at $6$ even though $S_6>0$.

**Theorem (Lean).** A first loss has total probability one
but infinite mean time. More precisely
$$
 \mathbb E[\tau\mathbf1_{\tau\le n}]
 =\sum_{i<n}W_i-nW_n \sim c\sqrt n,\qquad
 \mathbb E[\min(\tau,n)]\sim2c\sqrt n .
$$
To see the split, count each $i<n$ with $\tau>i$ once.
The survivors to time $n$ contribute $n$ each.
For any fixed $a\ge1$,
$$
 \Pr(\tau>\lfloor an\rfloor\mid\tau>n)
 =W_{\lfloor an\rfloor}/W_n\longrightarrow a^{-1/2}.
$$
The estimate concerns a whole range of times. It does
not give an equivalent for an individual atom $\Pr(\tau=n)$.
[LossClock](../lean-mathlib/CollatzAnalysis/LossClock.lean)
states the claims as sums and ratios of finite word masses.

## Differentiating before taking the limit

**Theorem (Lean).** For $0<p<1$ the test is fixed and only
the weights depend on $p$. A word with $h$ rises has
logarithmic derivative $h/p-(n-h)/(1-p)$. At $\alpha$
this is $S_n/(1-\alpha)$. Consequently
$$
 W'_n(\alpha)=\frac{H_n-W_n}{1-\alpha}
 \ \longrightarrow\ \frac{\Lambda}{1-\alpha}>0.
$$
See [WinningSlope](../lean-mathlib/CollatzAnalysis/WinningSlope.lean).
The result concerns the finite polynomials. It does not
justify interchanging the derivative with the infinite-time
limit.
