# The power sum of new heights at one time

[Guide](../guide/discovery_mean.md) ·
[Chapter 22](../lean/book/Chapter22.html) ·
[Whole-table question](power_limit.md) ·
[Winning heights](height_powers.md)

Fix the shortcut map $T$ including $T(0)=0$, all starts $0\le x<N$
and a deadline $n$. Write $D_s(N,n)$ for the sum of $y^s$ over
the **distinct** heights first seen at time $n$ in this table.
A height reached by several paths has one vote of weight $y^s$.
All results in the next four sections have Lean proofs.

## The discovery limit

**Theorem.** For each real $s>0$, put
$$
 p_s=\frac{3^s}{1+3^s},\qquad
 \eta_s=\frac{1+3^s}{2^{s+1}},\qquad
 s_*=\log_3\frac1{\log_2 3-1}.
$$
For every fixed $c>0$ and every integer sequence $N=N(n)$ with
$N\ge c2^n$ eventually,
$$
 \frac{D_s(N,n)}{N^{s+1}\eta_s^n}\ \longrightarrow\ J_s .
$$
The constant is independent of the cutoffs. It is zero for
$0<s\le s_*$ and strictly positive for $s>s_*$.
In particular $D_2(2^n,n)/10^n\to J_2>0$. The number
$s_*$ is about $0.4881$. It solves $p_s=\log_3 2$.

Here is a formula for $J_s$. Draw $m$ independent bits with
rise probability $p_s$. On a [winning word](multiplier_order.md)
put $b_m$ equal to the best strictly earlier multiplier divided
by the winning multiplier, and put it equal to one on a losing
word. At $m=0$ use zero. Then
$$
 a_s(m)=\mathbb E_{p_s}\frac{1-b_m^{s+1}}{1+s}
       \ \downarrow\ J_s .
$$
See [DiscoveryMean](../lean-mathlib/CollatzAnalysis/DiscoveryMean.lean),
`discovery_limit`, `first_positive`, `first_zero` and `finite_anti`.

## Predicting the discoveries without duplicates

**Theorem.** Let $R=N/2^n>0$. For a word $w$ of length $n$
with $h$ rises put $H=3^h$, $Y=T^n(X)$ for its least source
$X<2^n$, $v=Y/H$ and $b=b_n(w)$. The predicted discoveries
are in bijection with pairs $(w,j)$ satisfying
$$
   0\le j<N,\qquad b\le (v+j)/R<1.
$$
The corresponding height is $Y+Hj$. Its source is $X+2^n j$.

By [the prediction criterion](corner_records.md#correcting-the-last-few-rows),
a first prediction at $n$ has a witnessing path of length $n$.
Improve the path to one winning the multiplier comparison.
It still witnesses the prediction and an earlier witness is
impossible. The endpoint fixes this winner uniquely, including
the tie rule. Write the source as a copy of the word's least
source. On a winning word the earlier profile is the same on
all copies. If its value in units of $2^{-n}$ is $B$, then
$NB\le2^n(Y+Hj)<NH$ is exactly the displayed condition. The
upper inequality also puts the source below $N$. For a losing
word the interval is empty. See [DueCopies](../lean/Collatz/DueCopies.lean)
and [CopyGrid](../lean-mathlib/CollatzAnalysis/CopyGrid.lean).

Since $Y+Hj=RH(v+j)/R$ and $\sum_w H^s=(1+3^s)^n$, the
predicted sum divided by $R^{s+1}(1+3^s)^n=N^{s+1}\eta_s^n$
is precisely the expectation under $p_s$ of
$$
 G_{N,R,s}(b,v)=\frac1R\sum_{0\le j<N}
  \mathbf1_{\{b\le(v+j)/R<1\}}\left(\frac{v+j}{R}\right)^s .
$$
The [boundary estimate](corner_records.md#a-power-sum-pays-little-for-these-rows)
bounds the error in replacing the true normalized sum by this
expectation by $\lfloor n/3\rfloor(n+1)p_s^n/R$.

## One uncertain point at each cut

**Lemma.** Let $0<R\le N$ and let $V$ be a finite random
variable in $[0,1)$ with $\lvert\Pr(V<u)-u\rvert\le\epsilon$
for all $0\le u\le1$. For any $0\le b\le1$ and any $s>0$,
$$
 \left|\mathbb E\,G_{N,R,s}(b,V)-
        \frac{1-b^{s+1}}{1+s}\right|\le\frac{2\epsilon}{R}.
$$
This includes small spans, unbounded spans and mass exactly
on either cutoff. The lower cutoff is inclusive.

For $0\le t\le N$ the number of $V+j<t$ is
$\lfloor t\rfloor+\mathbf1_{\{V<t-\lfloor t\rfloor\}}$.
Its mean differs from $t$ by at most $\epsilon$. At level
$0<r\le1$ subtract the count below $R\max(b,r^{1/s})$
from the count below $R$. Integrate in $r$ and divide by $R$.
The deterministic integral is
$\int_0^1(1-\max(b,r^{1/s}))\,dr=(1-b^{s+1})/(1+s)$.
See [GridCount](../lean-mathlib/CollatzAnalysis/GridCount.lean),
[CutCurve](../lean-mathlib/CollatzAnalysis/CutCurve.lean) and
[GridPowers](../lean-mathlib/CollatzAnalysis/GridPowers.lean).

## Two errors with different origins

**Theorem.** Write $n=m+k$. Let $F_m$ be the limiting
probability that the earlier ratio has not changed after
$m$, as in the [ratio law](ratio_law.md). Let $\epsilon_k$
bound the endpoint discrepancy in the preceding lemma
after $k$ fresh letters, **uniformly in the prefix**.
Then
$$
 \left|\mathbb E_{p_s} G_{N,R,s}(b_n,v)-J_s\right|
 \le (2+1/R)(1-F_m)+2\epsilon_k/R .
$$
Also $0\le a_s(m)-J_s\le1-F_m$. For $s>s_*$ this last
error is at most $C_s r_s^{m+1}$ for some $C_s>0$ and
$0<r_s<1$.

Replace $b_n$ by $b_m$. The cost in mean is at most
$(1+1/R)(1-F_m)$ since the grid is bounded by $1+1/R$.
Condition on the prefix and use the lemma to replace the
grid by its integral. This costs at most $2\epsilon_k/R$
even when $R$ varies with $n$. Replacing $a_s(m)$ by $J_s$
costs at most $1-F_m$. First fix $m$ large, then take $k$
large by [endpoint uniformity](biased_sources.md). Finally
use the vanishing boundary error. The sign of $J_s$ follows
from the [limiting ratio distribution](ratio_law.md).
The exponential estimate concerns the finite **integral**
averages. The table estimate still depends on mixing.
See [MovingGrid](../lean-mathlib/CollatzAnalysis/MovingGrid.lean),
`moving_error`, `grid_uniform` and `first_rate` in
[DiscoveryMean](../lean-mathlib/CollatzAnalysis/DiscoveryMean.lean).

## Why the distinction matters

[Kontorovich and Lagarias](https://arxiv.org/abs/0910.1944)
describe multiplier models. [Tao](https://arxiv.org/abs/1909.03562)
uses random parity information in a different mixing problem.
Here the bias comes from an exact change of weights in a finite
table. The [earlier written proof](power_limit.md) treated
the last column as part of an argument for the whole table
with $s>1$. We obtain the layer limit separately for every
$s>0$, its precise positivity threshold and decreasing finite
approximations. The whole-table question adds a second transition
at $s=1$, where $\eta_s=1$.

This measures discovery across many inputs. It cannot exclude
one exceptional orbit. In fact the [record theorem](corner_records.md)
exhibits a specific obstruction to identifying records from the
same approximation. Neither a convergence proof nor a bound on
cycle length follows from averaging.
