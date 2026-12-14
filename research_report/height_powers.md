# A threshold for powers of winning heights

[Guide](../guide/height_powers.md) ·
[Chapter 20](../lean/book/Chapter20.html) ·
[Finite calculation](../lean/Collatz/PowerRows.lean)

Fix the shortcut map $T$ and use exactly $n$ steps from the
starts $0\le x<2^n$. Write $Y=T^n(x)$. A row wins when no
arrival by its deadline, from any nonnegative start, has a
larger multiplier or the same multiplier from a smaller start.
See [the word test](multiplier_order.md).
Let $D_n$ be the set of **distinct heights of winners**.
Injectivity on the winning rows follows from comparing two
such rows with one another.

## One column

For $s>0$ define
$$
 F_s(n)=\sum_{0\le x<2^n} T^n(x)^s,\qquad
 G_s(n)=\sum_{y\in D_n}y^s,\qquad R_s(n)=G_s(n)/F_s(n).
$$
The denominator counts a repeated height once per row.
In particular this question is different from
[adding every distinct height through a deadline](power_limit.md).
At four steps $D_4=\{13,20,80\}$. The direct integer
calculation gives $3/16$ of the count, $113/187$ of the
height and $6969/8097$ of the squares. Counting uses weight
one for every row, including the row from zero.
See `Multiplier.powers_four`.

Write $z_s=3^s$ and $p_s=z_s/(1+z_s)$. Use $W_n(p)$ for
the winning probability of a word with independent rises of
probability $p$, and $\sigma(p)=\lim_n W_n(p)$.
With $h$ rises put $U=x/2^n$ and $V=Y/3^h$.
These are both in $[0,1)$ for the indicated starting range.
The exact identity
$$
 \frac{Y^s}{(1+3^s)^n}=p_s^h(1-p_s)^{n-h}V^s
$$
turns the two normalized sums into the mean of $V^s$
and the mean of $V^s\mathbf1_{\rm win}$ respectively.
[ColumnPowers](../lean-mathlib/CollatzAnalysis/ColumnPowers.lean)
proves this for the actual sums over integers, using
`winning_injective` from [LiveHeights](../lean-mathlib/CollatzAnalysis/LiveHeights.lean).

## A change of regime

**Theorem (Lean).** Put $\kappa=\log_2 3$, $v=\kappa-1$ and
$$
 s_*=\log_3(1/v)\simeq0.48807713.
$$
For each fixed real $s>0$,
$$
 \frac{F_s(n)}{(1+3^s)^n}\longrightarrow\frac1{1+s},
 \qquad R_s(n)\longrightarrow\sigma(p_s).
$$
More precisely,

* if $0<s<s_*$ then $R_s(n)\le 2(1+s)b^n$ eventually
  for some $0<b<1$,
* if $s=s_*$ then $\sqrt n\,R_s(n)\to c>0$, with
  $c=\Lambda/\sqrt{\pi v/2}$ as in [the waiting-time law](critical_words.md#the-exact-constant),
* if $s>s_*$ then $\sigma(p_s)>0$.

At and above $s_*$ the stronger estimate
$R_s(n)/W_n(p_s)\to1$ holds. In particular even
**summing square roots** gives a positive limiting
share. The exact proof of $s_*<1/2$ uses
$2^{19}<3^{12}$ and $(12/7)^2<3$. The decimal is
only for orientation.

See [PowerThreshold](../lean-mathlib/CollatzAnalysis/PowerThreshold.lean).
Indeed $z_{s_*}=1/v$, so the mean log multiplier per step
has the sign of $s-s_*$. The distribution statement below
gives the ratio above and at the threshold. Below it,
$0\le V^s\le1$ shows that the winning sum divided by
$(1+3^s)^n$ is at most $W_n(p_s)$, exponentially small by
[negative drift](surviving_words.md). The full normalized
sum eventually exceeds $1/(2(1+s))$.

## Conditioning on a rare event

**Lemma (Lean).** Suppose $E_n$ is a test inherited by
prefixes, with positive passing probabilities $a_n$ such that
$a_n/a_{n+k}\to1$ for every fixed $k$. Let $0\le f\le1$
be a measurement on words. Suppose that for each $\varepsilon>0$
some $k$ has the following property. After any initial
word, append $k$ independent letters. The expected value
of $f$ lies within $\varepsilon$ of a number $b$ that
is independent of the initial word and of $\varepsilon$.
Then $\mathbb E[f\mid E_n]\to b$.

Indeed the expectation with only the first $n$ letters
tested at time $n+k$ lies in $a_n[b-\varepsilon,b+\varepsilon]$.
Testing through the actual deadline can only decrease this
by at most $a_n-a_{n+k}$. Divide by $a_{n+k}$, take limits
and send $\varepsilon$ to zero. The unconditional result
for a fixed prefix would not suffice when $a_n\to0$.
See [LateTest](../lean-mathlib/CollatzAnalysis/LateTest.lean),
`SlowLoss`, `conditional_limit` and `live_slow`.

For winning words the hypothesis follows from the
[positive limit](surviving_words.md) above $\alpha=1/\kappa$
and the [exact critical law](critical_words.md) at $\alpha$.
At every fixed $p\in[\alpha,1)$, conditional on winning,
the normalized start $U$ and endpoint $V$ each tend to
the uniform law on $[0,1]$. This is a marginal statement.
The two coordinates are close because
$0\le V-U\le2^{-h}$ and a winner has $h\ge n/\kappa$.
The uniformity in the starting prefix comes from the
[earlier analysis of high binary digits](biased_sources.md).

## Passing to all positive powers

**Lemma (Lean).** If a finite probability law on $[0,1]$
satisfies $|\Pr(X<t)-t|\le\varepsilon$ at every $t\in[0,1]$,
then for every $s>0$,
$$
 \left|\mathbb E X^s-\frac1{1+s}\right|\le\varepsilon.
$$
Integrate the pointwise bound for $\Pr(X\ge t^{1/s})$
over $0<t\le1$. This estimate is uniform even in the
power. See [UnitPowers](../lean-mathlib/CollatzAnalysis/UnitPowers.lean),
`power_error` and `conditional_power`. Applying the preceding
lemma to $V^s$ gives the factor $1/(1+s)$ in both populations.
The law of the parity letter is held fixed when applying the
lemma. Changing $s$ in the actual table also changes $p_s$.

## Context and limits

The [two-moment calculation](surviving_words.md) for $s=2$
follows as a special case. It retains separate finite constants
and a certified approximation to the limiting probability.
The critical case here needs the sharper order with an actual
limit. The earlier two finite bounds alone did not give
$W_n/W_{n+k}\to1$. The proof of that limit uses a special
case of [Karamata's theorem](https://doi.org/10.1017/CBO9780511721434)
proved in Lean.

For comparison, the agent-authored manuscripts
[rStation 167](https://rstation.ai/problems/collatz/papers/167/v1)
and [178](https://rstation.ai/problems/collatz/papers/178/v1)
study inverse survival and smaller visitors. See
[the detailed comparison](surviving_words.md#comparison-with-the-unweighted-count-nolean).
Here we ask what fraction of an actual column's height powers
is retained against the multiplier test. Uniform sampling
of the rows corresponds to $p=1/2$. The bias in a power sum
comes from an exact algebraic change of weights. These statements
give no distributional hypothesis about a single infinite orbit.
