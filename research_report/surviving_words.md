# Which paths survive the multiplier comparison?

At shortcut time $n$ take one row for each $0\le x<2^n$.
For each height $y=T^n(x)$, compete with **all** arrivals
at $y$ by time $n$, regardless of start size. Prefer the
larger multiplier $3^h/2^n$ ($h$ counts odd inputs), then
the smaller start. Keep a row if it wins. At most one row
per height survives. The winning rows carry an asymptotically
constant **positive fraction of the sum of squares**.

The proof gives an exact threshold for survival under a
family of distributions on parity words. This extends the
[finite selection argument](multiplier_order.md). See also
[the short guide](../guide/surviving_words.md),
[Chapter 19](../lean/book/Chapter19.html) and
[the Lean inventory](../lean-mathlib/README.md#surviving-words).

## A threshold for survival

Write $h(w)$ for the number of ones in a binary word $w$,
where one denotes an odd input. Set
$$
 q(w)=3^{h(w)}2^{-|w|},\quad D(w)=\log_2 q(w),\quad
 \kappa=\log_2 3,\quad \alpha=1/\kappa.
$$
Every length $n$ word has a unique source $x$ in this table.
A word is *live* if its row wins (`Multiplier.Live`).
The decision holds on the entire binary class. Rejection
persists under extension. Live words are therefore *ballot*
words, meaning $D\ge0$ at every prefix (compete with the
empty path at each intermediate endpoint).

Independently give each bit probability $p$ of being one,
$0<p<1$. Let $W_n(p)$ be the resulting mass of live words.
In Lean, `Survival.wins z n` uses odds $z=p/(1-p)$.
Thus the weight of $w$ is $z^{h(w)}/(1+z)^n$.

**Theorem (Lean).** The sequence $W_n(p)$ decreases weakly to
$\sigma(p)$, with
$$
 \sigma(p)>0\ \Longleftrightarrow\ p>\log_3 2 .
$$
Below the threshold $W_n(p)$ is exponentially small.
At equality it tends to zero. This is a statement about
words. Positive mass under biased sampling does not produce
a single positive integer winning at all times.

## Packing words by their winners

Let $C(w)$ be the integer in $2^{|w|}y=3^{h(w)}x+C(w)$
and $A(w)=C(w)/3^{h(w)}$. Thus $y=q(w)(x+A(w))$.
Under concatenation,
$$
 A(Pu)=A(P)+2^{-D(P)}A(u).
$$
For a ballot word $w$, choose a live rival $v$ to the
same height with $h(v)\le h(w)$ and $D(v)\ge D(w)$.
Such a rival exists by [word selection](multiplier_order.md#keeping-one-word-per-target-class).
Split $w=Pu$ so that $h(u)=h(v)=a$. Put $m=|P|$,
$s=|v|$, $g=|u|-s$. Since
$D(v)-D(w)=g-D(P)$, we have
$$
 m+s+g=n,\qquad 0\le D(P)\le g,\qquad
 D(w)\le D(v)\le D(w)+g.
$$
The endpoint modulo $3^a$ is fixed by $v$, hence so is
$C(u)\bmod 3^a$ at length $s+g$. If $A(w)<K$ for a
positive integer $K$, then $A(u)<K2^g$. Its integer part
determines $C(u)$ and therefore $u$ by injectivity at
fixed length and rise count. At most $K2^g$ words give
the same $(P,v,g)$. Their individual weights are exactly
$(1-p)^g$ times the product of the weights of $P$ and $v$.

**Theorem (Lean).** Write $B_m(I),W_s(I)$ for the masses
of ballot and live words with final score in $I$, at this
same bias. For every real interval $[l,r]$,
$$
 \Pr_n(\text{ballot},\,A<K,\,l\le D\le r)
 \le K\!\!\sum_{m+s+g=n}[2(1-p)]^g
       B_m([0,g])\,W_s([l,r+g]).
$$
The same argument allows arbitrary sets with the indicated
enlargement to the right. No claim about independence of
the original path and its rival is needed. See
[WinnerWord](../lean/Collatz/WinnerWord.lean) (`selected_split`,
`Split.tag_lt` and `Split.identify`) and
[WordPacking](../lean-mathlib/CollatzAnalysis/WordPacking.lean)
(`packing` and `packing_interval`).

## The positive side and a sequence lemma

Put $\lambda(r)=\mathbb E e^{-rD_1}=(1-p)e^r+p e^{-r(\kappa-1)}$,
where $D_i$ is the score at time $i$. The derivative at zero is
$1-p\kappa$. Above the threshold take $0<r\le\log 2$ (natural log)
so small that $\lambda=\lambda(r)<1$ and $\beta=2(1-p)e^r<1$.
Then $B_m([0,g])\le e^{rg}\lambda^m$.

To give the left side of the packing inequality positive mass,
sum $R_r=\sum e^{-rD_i}$ over positions $i$ **just before a fall**.
Linearity of expectation gives $\mathbb E R_r\le1/(1-\lambda)$.
At $r=\log 2$ the identity
$$
  R_{\log 2}+1=A(w)+2^{-D(w)}
$$
follows by appending one bit. If $R_r\le1/2$, every fall begins
at score at least one. This implies the ballot condition,
$R_{\log 2}\le R_r$ and $A(w)<2$. Choose $k$ with
$e^{-r(\kappa-1)k}/(1-\lambda)\le1/4$. Conditional on $k$ initial
rises, the expected remaining sum including that initial score
factor is at most $1/4$. By Markov's inequality, at every $n\ge k$
at least $p^k/2$ of the mass is ballot with $A<2$.

**Sequence lemma (Lean).** Suppose $u_n\ge0$ is nonincreasing,
$0\le a,b<1$ and $\sum_{i+j+s=n}a^i b^j u_s\ge c$ for all
sufficiently large $n$. Then $u_s\ge(1-a)(1-b)c$ for every $s$.
Indeed, sum the premise up to $N$. Each $u_s$ has total coefficient
at most $1/((1-a)(1-b))$. Take averages and let $N$ grow, bounding
the tail by any fixed $u_s$. The Lean proof uses finite sums
and the Archimedean property.

Apply packing with $K=2$ and unrestricted final scores. The
premise follows with $(a,b,c)=(\lambda,\beta,p^k/4)$, so
$$
 W_n(p)\ge (1-\lambda)(1-\beta)p^k/4 \qquad(n\ge0).
$$
See [WalkRisk](../lean-mathlib/CollatzAnalysis/WalkRisk.lean),
[WalkTilt](../lean-mathlib/CollatzAnalysis/WalkTilt.lean),
[FadingWeights](../lean-mathlib/CollatzAnalysis/FadingWeights.lean)
(`transfer` and `positive_floor`) and
[PositiveDrift](../lean-mathlib/CollatzAnalysis/PositiveDrift.lean).

## The boundary and the negative side

Below the threshold take $r<0$ near zero with $\lambda(r)<1$.
Live words have $D_n\ge0$, so $W_n(p)\le\lambda(r)^n$.
At the threshold take any $r>0$. Strict convexity gives
$\lambda=\lambda(r)>1$. Set
$$
 V_n=\mathbb E[\mathbf1_{\rm ballot}(1-e^{-r(1+D_n)})].
$$
Even the step that first breaks the ballot condition leaves
$1+D_{n+1}\ge0$. Dropping those extensions thus gives
$0\le V_{n+1}\le\lambda V_n-(\lambda-1)W_n$.
Iteration using monotonicity yields
$(\lambda^n-1)W_n\le\lambda^n(1-e^{-r})$.
First let $n$ tend to infinity, then let $r$ decrease to zero.
See [CriticalDrift](../lean-mathlib/CollatzAnalysis/CriticalDrift.lean)
(`critical_vanish` and `threshold`).

## Uniform limits after a prefix test

**Theorem (Lean).** Let $P$ be any prefix-closed property.
Let $0\le f(w)\le1$ have limiting mean $a$ after **each fixed
prefix**, with the remaining bits independent at bias $p$.
Then
$$
 \lim_n\mathbb E_n[\mathbf1_P f]=a\lim_n\Pr_n(P).
$$
First test only the prefix of length $k$. The limit at fixed
$k$ is $a\Pr_k(P)$ by a finite sum. The error in the mean for
$n\ge k$ is at most $\Pr_k(P)-\Pr_n(P)$. Let $k$ tend to infinity.

Apply this with live words. Both $x/2^n$ and $Y/3^h$, where
$Y=T^n(x)$, have uniform limiting distributions after every
fixed prefix by the earlier results on biased words. Hence the
mass retained below a cutoff $t\in[0,1]$ in either coordinate
tends to $\sigma(p)t$. For $\sigma(p)>0$ each conditional
distribution is uniform in the limit. We assert no joint
independence of these coordinates. See
[PrefixLimit](../lean-mathlib/CollatzAnalysis/PrefixLimit.lean)
(`prefix_limit`, `live_start`, `live_end` and `live_square`).

## A positive fraction of the sum of squares

Let $S_n$ be the set of heights of winning rows. A tie on
height within the column must reject one of the two distinct
starts. If the same height wins at a later time, its rise count
has strictly increased (`one_per_height` and `later_rises` in
[WinningColumn](../lean/Collatz/WinningColumn.lean)).

**Theorem (Lean).** For $p=9/10$,
$$
 \frac{\sum_{y\in S_n}y^2}{10^n}\longrightarrow\frac{\sigma(p)}3,
 \qquad
 \frac{\sum_{y\in S_n}y^2}{\sum_{0\le x<2^n}T^n(x)^2}
 \longrightarrow\sigma(p),\qquad
 \frac1{80}<\sigma(p)\le\frac{81}{100}.
$$
The denominator of the ratio counts **all rows with multiplicity**.
Indeed $Y^2/10^n=p^h(1-p)^{n-h}(Y/3^h)^2$. The uniform second
moment is $1/3$, with the additional factor $\sigma(p)$ for the
restricted sum. In the positive bound use $r=\log 2$, $\lambda=4/5$,
$\beta=2/5$ and $k=8$. For the upper bound both initial bits must
be one. See [LiveHeights](../lean-mathlib/CollatzAnalysis/LiveHeights.lean)
(`squared_share`, `positive_square_limit` and `share_bounds`).

**Finite check [NoLean].** The
[exact weights](../research_directions/isolated-peaks-2026-12-14/survival.py)
give $W_{22}(9/10)\simeq0.716127$, so $\sigma(9/10)<0.717$.
At $n=12$ the actual fraction is $464317575156/583500210363$,
whereas $W_{12}(9/10)\simeq0.743159$. The limits agree. The
finite quantities have different meanings.

## Comparison with the unweighted count [NoLean]

The [preceding comparison](multiplier_order.md#relation-to-earlier-work) with
the agent-authored rStation manuscripts 152 and 167 concerns the
test itself. A stronger result than an exponential rate is already
implicit in [178, Theorem 1 and §3](https://rstation.ai/problems/collatz/papers/178/v1).
Using its estimates gives
$$
 W_n(1/2)\asymp 2^{(H_2(\alpha)-1)n}(n+1)^{-3/2}
$$
with $H_2$ binary entropy. To see the lower bound, a rejected
class has a rival with $a\le h$ rises at time $s\le n$.
On each successive lift of the start by $2^n$, lift the rival
by $2^s3^{h-a}\le2^n$. Either this increment is strictly smaller
or the rival already starts lower. For all sufficiently high
lifts it is a smaller positive visitor. There are only finitely
many classes for fixed $n$. Thus the natural density in (1a)
of 178 is a lower bound for $W_n(1/2)$. For the upper bound
use the ballot condition and the killed-walk estimate used
there. At bias $\alpha$ the ballot mass in each unit terminal
score interval $[j,j+1)$ is $O((j+1)(n+1)^{-3/2})$. Changing
back to fair bits multiplies it by at most
$2^{(H_2(\alpha)-1)n}((1-\alpha)/\alpha)^{j/\kappa}$.
Sum over $j\ge0$. This comparison uses the external estimates
and is independent of the Lean threshold proof.

[187, §6 and Appendix A](https://rstation.ai/problems/collatz/papers/187/v1)
studies time saved by a visitor from a smaller start during a
long excursion conditioned on no strict descent. Its comparison
of two paths with aligned clocks is relevant to late losses.
The questions here involve a free bias on the words, the
multiplier order and the sum of squared heights in an entire
column. We make no priority claim.
