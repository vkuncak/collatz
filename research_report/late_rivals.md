# Late losses in the multiplier comparison

A shortcut path of length $n$ and rise count $h$ wins if
no path at the same endpoint by time $n$ has a greater
multiplier $3^h/2^n$, or an equal one from a smaller start.
The test depends only on the parity word. It may compare
starts of any size. Write $W_n(p)$ for the mass of the
winning words under independent rise probability $p$ and
$\sigma(p)=\lim_n W_n(p)$. The
[threshold theorem](surviving_words.md) gives positivity
precisely for $p>\alpha=\log_3 2$, within $0<p<1$.

**How late can a word first lose?** Above the threshold
the mass of such events is exponentially small. Hence
$\sigma$ can be computed with an error guarantee and
is real analytic on the positive side. The bound for
pairs below is proved in Lean. We distinguish the written
applications at the end. See also the
[guide](../guide/late_rivals.md), [Chapter 19](../lean/book/Chapter19.html)
and [Lean inventory](../lean-mathlib/README.md#first-meetings).

## At the first loss the clocks line up

Use $q=1-p$ for the fall probability and $h(w)$ for
the number of rises. Put $2^{|w|}y=3^{h(w)}x+C(w)$.

**Lemma (Lean).** Suppose $w$ loses at time $n$ for the
first time. There is a live path $v$ beating it with
$s=|v|\le n$, $h(v)\le h(w)$. Split $w=Pu$ with
$|P|=d=n-s$. The two paths $u,v$ reach the same endpoint.
For $s>0$ they have different last bits.

Indeed [selection](multiplier_order.md#keeping-one-word-per-target-class)
gives such a winner by repeatedly improving both bounds.
Equal last bits would give the same predecessor by
injectivity of the corresponding branch. Cancelling
the last step would preserve the winning comparison,
contradicting survival through $n-1$. This also excludes
any earlier meeting after alignment. See
[NewRival](../lean/Collatz/NewRival.lean) (`Fresh`, `Encounter`,
`align` and `first_pair`).

## Three integers determine the next comparison

For arbitrary equal-length words $u,v$ sharing an endpoint
from inputs $U,V$, write
$$
 a=h(u),\quad b=h(v),\quad
 c=C(v)-C(u)=3^a U-3^b V .
$$
Then $3^{\min(a,b)}\mid c$. If $a=b$ and the paths meet
for the first time at a positive clock, $|c|\ge3^a$.

**Lemma (Lean).** In the situation of the first loss, suppose
$w$ is ballot (every prefix has multiplier at least one).
Then $c/3^{\min(a,b)}$ is an integer of absolute value
at most $n3^d$.

In fact $C(w)\le n3^{h(w)}$. Each rise adds at most $1/3$
to $C/3^h$, and a fall adds nothing. The winner is also
ballot. We have $2^d C(u)\le C(w)$ and by the winning
comparison $3^{h(w)}\le2^d3^b$. Hence $C(u),C(v)\le n3^b$.
Use $b\le h(w)\le a+d$. See
[PairOffset](../lean/Collatz/PairOffset.lean) (`Encounter.divides`,
`Encounter.separation`, `Outruns.cap` and `Outruns.codes`).

Put $A=3^a$, $B=3^b$. The next two bits $i,j\in\{0,1\}$
differ exactly when $c$ is odd. The updated data are
$$
 A'=A/3^i,\qquad B'=B/3^j,\qquad
 2c'=c+iA'-jB'.
$$
For example, the paths from 15 and 7 arriving at 20
align at 23 and 7. Their triple is $(3,4,54)$.
The first parities must agree.

## Uniform exponential bound on first meetings

For $s\ge0$ fix any triple $(a,b,c)$. Take all **ordered
pairs of words** of length $s$ with these data, admitting a
common endpoint and first meeting there at time $s$.
Count each pair once regardless of its possible lifts.
At $s=0$ allow the pair of empty words. Write $\mu(w)=
p^{h(w)}q^{|w|-h(w)}$ and set
$$
 K_s(a,b,c)=\sum_{u,v}\sqrt{\mu(u)\mu(v)} .
$$

**Theorem (Lean).** For every $\alpha<p<1$ there exists
$0<\rho<1$ such that
$$
 K_s(a,b,c)\le 2\rho^s
$$
simultaneously for all $s,a,b,c$. At $p=9/10$ one can take
$\rho=1-20^{-20}$.

This is a weighted count. It does not sample two independent
words and ask for their meeting probability. A disagreement
costs $2\sqrt{pq}<1$ across both branches. An agreement costs
$p+q=1$ before using any geometry.

Use signed normalized coordinates
$$
 X=c/(A+B),\qquad D=(A-B)/(A+B).
$$
Here $D$ denotes imbalance. We will write $S$ for the log
multiplier in the application. Before a first meeting either
$|D|\ge1/2$ (unequal powers of three) or $D=0$ and $|X|\ge1/2$.
Always $|D|\le1$. On agreement $D$ stays fixed and
$$
 X_0=X/2,\qquad X_1=(3X+D)/2 .
$$
For a disagreement $|X|\le2|X'|+1$, by the update rule.
See [PairLabel](../lean-mathlib/CollatzAnalysis/PairLabel.lean).

## A weight that decreases at every step

**Lemma (Lean).** The weights of both possible next pairs,
each multiplied by a positive function $G$ of its new state,
sum to at most $\rho G$ of the old state before the meeting.
Omit impossible edges.

Choose $t>0$ small, $k>1$ close to one and $0<\varepsilon\le1/2$
so that
$$
 q(2k)^t+p(2k/3)^t\le1-2\varepsilon,\qquad
 2\sqrt{pq}(2k)^t\le1-2\varepsilon .
$$
At $k=1$ the first left side has derivative $\log 2-p\log 3<0$
in $t$ at zero. The second starts strictly below one.
Take $R=k/(k-1)$ and
$H(X)=(R/\max(R,|X|))^t$. For $|X|\ge R$ we have
$|X|\le k(|X|-1)$. The ratios $H(X_i)/H(X)$ are at most
$(2k)^t,(2k/3)^t$, respectively, and the mismatch ratio
is at most $(2k)^t$. This last estimate also holds inside
the interval because there $H=1$.

To enforce a strict loss at **small** offsets with agreeing bits,
put $f=q/2$, $M_0=\mathbf1_{\{|X|\ge R\}}$. Set $M_{\ell+1}=1$
outside or at the boundary, and inside use
$$
 M_{\ell+1}(X,D)= f\max(M_\ell(X_0,D),M_\ell(X_1,D)).
$$
These marks increase weakly with $\ell$ and lie in $[0,1]$.
Use $L=j+l$ where $2^j\ge4R$ and $(3/2)^l\ge4(R+1)$.
Then $M_L\ge f^L$ at all permitted states before a meeting.
For unequal powers first prescribe $j$ zeros, leaving
$|X|\le1/4$ from the interior, so $|X+D|\ge1/4$.
Prescribe ones, which multiply $X+D$ by $3/2$. For equal
powers use ones from the outset. These tests are on the
coordinate transformations. If a prescribed edge is missing,
its whole contribution is already zero.

Now put $G=H(1-\varepsilon M_L)$ and $\rho=1-\varepsilon f^L$.
The large-offset and mismatch estimates suffice since
$(1-2\varepsilon)H\le\rho G$. Inside, with matching bits,
$q,p\ge2f$ and monotonicity give
$$
 qG(X_0,D)+pG(X_1,D)\le1-2\varepsilon M_L
 \le(1-\varepsilon M_L)^2\le\rho G(X,D).
$$
This proves the lemma. Each permitted first bit pair leaves
a unique updated triple. Removing those two bits leaves a
first meeting after $s-1$ steps. Induct to get
$K_s\le2\rho^s G$. At zero steps the only nonempty sum is
at $(0,0,0)$, where $G\ge1/2$. As $G\le1$ the theorem follows.

The formal argument uses [ExitMark](../lean-mathlib/CollatzAnalysis/ExitMark.lean),
[PairPrices](../lean-mathlib/CollatzAnalysis/PairPrices.lean),
[PairBarrier](../lean-mathlib/CollatzAnalysis/PairBarrier.lean)
and [PairMass](../lean-mathlib/CollatzAnalysis/PairMass.lean)
(`joint_decay`, `first_meet_exp`). At odds nine to one take
$t=1/2$, $k=21/20$, $\varepsilon=1/20$, $R=21$, $j=7$ and
$l=12$. See [SquarePrice](../lean-mathlib/CollatzAnalysis/SquarePrice.lean).
The explicit constant is a proof of effectivity. It gives
a poor numerical estimate.

## From first meetings to first losses [NoLean]

**Theorem.** For $\alpha<p<1$ there are effective $C>0$ and
$0<\tau<1$ with $0\le W_n(p)-\sigma(p)\le C\tau^n$.
In particular the limiting share of squared heights at bias
$9/10$ is computable. This last statement uses the exact
identity of the limits. It does not supply a rate of
equidistribution for the heights.

Here are the details connecting the Lean estimates. The first
loss mass at time $n\ge1$ is $W_{n-1}-W_n$. A word losing for
the first time that fails the ballot condition has negative
terminal score $S=h\log_2 3-n$. With the parameters
$\lambda,\beta<1$ from [the positive side](surviving_words.md#the-positive-side-and-a-sequence-lemma),
its class has total mass at most $\mathbb E e^{-r S}=\lambda^n$.

For ballot words let $F_{n,d}$ count by mass those admitting
a live winning rival saving $d$ steps with no more rises,
$s=n-d$. We can use either of two bounds.

1. **Large savings.** Apply the
   [packing proof](surviving_words.md#packing-words-by-their-winners)
   with $K=n+1$ and retain this particular rival
   (`Multiplier.given_split`). The discarded prefix length $m$
   and extra saving $g$ satisfy $m+g=d$. The prefix mass is
   at most $e^{rg}\lambda^m$ and the live rival mass at most one.
   Consequently
   $$
    F_{n,d}\le(n+1)\sum_{m+g=d}\lambda^m\beta^g
       \le(n+1)^2\max(\lambda,\beta)^d .
   $$
2. **Small savings.** Fix the initial $d$ bits and the triple
   for the aligned pair. Its two words recover the original
   word using that prefix. Moreover $\mu(w)\le\mu(u)$.
   Also $\mu(w)\le\mu(v)$ since the winner has no more rises
   and no more falls. Indeed the difference in rise counts
   is at most $d$ by the multiplier comparison.
   Thus $\sqrt{\mu(u)\mu(v)}$ pays for the original word.
   There are at most $2^d$ prefixes, $(n+1)^2$ count pairs
   and $2n3^d+1$ offset choices per count pair. It follows that
   $$
    F_{n,d}\le4(n+1)^3\,6^d\rho^{n-d}.
   $$

Choose an integer $J$ with $6\rho^J<1$. Set
$u=\lfloor n/(J+1)\rfloor$ and $\gamma=\max(\lambda,\beta,6\rho^J)<1$.
For $d\le u$ use the second bound with $n-d\ge Ju$.
For $d>u$ use the first. Adding all choices gives
$$
 W_{n-1}-W_n\le5(n+1)^4\gamma^{\lfloor n/(J+1)\rfloor}.
$$
For an explicit error put $b=\gamma^{1/(J+1)}$ and $\tau=\sqrt b$.
The right side is bounded by
$120\,\tau^n/(\gamma(1-\tau)^5)$ since
$(n+1)^4\le24\binom{n+4}4$ and the generating sum of the
binomials at $\tau$ is $(1-\tau)^{-5}$. Sum the resulting
geometric series for times strictly greater than $n$.
All choices with strict margins can be found by search given
a computable $p$ in this interval. For $p=9/10$ one may take
$\lambda=4/5,\ \beta=2/5,\ J=8\cdot20^{20}$ and $\gamma=4/5$
by $(1-x)^{-J}\ge1+Jx$.

## Dependence on the bias [NoLean]

**Corollary.** The survival fraction $\sigma(p)$ is real
analytic on $(\log_3 2,1)$, and its derivatives there can
be computed at any computable bias. It cannot be real
analytic through the threshold.

For complex $z$ near $p$ the modulus of the first loss
polynomial of degree at most $n$ is bounded by
$$
 (W_{n-1}(p)-W_n(p))
 \left(1+\frac{|z-p|}{\min(p,1-p)}\right)^n .
$$
Indeed each term before expansion has a nonnegative
coefficient multiplying $z^h(1-z)^{n-h}$. Choose a closed
disc of positive radius on which the extra factor raised
to the first power times $\tau$ is strictly below one.
Subtracting the uniformly convergent series of these
polynomials from one gives a holomorphic extension.
Cauchy's estimate gives effective derivative errors on
smaller discs. Analyticity through the threshold is
impossible by vanishing on an open interval to the left
and positivity to the right.

## Checks and literature

[The integer check](../research_directions/isolated-peaks-2026-12-14/first_pairs.py)
prepends each possible pair of bits and checks divisibility
by the smaller power of three. This is sufficient because
the endpoint progressions intersect precisely in that case.
It compares with direct iteration on lifted common endpoints
through length eight. At length 16 it counts 5,916,562 ordered
pairs and 1,682,442 different triples. These counts are
[finite experiments](../research_directions/isolated-peaks-2026-12-14/first_pairs.txt),
separate from the proof.

The agent-authored [rStation 187, §6 and Appendix A](https://rstation.ai/problems/collatz/papers/187/v1)
uses aligned clocks and predictable disagreement in studying
savings during long excursions conditioned on no descent.
[178, Theorem 1](https://rstation.ai/problems/collatz/papers/178/v1)
concerns the first encounter with any smaller visitor.
[Leen](https://doi.org/10.5281/zenodo.23268751)
studies synchronization at equal counts. Here the estimates
are uniform over the two counts and the signed offset,
with a geometric mean of word weights above the bias
threshold. We use a single decreasing weight, keeping the
offset until coalescence. We make no priority claim.
