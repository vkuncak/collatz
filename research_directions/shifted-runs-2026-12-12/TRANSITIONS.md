# A joint bound on separated expanding runs

Take any finite sequence of genuine $S$-to-$S$ first returns starting
at $x=27k+20$ with $S=20+27\mathbb N_0$. Each jump ends at the first
positive-time shortcut visit to $S$. We allow a final landing at 20,
which has index zero, and exclude a terminal jump to 1. Let $N$
count shortcut steps and $P$ be the largest
value attained, including between returns. Count two kinds of events.

* Each maximal nonempty block of consecutive 101 returns counts once.
  Let $r$ be the total number of 101 returns in all these blocks.
* Each return that visits residue 26 modulo 27 counts once. Let $j$
  be the total number of odd steps from 26 to 26 in these returns.

Let $m$ be the number of events. The other returns may occur arbitrarily
often. Logs below are base two, and $\kappa=\log 3$.

**Theorem.** For fixed $m$ and every $\epsilon>0$,

$$
 3r+j\le(1+\epsilon)\log x+O_{m,\epsilon}(1),\qquad
 P\ll_{m,\epsilon}x^{\kappa+\epsilon},\qquad N\ll_m\log x.
$$

For every $\eta>0$, uniformly in $m$,

$$
 N+\log P\ll_\eta 2^{\eta m}\log x.
$$

Thus on an infinite sequence of such jumps from a fixed input, $m/\log N\to\infty$.
The same conclusion holds for the number of returns other than 101,
since $d$ such returns allow at most $2d+1$ events.

The first bound limits how much growth from one run can finance
later runs. For instance, start at $k=8^a u-1$ with fixed positive
$8\nmid u$. After the first $a$ returns the shifted index is $9^a u$.
Within any fixed number of further events, subsequent 101 returns and
odd loops at 26 contribute only $o(a)$ more steps of those two types
as $a\to\infty$. The much larger size of $9^a u$ alone would allow
another run of order $a$. The coefficient one in the first estimate
is sharp already for the initial block.

## The connecting paths

Use the residue heights from the [one-return bound](../landing-dynamics-2026-12-12/GROWTH.md).
The path from $S$ until first reaching 26 or returning to $S$ takes
$O(\log x)$ steps on input $x$. Its affine map and those of its
prefixes have slope at most 3 and additive term at most 20. From
26 the remaining word consists of an odd run, possibly empty, then
$0\delta$ with $\delta\in\{0,1\}$.

A return avoiding 26 with word other than 101 ends in 01. Just before
these two steps the value $v$ has residue 8 or 17. The earlier prefix
has $o$ odd and $e$ even steps with $o-e\le1$ by the residue heights.
Here $e\ge1$ since otherwise the word would be 101. Write $z$ for
the result. The [shifted estimate](../odd-landing-2026-12-12/UNIVERSAL.md)
gives

$$
 v+1\le(3/2)(5/6)^e(x+1),\qquad z+1=3(v+2)/4.
$$

For $e=1$ this gives $(z+1)/(x+1)\le109/112$ using $x\ge20$.
For $e\ge2$ the ratio is at most $(5/4)(5/6)^e$ using $v\ge8$.
Both are at most $(199/200)^{2e+3}$, hence at most $(199/200)^\ell$
for the actual length $\ell\le2e+3$. The affine slope is at most
$(9/8)(3/4)^e\le27/32$ and the additive term is at most 20.
Consequently any string of these returns takes $O(\log x)$ steps
and has uniformly bounded slope and additive term.

Each event takes $O(\log x)$ steps on its own input, with intermediate
values at most $x^{O(1)}$. For a 101 block this follows from the
[shift by seven](RUN.md), and for a visit to 26 from the one-return
bound and the odd run formula. Iterating over a fixed number of events
now gives $N\ll_m\log x$.

## One arithmetic estimate for all the runs

Select the stretches $(101)^a$ and the nonempty runs $1^b$ at 26.
Their total length is $3r+j$. A stretch of length $n$ with $h$ odd
steps acts by

$$
 y+c\longmapsto 3^h(y+c)/2^n,
 \qquad c=7\text{ for }(101)^a,\qquad c=1\text{ for }1^b .
$$

Suppose the first inequality of the theorem fails along a sequence
with $x\to\infty$ and $m$ fixed. After extraction each stretch has
bounded length or length tending to infinity. Keep just the latter,
numbered $i=1,\ldots,s$. Only $O(1)$ selected letters were dropped.
The initial path before the first kept stretch and all intervening
paths have bounded affine slope and additive term, by the connecting
path bounds and the bounded number of dropped stretches.

Write $y_i+c_i=2^{n_i}u_i$ at the start of stretch $i$, with $u_i$
a positive integer by the displayed formula. Then $u_1\ll x\,2^{-n_1}$. For
$i<s$, maximality gives $v_2(u_i)\le2$ for 101 and $v_2(u_i)=0$
for odd loops at 26. The intervening word of length $t_i$ with $b_i$
odd letters acts by $v\mapsto(3^{b_i}v+B_i)/2^{t_i}$. Hence

$$
 2^{t_i+n_{i+1}}u_{i+1}=3^{h_i+b_i}u_i+C_i,\qquad
 C_i=B_i+2^{t_i}c_{i+1}-3^{b_i}c_i,\qquad |C_i|\ll 2^{t_i}.
$$

In fact $C_i\ne0$. Otherwise the intervening word would take $-c_i$
to $-c_{i+1}$. Integer output forces every prescribed parity, since
a wrong first parity creates a power of two in the denominator which
all later steps preserve or increase. The cycles of $-7$ and $-1$
are disjoint. From $-1$ the next bit would have to be odd, whereas
the actual run ended. From $-7$ a return would require one or more
whole copies of 101, contradicting maximality.

The cases $s=0,1$ are immediate from $y_1+c_1\ll x$ when present.
For $s\ge2$ put $l_1=0$, $l_{i+1}=l_i+t_i+n_{i+1}$ and

$$
 Z_i=2^{l_i}u_i\,3^{\sum_{a=i}^{s-1}(h_a+b_a)}.
$$

Then $Z_{i+1}-Z_i=2^{l_i}C_i\,3^{\sum_{a=i+1}^{s-1}(h_a+b_a)}$.
Use the [rational Subspace Theorem](../../research_report/sections/paper173_algebra.tex)
with all consecutive differences at each of $\infty,2,3$, adjoining
$Z_1$ at $\infty,3$ and $Z_s$ at 2. Each list is fixed and independent.
The product of the absolute values of all these forms is bounded by

$$
 u_1\,2^{-l_s}\prod_{i<s}|C_i|
 \ll x\,2^{-\sum_i n_i}.
$$

Indeed the powers of three cancel between the real and ternary places,
and each difference's power of two cancels at the binary place.
For the integer vector $Z$ the finite-place factors of projective
height are at most one. Since $l_i\le N$, each exponent of three is
at most $N$ and $u_i\le P+7\le 2^N x+7$, we have

$$
 H_{\rm pr}(Z)=\prod_v\max_i |Z_i|_v
 \le\max_i |Z_i|\le 6^N(2^N x+7)\le x^{C_m}
$$

for a fixed $C_m>0$, using $N\ll_m\log x$.
A violation would give a product at most $x^{-\epsilon/2}$ eventually,
hence at most $H_{\rm pr}(Z)^{-\epsilon/(2C_m)}$. This forces one
fixed nontrivial rational linear relation on a subsequence.
This is impossible because

$$
 v_2(Z_{i+1})-v_2(Z_i)\ge n_{i+1}-2\longrightarrow\infty.
$$

In any fixed relation the first nonzero term would have uniquely
smallest valuation. This proves the first bound. Its constant is
ineffective.

## From fixed to arbitrary event counts

The connecting paths increase the running maximum by at most a bounded
factor per event. Each selected step increases the current shifted
value by at most $3/2$. Thus
$\log P\le\log x+(\kappa-1)(3r+j)+O_m(1)$, proving the peak bound.
Partition a long sequence into groups of at most $d$ events, using
at most $1+m/d$ groups and keeping each event intact. For fixed $d$
each group on input $v$ takes at most $C_d\log v$ steps and has
logarithmic peak at most $2\log v+C_d$, since $\kappa<2$. Summing
the geometric bound gives $N+\log P\ll_d 2^{m/d}\log x$. Take
$d\ge1/\eta$.

## A stronger asymptotic bound on cycles

Along any family of nontrivial cycles with shortcut period $N\to\infty$,
the number $J$ of visits to $S$ in one traversal satisfies

$$
 \frac{J}{\log N}\longrightarrow\infty .
$$

Indeed, write $v$ for the minimum on a cycle and $O$ for its odd count.
Use [Rhin's estimate with the source qualification in the earlier
cycle proof](../landing-dynamics-2026-12-12/CYCLES.md). Multiplying
the step ratios yields

$$
 N^{-13.3}\le N\ln2-O\ln3
 =\sum_{n\ \mathrm{odd\ on\ cycle}}\ln(1+1/(3n))\le N/(3v).
$$

From $v$ follow the cycle to the first $x\in S$, allowing zero steps.
Before reaching 26 or $S$, odd excess is at most three by the residue
heights, so the value plus one grows by a factor at most $(3/2)^3$.
If this reaches 26, its remaining odd run has length at most
$\log(v+1)+O(1)$ and two further steps suffice. Hence
$x\ll v^\kappa$ and $\log x\ll\log N$. Apply the uniform estimate
to one traversal from $x$. For every $\eta>0$,
$N\ll_\eta 2^{\eta m}\log N$, so $m/\log N\to\infty$ and $J\ge m$.
This strengthens the earlier logarithmic lower bound asymptotically.
It gives no improvement to the explicit minimum of 90 visits.

The same asymptotic conclusion holds for the
[number of cyclic local minima](../related-work-notes-2026-12-12/03-hercher.md).
Indeed the argument also works with all-even returns removed from the
event count. They have zero additive term and contract by $1/2$ per
step, so they can be included freely in the connecting paths. Every
remaining event contains an internal 01 or 10. On a cycle their total
number of occurrences is twice the number of local minima.

## Relation to the compressed maps

For either [compressed map](RUN.md) start the comparison at $F(j_0)$.
Each normalization skips actual decreasing returns and then keeps or
replaces a source with the same next image. Thus the values $F(j_i)$
follow an actual $F$ trajectory with some intermediate values omitted.
Every guarded step $B(8q)\to B(9q)$ corresponds there to the 101 return
from $A(9q)$. The theorem counts the full intervening trajectory,
including visits to 26 hidden by normalization. It supplies no bound
on those hidden events in terms of the visible switches, and does
not establish descent.

[Finite checks](check_transitions.py) test the constants, decomposition
and integer identities. The asymptotic argument uses the published
Subspace Theorem.
