# How many starts escape both meeting tests?

[Chapter 86](../lean/book/Chapter86.html) · [Guide](../guide/binary_transducers.md) ·
[Core receipt](../lean/stream_solo_verification.txt) ·
[Mathlib receipt](../lean-mathlib/stream_solo_verification.txt) ·
[Checks](../research_directions/binary-transducers-2026-12-16/decision/all_tails.txt)

## What it means to be isolated

Write $T$ for the shortcut, $h_i(x)$ for the number of odd inputs in
its first $i$ steps. Call a positive integer $x$ **isolated through
$t$** (`Obdd.Solo`) when for every $0\le i\le t$,
$$
 v\le x,\quad T^s(v)=T^i(x),\quad
 \big(s\le i\ \text{or}\ h_s(v)\le h_i(x)\big)
 \quad\Longrightarrow\quad(v,s)=(x,i).
$$
Either allowance suffices for a rival, even with unlimited use of
the other clock. In fact checking $i=t$ alone is equivalent.
Continue an earlier meeting along the remaining common tail. The
difference on **each** clock is unchanged. This argument also detects
a repeat of the same start at another time.

Every positive step to date ends strictly above $x$ (take $s=0$).
At any common date $i\le t$ the heights of all isolated starts
are distinct (apply the time condition to the larger start).
So the number of entries in a list of outstanding tasks can be
large even after both clocks are tested and exactly equal heights
are combined. A proof supplied by a smaller start reaching this
height **later and with more rises** remains possible. In particular
an initial credit for a fixed number of steps from all smaller
starts, as in [Chapter 84](decision_diagrams.md), may exceed both
budgets early in the path.

## The number of survivors

**Theorem (Lean with Mathlib).** Let $\alpha=\log_3 2$ and
$$
 \eta=-\alpha\log_2\alpha-(1-\alpha)\log_2(1-\alpha)
      =0.949955527\ldots .
$$
Take any nonnegative integer sequence $r(n)=o(n)$ and any
positive integers $A(n)$. In the block $[A(n)2^n,(A(n)+1)2^n)$
the number isolated through $n+r(n)$ is
$$
                          2^{(\eta+o(1))n}.
$$
See [`Survival.binary_rate`](../lean-mathlib/CollatzAnalysis/StreamSoloLimit.lean).
Even a simple check for a drop by $n$ leaves at most $2^{\eta n}$
starts in the block. The lower bound has the following stronger form.

## Uniformity and height on odd strides

**Theorem (Lean with Mathlib).** For every $\gamma<\eta$ there is
an integer $D>0$ such that for all sufficiently large $n$ a
**single** set of at least $2^{\gamma n}$ low residues modulo
$2^n$ works simultaneously for all representatives $x\ge2^n$.
With $m=\lfloor n/D\rfloor$ they satisfy
$$
             x\text{ isolated through } n+m,\qquad
             T^n(x)\ge 2^m x .
$$
In particular, for every odd $a$ and $c\ge2^n$, at least as many
of $c+ai$ ($0\le i<2^n$) qualify. At most $2^{\eta n}$ of those
terms avoid a drop by $n$. Both assertions use the permutation
of low bits on any such progression. The stride may change with $n$.
See [`common_residues`](../lean-mathlib/CollatzAnalysis/StreamBlockRate.lean),
[`forced_height` and `stride_rates`](../lean-mathlib/CollatzAnalysis/StreamSoloStride.lean).

**Consequences [NoLean].** For $N=2^k$ and $t=k+o(k)\ge k$,
the exponent $\eta$ applies to the count on $[2,N)$ as well.
Use $n=k-1$ for the lower bound and sum the upper bounds over
dyadic bands. Even within the top half, prescribing any one class
modulo an odd $q$ with $\log_2 q=o(k)$ preserves the exponent.
Take $n=k-1-\lceil\log_2 q\rceil$ and the first $2^n$ terms in
the class. They fit in the band, and $t-n=o(n)$, so for each
fixed $\gamma<\eta$ the theorem applies eventually. In particular
choose multiples of three. No smaller start can reach the initial
value of one of these paths even with **unlimited** time, since
after an odd step every subsequent value is prime to three, and
halvings alone only move down.

This rules out saving a fixed exponent by explicitly listing
the survivors of the indicated tests or just their distinct
heights. A [parity diagram](parity_diagrams.md) can count a
large set using few nodes. The result does not bound the size of
such a diagram or the cost of a general verification algorithm.
It also does not give this exponent for a deadline $(1+\delta)n$
with a **fixed** $\delta>0$ independent of $\gamma$.

## Why one prefix can cover all extensions

A word is *live* when it wins the [multiplier comparison](multiplier_order.md),
including ties resolved by the smaller start. Write $W_n$ for
its probability under independent bits with rise probability
$p>\alpha$, $p<1$. For any prefix-closed test $P$ write $U_{n,m}$
for the length-$n$ words passing $P$ under **all** extensions of
length $m$. If a passing prefix fails this test, at least one
such extension fails, of conditional probability at least
$(1-p)^m$. Thus, writing $W_i(P)$ for the passing mass,
$$
 0\le W_n(P)-\Pr(U_{n,m})
 \le (1-p)^{-m}\big(W_n(P)-W_{n+m}(P)\big).
$$
For live words the [positive limit](surviving_words.md) $\sigma$
and [exponentially small error](late_rivals.md)
$W_n-\sigma\le C a^{n+1}$ with $0<a<1$ allow $m=\lfloor n/D\rfloor$
for any fixed integer $D>0$ with $a^D<1-p$. A positive mass
of prefixes therefore remains. This charges the cost of a single
bad extension. It avoids any independence assumption on the
continuation forced by an actual high part.

Here is the conversion to counts used in Lean. Set $z=p/(1-p)$
and $L(b,z)=\ln(1+z)-b\ln z$. For $b>p$ take $q>z$ sufficiently
close that $L(b,q)<L(b,z)$, possible by the derivative in $z$.
Words with $h\le bn$ each have weight at most $\exp(-n L(b,z))$.
For $h>bn$ the ratio to the weight at odds $q$ is at most
$\exp(n(L(b,q)-L(b,z)))$, tending to zero. Choose $p$ close
enough to $\alpha$ and $b$ close enough to $p$ to have
$L(b,z)>\gamma\ln 2$. We obtain at least $2^{\gamma n}$ different
prefixes eventually. For the upper bound use odds $\alpha/(1-\alpha)$.
A start $x\ge2^n$ avoiding a drop through $n$ has $3^h\ge2^n$ by
[power separation](survival_machines.md). Thus $h\ge\alpha n$
and each such word has weight at least $2^{-\eta n}$.

## Passing from words to integer visitors

The low address of a live prefix passing the all-extensions test
makes every lift win through time $n+m$. Among the possible
extensions are $m$ consecutive falls. This forces $3^h\ge2^{n+m}$
already for the prefix, hence the claimed height by positivity
of the affine correction (`Obdd.charged`).

Use [Chapter 32](../lean/book/Chapter32.html) for visitors with
no more rises. At step $t=n+m\le2n$ the number $e$ of falls
satisfies $e2^{343+\lfloor e/8\rfloor}\le2^n$ for $n\ge1024$
(`Obdd.visitor_room`). Thus the verified visitor bound applies.
If a competitor instead has more rises but arrives by our time,
trim the beginning of its path until its rise count agrees.
Now it reaches the same height in strictly fewer steps at the
same rise count, contradicting the multiplier comparison. This
proves the two-clock assertion (`Obdd.both_clocks`). In the
short range $x>0$, $t\le1024$, $1024t\le x$ the two-clock test
and winning are equivalent (`Obdd.short`).

[Weaver 178, Theorem 1](https://rstation.ai/problems/collatz/papers/178/v1)
gives a sharp order for the density in the smaller-visitor
problem, including the polynomial factor, as discussed in
[related work](../lean/book/related-work.html#ref-weaver2026meeting). Here the starting
interval can be much shorter than the parity period $2^{n+m}$.
We get a single family of low residues, uniform over high parts,
a height guarantee, and the two allowances. We do not obtain
the polynomial factor in that setting.

## A finite check [NoLean]

[The script](../research_directions/binary-transducers-2026-12-16/decision/all_tails.py)
enumerates winning words and groups their addresses modulo $2^n$.
A group is kept if all $2^m$ representatives occur. On the
top band $[2^n,2^{n+1})$ it also tests the actual representatives.
For even $6\le n\le14$ and $0\le m\le6$ the entire latter set
agrees with scanning all smaller integer orbits until both
budgets are exhausted. The following larger counts use words only.

| $n$ | $m$ | All extensions | Actual representative wins |
|---:|---:|---:|---:|
| 20 | 0 | 15,870 | 15,870 |
| 20 | 6 | 299 | 9,425 |
| 24 | 0 | 172,868 | 172,868 |
| 24 | 2 | 108,835 | 150,458 |

**Open question.** Can one count the survivors after a linear
number of additional steps without enumerating the set or
processing all parity words of the longer length?
