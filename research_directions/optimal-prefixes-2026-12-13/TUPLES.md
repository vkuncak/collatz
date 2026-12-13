# What could force unbounded ordinal degree?

An individual terminating Collatz path has a natural countdown.
A nonterminating path has no strictly decreasing ordinal label.
The interesting question concerns **one rule on a family**. Which
trajectories would have to defeat *every fixed finite tuple* if
unbounded ordinal degree were really needed?

We give two reductions and a quantitative answer about the number
of times the low coefficients must fail to decrease. We use the
shortcut $T$ and its [ordered parity marks](HYDRA.md). Write
$\tau(x)$ for the time from $x>0$ to 1, with infinity allowed.
A return $J$ goes from a marked input to the next mark or the
verified base $[1,32]$, whichever comes first.

## What is being restricted?

We choose **primitive recursive** (PR) computations for the rank
coefficients. They allow composition, iteration for a specified
number of steps, and bounded search. Unrestricted computability
would make the problem circular. If Collatz holds, running until
1 computes a countdown. Much smaller classes such as polynomial
time would ask a different question.

Consider the following three assertions.

1. One PR function bounds $\tau(x)$ on all positive inputs.
2. There is a PR natural-valued rank on the positive inputs that
   decreases on every shortcut step before 1.
3. For some **fixed** positive integer $k$, there is a PR rank
   below $\omega^k$ on marks that decreases on every $J$ step
   ending at another mark.

**These are equivalent.** A PR bound gives the exact time by
bounded search. The exact time works on steps and jumps. A rank
below $\omega^k$ consists of $k$ natural coefficients from highest
to lowest priority. Here is why even the third assertion suffices.

For a sequence $a(i)$ of tuples, put $b_0(s)=s+1$. At dimension
$k+1$, let $g(s)$ be the bound at dimension $k$ on the sequence
with the first coordinate removed. Define
$$
 b_{k+1}(s)=g^{\,a_1(s)+1}(s)
$$
by function iteration. There must be a nondecrease at some
step $s\le i<b_{k+1}(s)$. Otherwise in each block $[t,g(t))$
the first coordinate could never increase and must decrease at
least once, since the tail cannot strictly decrease throughout.
This would spend more than the initial first coordinate. No
restriction is needed on how high later coordinates reset.

For each fixed $k$ these bounds are PR if $a$ is PR, also with
a starting value as an extra parameter. The first mark or base
is found within $\lfloor\log_2(x^{32})\rfloor$ steps. Each jump
is PR with a bound of $1+\lfloor\log_2((Tx)^{32})\rfloor$
shortcut steps from a mark $x$. Iterate and sum these costs for the
tuple deadline. Add 100 steps for the base. Thus (3) implies (1).

**What this says about ordinals.** Allowing all values below
$\omega^\omega$ permits unbounded finite degree across inputs.
We require a PR code with PR access to the coefficients of the
Cantor polynomial. No single fixed-$k$
iteration argument applies to that case. Each polynomial is still
strictly below $\omega^\omega$. Values cofinal there need not
include $\omega^\omega$ itself. We prove no lower bound on a
logical theory needed to prove Collatz.

## A stronger test than strict decrease

Given any PR $k$-tuple $a$ on the marks, count the transitions
between successive marks where the new tuple is lexicographically
**greater than or equal to** the old one. Call these missed decreases.
Measure only the prefix up to the first arrival in the base.

**Reset bound.** If the number of missed decreases is bounded
by a PR function $r(x)$ of the initial mark, then the time to the
base on those trajectories has a PR bound. Indeed, iterate $b_k$
from zero $r(x)+1$ times along the tuple sequence from $x$. Each
disjoint block forces at least one missed decrease if the whole
block ends at a mark. Thus the trajectory must have left the marks
for the base by the resulting deadline. The jump computation can
be extended arbitrarily by a PR rule after exit.

In a decreasing ordinal label written as
$$
 \alpha=\omega^k\cdot Q+R,\qquad R<\omega^k,
$$
each missed decrease of the $k$ low coefficients of $R$ requires
a **strict drop in $Q$**. Merely assigning some large leading
exponent to an input cannot by itself make high degrees necessary.

## An arbitrarily sparse family of marked states

Choose any nondecreasing PR functions $G,L$ on natural numbers.
We construct a PR decidable set $S=S_{G,L}$ with these properties.

* If $y<z$ are in $S$, then $z>G(y)$.
* Every $y\in S$ is marked, and $T^j y>y$ for $1\le j\le y+L(y)$.
  The path may fluctuate above $y$.
* Provided there is no nontrivial positive cycle, a PR bound on
  $\tau$ just on $S$ gives a global PR bound. It even suffices to
  bound the missed decreases of one fixed PR tuple along the
  jump trajectories **starting in** $S$. Later marks on those
  trajectories need not belong to $S$.

For instance take $G(y)=2^y$ and $L(y)=2^y$ simultaneously.
The theorem does not assert that this set is infinite or even
nonempty. Its selection procedure is deliberately expensive.

**Construction.** For each $x>0$ put
$$
 B_0=33,\qquad B_{x+1}=2B_x+1+G(2B_x),\qquad B=B_x,
$$
$$
 l=2B+L(2B),\qquad H=2B\,2^l+1.
$$
Look among the states $y=T^i x$ for $0\le i\le H$ for those in
$(B,2B]$ followed by $l$ strictly higher values. Take the one at
the **latest** such index, or zero if there is none. Let $S$ be
the nonzero outputs. To test membership of $y$, it suffices to
try $0<x<y$. There is at most one choice per band. The succeeding
band starts beyond $G(2B)$. A selected $y$ is marked by the block
contraction in [the time proof](HYDRA.md). A prefix with at most
three fifths odd inputs would contradict the strict floor.

**Why this works.** If $\tau(x)>H$ and there is no nontrivial
cycle, the first $H+1$ states are distinct positive integers.
Some state $T^t x$ with $t\le H$ is at least $H$. Consider the last
visit at or below $B$ before that time. The next value is at most
$2B$. Choose the rightmost minimum between that next value and
$T^t x$, inclusive. It lies in the band and is followed by strictly
higher states through time $t$. There must be more than $l$
steps remaining, since no shortcut step more than doubles.
This supplies a candidate, so the actual selected value $y$
is nonzero. If $f$ bounds $\tau$ on $S$, the global bound is
$H+f(y)$ with $y=0$ allowed when there is no choice. A trajectory
trapped on a small nontrivial cycle could defeat the escape
argument. That is why the hypothesis appears.

### Consequence for the sequences in the question

Suppose all trajectories terminate but no fixed finite PR tuple
works on the return map. **For every choice of $G,L$, every fixed
$k$, every proposed PR $k$-tuple and every PR budget $r$, infinitely
many $y\in S_{G,L}$ have more than $r(y)$ missed decreases.**
Otherwise a constant could absorb the finitely many exceptions,
and the reset and selection bounds would give a global PR time
bound. This contradicts the equivalence above. For a decreasing
PR-coded Cantor polynomial rank the conclusion applies to every
group of $k$ low coefficients. The high part would have to change
more often than any proposed PR allowance on exceptional inputs.
A different sequence may witness each choice of parameters.

There is also a finite diagnostic. Use $L$ large enough to
guarantee at least $b_k^{\,r(y)+1}(0)$ mark-to-mark steps before
the protected prefix expires. For example take a running maximum
of $33(b_k^{\,r(y)+1}(0)+1)+32y$ computed separately on each
initial $y$. The [time bound](HYDRA.md) forces enough visits,
including the initial one. Every selected start then witnesses
the failures within its guaranteed excursion. This implication
alone does not produce any such starts.

## A complementary test on original sources

A selected state can be reached from a smaller source by construction.
For an original start we can demand precisely the opposite. Pick any
PR horizon $D(n)$. Keep $n$ only if
$$
 T^i n\ne T^u m\quad
 (0<m<n,\quad 0\le i,u\le D(n)).
$$
Call this finite predicate `Fresh`. There is no balance restriction.
It is enough to bound $\tau(n)$ on these starts by a PR function.
**This version needs no separate cycle hypothesis.** For example
when $D(n)\ge10^{11}\lceil\log_4 n\rceil$ the
[uniform image sieve](../sparse-descent-2026-12-12/IMAGES.md)
bounds their number in every interval of length $h\ge2$ by
$O(h^{H_2(\log_3 2)-10^{-10}})$ with an ineffective constant.

Here is a stronger form of the argument. Replace a proposed PR time
budget $F$ by its running maximum and use the cumulative deadline
$$
 A(0)=c,\qquad A(n)=A(n-1)+F(n2^{2D(n)})+D(n)+2.
$$
If there is a first $n>0$ with $\tau(n)>A(n)$, **no smaller
positive start at any time** reaches any of its first $D(n)+1$
states. A smaller start is already known to finish by $A(n-1)$.
If it reaches the meeting before 1 its remaining time is bounded by
that quantity. If it arrives after 1 the meeting is at 1 or 2.

Furthermore every positive $m$ meeting one of those states within
$D(n)$ steps of its own start also has $\tau(m)>F(m)$. Each arm
changes size by at most a factor of two in either direction per step,
so $m\le n2^{2D(n)}$. The same remaining-time comparison now
applies. In particular $n$ is fresh and misses $F(n)$. Thus a bound
on all fresh sources gives the global deadline with $c=0$.
Under termination without a PR bound one can let $c$ increase to
force infinitely many such protected starts. Their prefixes avoid
all smaller visitors, including at time zero on the visiting arm.

In contrast, [every residue class](PROGRESSIONS.md) contains
representatives of a common long stopping time whenever there is
one sufficiently long for the specified modulus. Sparse selection
uses the order of the actual orbit.

## Prior results and formal scope

* The fixed-dimension argument is classical. Compare
  [Berardi, Oliva and Steila, Lemma 3.3](https://arxiv.org/pdf/1407.4692#page=13)
  and the more general [Steila and Yokoyama, Corollary 6.6](https://arxiv.org/pdf/1512.08622#page=14).
  For abstract controlled ordinal descents see
  [Schmitz, Theorem 3.3 and §3.2](https://arxiv.org/abs/1407.5896).
  Unbounded finite degrees already allow Ackermannian length
  in that framework. No such lower bound follows for Collatz.
* [Manuscript 178/v1](https://rstation.ai/problems/collatz/papers/178/v1)
  studies the first meeting with a smaller start, allowing arbitrary
  visitor time. The two bounded clocks here give a PR test. The
  cumulative first overrun supplies the stronger unrestricted exclusion.
  The earlier image sieve gives the stated sparsity. Our focus is
  preservation of bounds on total time, repeated failures of tuple
  descent, and extraction of widely separated actual marked states.
  No priority claim is made.
* See [the Lean inventory](../../lean/README.md#finite-tuples-and-sparse-tests).
  Lean verifies explicit inequalities, selection, tuple iteration,
  the missed-decrease bound and the two time transfers. The interpretation
  in terms of closure of primitive recursion, ordinals, and the
  progression and density arguments is written mathematics.
