# What can a least counterexample look like?

Research checkpoint opened 12 December 2026 on `research/survivor-constraints-2026-12-12`.
The base is main at `7e7fa809a5ff6d4d70744f4e0aa1b261d0bf077d` after PR #46.
One researcher owns this branch and the shared guidance. No other heads are imported.

## Main results

* [Theorems 4 and 5](GAPS.md) give a constructive reduction. After
  an arbitrarily long ascent the two comparison orbits are exactly
  $Z+2$ and $3Z-5$ at the clock where the source reaches $Z$.
  This yields smaller-input mergers for over 35% of the designated
  Mersenne branch parameters and a separate same-$S$ result.
* [Theorem 3](DENSITY.md) bounds **all** early mergers, including those
  with arbitrarily long incoming arms. In the two stress progressions
  less than 0.9% and 2.4% respectively can merge by the exit, in relative
  natural density. Every such merger has at least 21 excess odd steps.
* [Lemma 2 and Theorem 2](LATE.md) control arbitrarily late visits and
  give computable natural densities for each fixed forward word. They
  justify passing from a union of congruences to ordinary integers.
* [Theorem 1](EARLY.md) gives an unbounded source-dependent lower bound.
  [Checks and exact output](CHECKS.md) are part of the proofs.
* [Theorems 6 and 7](SHORTEST.md) give a height-explicit product
  bound and a necessary shortest-word property on every prefix with
  distinct inputs of a hypothetical least counterexample. This is a
  restriction on individual trajectories, independent of density.

[Reproduction commands and verification scope](CHECKS.md) are shared
by all three arguments. These results are research proposals in
[PR #47](https://github.com/vkuncak/collatz/pull/47).

## Decision

Keep the shortcut map $T(2m)=m$, $T(2m+1)=3m+2$, and
$S=20+27\mathbb Z_{\ge0}$. The [global bridge](../../research_report/sections/sufficient_global.tex)
still applies. If any positive orbit fails to reach 1, there is a least such
$x$ in $S$. Every positive integer sharing a future iterate with $x$ also
fails to reach 1. In particular every such member of $S$ is at least $x$.

We now start with **simultaneous restrictions on this one orbit and its
merging ancestors**. A local certificate can exclude a class of candidates.
It is also valuable to prove a uniform constraint on the complement.
Retain the original $x$ across changes of coordinates and repeated visits.
For any merging integer $v$ coprime to 3, its [least dyadic representative](../../research_report/sections/sufficient_arithmetic.tex)
$\pi(v)$ satisfies $x\le\pi(v)\le 2^{17}v$.

The [previous assessment](../strategy-assessment-2026-12-09/README.md)
prioritized a finite early cover of a particular expanding family.
Several developments motivate changing that priority.

* [Exact coverage](../recursive-sufficient-set-2026-12-08/global/EXACT_SOURCE_COVERAGE.md)
  collapses all eligible depths of the EE constructor to one effective
  test. It misses all of $v_3(x-20)=17$.
* The [exit refinements](../../research_report/sections/residual_exits.tex)
  cover a vanishing fraction. Even near-complete coverage can be easy
  once later parity digits are allowed, as the calculation below shows.
* [Fixed-anchor lattice saturation](../../research_report/sections/precision_lattice.tex)
  leaves the source-dependent height implication open.
  [Feature collisions](../../research_report/sections/rewriting_barriers.tex)
  exclude entire classes of strict one-step ranks. Keep these routes paused.

## A quantitative control for the new strategy

Fix $h\ge45$ and either of the two classes $x=20+u3^{17}\pmod{3^{18}}$,
$u=1,2$, with actual prefix $(111100)^h0000011$. Among its $2^{6h}$
binary refinements of another $6h$ steps, the fraction with a smaller
$S$ merger by source time $12h+7$ is at least $1-\exp(-0.03h)$.

**Proof.** By the [exact exit coordinates](../sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md),
$17x+65$ is a positive multiple of $81\cdot64^h$, so $x>64^h$.
Set $A=6h+7$, $a=81/64$ and
$z=T^A(x)=(9/128)a^h(x+65/17)+2135/2176<a^h x$.
For any length $t$ word with $R$ odd inputs, expanding the affine
recurrence gives $T^t(z)\le 3^R(z/2^t+1)$, since the additive terms
after division by $3^R$ are bounded by the geometric sum
$\sum_{i=1}^t2^{-i}<1$. Every iterate stays coprime to 3.
For $t=6h$, choose $0\le j\le17$ with $y=2^j T^t z\in S$. This is
possible since 2 generates the units modulo 27 ($2^9\equiv-1$ and
$2^6\not\equiv1$). If $R\le33h/10$, then
$$
\frac{y}x < 2^{18}3^{7.3h}2^{-12h}<2^{18-0.4h}\le1,
$$
using $3^{73}<2^{116}$. The smaller member $y$ reaches the
endpoint in $j$ halvings, within the stated source clock. Each tail word occurs on
one lift by parity coding and CRT. Under the uniform count on lifts,
$R$ has law $\mathrm{Bin}(6h,1/2)$. Hoeffding's inequality bounds the
upper tail by $\exp(-2(0.3h)^2/(6h))$. $\square$

For example the all-odd continuation is still possible at every depth.
This proof concerns complete refinements. It gives no fresh random
bits to a fixed integer and does not settle the [long-ascent sample](../../research_report/sections/sufficient_ascent.tex).

## What remains

The gap construction leaves an explicit problem with one integer $Z$.
On a class where neither pair has yet merged, retain the three affine
forms and the original residue of the parameter. Seek a transition that
either proves an actual merger or makes a well-founded decrease on the
entire remaining set. The Mersenne parameter is an ordinary integer.
Arbitrary further binary refinements need not represent that integer.
A winning fraction at a larger fixed depth alone is insufficient.

A different approach is to study words all of whose prefixes meet the
optimality conditions in Theorem 7. Determine whether they force
low factor complexity, or whether high complexity produces a strictly
better representative. Repeated laps require separate treatment.

The results above move the general search past the specified exit.
A least counterexample in either progression must have more than
$3.3h$ odd inputs in the next $6h$ steps when $h\ge45$. Determine
what forces a reduction among the remaining high-odd-count words
while retaining the original source and all transfer conditions.
The [finite-complexity argument](../../research_report/sections/paper173_descent.tex)
supplies a conditional route. High complexity alone gives no randomness.

Universal convergence and complete smaller-source coverage remain open.
This component is separate from the frozen report and guide.
