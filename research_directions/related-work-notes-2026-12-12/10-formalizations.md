# 10. Other Collatz formalizations and what we use

Reading note, 13 December 2026. The links pin the versions considered.
This is a guide to the mathematical connections. A successful build can
include an explicit assumption or an open problem. For the sources below
we distinguish a paper, an implementation and an independent review.

## How to find the projects

The [Collatz Conjecture Challenge](https://ccchallenge.org/) tracks
formalizations of individual papers. Its [method](https://ccchallenge.org/method)
includes a separate assessment of whether the formalization captures
the paper. On this date the site showed 425 records, 417 in scope,
one accepted paper, 29 papers being formalized, 16 formalizations ready
for audit and none under audit. [Böhm and Sontacchi](https://ccchallenge.org/#BohmSontacchi1978)
had an [implementation](https://github.com/tcosmo/BohmSontacchi1978_lean)
and an [audit report](https://github.com/orgs/ccchallenge-org/discussions/5).
The counts use different units. For instance, the [Tao entry](https://ccchallenge.org/#Tao2022)
listed three submitted formalizations.

Ralf Stephan’s [Collatz Map Basics](https://github.com/rwst/Collatz-Map-Basics/tree/96e063fde9f5153a492a809e9ebce3c235a73d20) has a
[blueprint](https://rwst.github.io/Collatz-Map-Basics/). The wider
[lean-code collection](https://github.com/rwst/lean-code/tree/a58c1a4348607997c806bb619a392954c693a358) explains how its corpus records cited
inputs alongside proofs. The six library targets below built together
at the linked revision. We compare mathematical scope without certifying
their dependencies. Our [core Lean project](../../lean/README.md) uses
natural numbers and keeps [Mathlib](../../lean-mathlib/README.md) separate.

## What to borrow

**Parity and cycles.** [CC](https://github.com/rwst/lean-code/tree/a58c1a4348607997c806bb619a392954c693a358/CC) includes parity coding and
first descent. The finite bijection of [Terras](https://doi.org/10.4064/aa-30-3-241-252)
and [Everett](https://doi.org/10.1016/0001-8708(77)90087-1) lets us vary
a start by $2^t m$ while keeping all $t$ parities. Our
[`walk_lift`](../../lean/Collatz/Lift.lean) gives the displacement of the
endpoint. [BL](https://github.com/rwst/lean-code/tree/a58c1a4348607997c806bb619a392954c693a358/BL) goes on to the 2-adic coding in
[Bernstein and Lagarias](https://doi.org/10.4153/CJM-1996-060-x).
The shortcut shifts the parity code. Their Theorem 3.1 follows cycles
of a different map, the inverse coding permutation on finite quotients.

[Böhm and Sontacchi, Propositions 4–5](https://geodesic.mathdoc.fr/item/RLINA_1978_8_64_3_a1/)
give the integer cycle equation. [L90](https://github.com/rwst/lean-code/tree/a58c1a4348607997c806bb619a392954c693a358/L90) follows
[Lagarias, §2](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf)
on rationals with odd denominator. Take the word $110$.
[Stérin and Woods, Example 47 of the expanded paper](https://arxiv.org/abs/2007.06979v4)
exhibit its negative cycle through $-5$. Subtract that fixed point from
the three-step formula to get $8(T^3x+5)=9(x+5)$. This turns an
infinite rational itinerary into a prescription for arbitrarily long
finite *positive* ones. See [`Spread.repeat_block`](../../lean/Collatz/ReturnChain.lean)
and the [extra conditions for a shared return](../unequal-returns-2026-12-13/README.md).
The finite construction does not require the full 2-adic theory.

**Digits.** [EVG25](https://github.com/rwst/lean-code/tree/a58c1a4348607997c806bb619a392954c693a358/EVG25) studies the representation of
[Eliahou and Verger-Gaugry](https://doi.org/10.5802/crmath.662).
Their Corollary 8 handles an odd shortcut. For the even case their
[Question 20](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.5802/crmath.662.pdf)
([arXiv Question 4.4](https://arxiv.org/abs/2504.13716v1)) suggests the
[worked example](../../guide/formalizations.md) and
[Lean results](../../lean/Collatz/RationalDigits.lean).
Use the rational bases of [Akiyama, Frougny and Sakarovitch](https://doi.org/10.1007/s11856-008-1056-4)
and reverse the carry rule of [Marsault and Sakarovitch, Definition 16](https://arxiv.org/abs/1208.5412v2)
on doubled digits. The [report supplement](../../research_report/rational_digits.md)
covers the immediate-output lower bound and the precise effect of a whole
parity word. The paper’s auxiliary map $U$ takes an even $n$ to $(3n+2)/2$.
Its digit statistics cannot simply be substituted for those of $T$.
See [Andrieu, Eliahou and Vivion, §3.3](https://arxiv.org/abs/2510.11723v2).

**Descent.** [RT](https://github.com/rwst/lean-code/tree/a58c1a4348607997c806bb619a392954c693a358/RT) concerns
[Rozier and Terracol](https://arxiv.org/abs/2502.00948v5). For a
parity word with $h$ odd inputs in $t$ steps, keep $3^h/2^t$ separate
from the positive correction when $h>0$. Theorem 3.2 converts a failure
of descent from $n\ge2$ into infinitely many paradoxical segments at
starts $2^k n$. This suggests checking whether the obstruction survives
a change of clock. Our [conditional comparison through 32 returns](05-returns.md)
concerns just the return clock.

**Ranking.** [SRS](https://github.com/rwst/lean-code/tree/a58c1a4348607997c806bb619a392954c693a358/SRS) follows the rewriting approach of
[Yolcu, Aaronson and Heule](https://arxiv.org/abs/2105.14697v3).
Their §2.1 on relative termination gives a useful proof obligation.
Once a label never increases and drops strictly on some transitions,
those transitions occur only finitely often. Our
[application to arithmetic returns](../optimal-prefixes-2026-12-13/RANKING.md)
tracks what survives on the remaining paths. A proof for each rule in
isolation would miss the interactions.

## Two density results

* Trevor Morris’s [tao-collatz](https://github.com/gotrevor/tao-collatz/tree/907302e6dcf796ad64261d668b18b12fecdd7096) covers
  [Tao, Theorems 1.3 and 3.1](https://arxiv.org/abs/1909.03562v7).
  For every $f$ tending to infinity, the orbit minimum is below $f(n)$
  for logarithmic density one of the starts $n$.
  [Project checks](https://github.com/gotrevor/tao-collatz/actions/runs/46301811717).
* Omar Javier Said Duran’s [gao-palomar](https://github.com/theswordofthemorning/gao-palomar/tree/ff098740e4afc40ea1509d623134d17564ed9b31) and
  [companion preprint, Theorems A and B](https://doi.org/10.5281/zenodo.23003524)
  address a conjecture from [Gao’s paper](https://doi.org/10.1016/0012-365X(93)90240-T).
  For the original paper we used the [zbMATH review](https://zbmath.org/179604)
  and [Lagarias, entry 68](https://arxiv.org/abs/math/0309224).
  The latter formulation asks for simultaneous meeting of $n,n+1$
  within $\log_2 n$ **ordinary** steps for natural density one of $n$.
  Gao’s coalescence also counts halvings and excludes passing through 1.
  The [project checks](https://github.com/theswordofthemorning/gao-palomar/actions/runs/48691290818)
  passed the build and theorem comparison. The documentation job failed.

An orbit minimum, a meeting and a first return to the same marked class
are three different events. Neither density statement settles what one
particular exceptional orbit does.

## Two other projects that inform the period bound

[Justin Alick](https://github.com/justinalick/collatz-m-cycles-101-lean/tree/d18959450f9acb5c0fa8c54310bc799a636d7db4)
works with consecutive odd runs from local minima. [Lee Marshall’s
archived extension](https://doi.org/10.5281/zenodo.24425005)
explains the [chain of overlapping estimates](https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/METHOD.md).
Our [cycle comparison](../landing-period-2026-12-13/PERIOD.md) adapts
the idea of constraining growth over several runs. The segments run
between section visits and can contain many local minima. A low-bit
test can restart at any intermediate point as soon as enough visits
have occurred and the potential is small enough.

Marshall’s [`effMeasure100`](https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/Gelfond/Main.lean#L20-L63)
gives an alternative to Rhin for the large-period reduction. At least
$10^{100}$ odd steps are needed to apply this version. A separate
Farey comparison handles the entire middle range. The [local port](../../lean-mathlib/CollatzAnalysis/Gelfond/README.md)
replays the five relevant modules through L10, with the original
license and notice. [The deduction for landings](../../lean-mathlib/CollatzAnalysis/LandingLog.lean)
is new to this project. We did not rebuild either full development
or use their numerical lower bounds on local minima as assumptions.
