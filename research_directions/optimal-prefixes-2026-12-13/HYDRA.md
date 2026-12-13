# Where could a hydra argument be needed?

A side question following [the finite horizon](README.md).
Can an ordered tree explain termination while the usual drift explains
the speed seen on typical inputs? The two tasks can be separated quite
precisely. We give an executable return map, bound the time in terms
of its visits, and locate the first possible use of a tree rank on
almost all starts. We have **no** decreasing tree assignment for this
map and no evidence that Collatz requires strong ordinal induction.

## The ordered prefix test

Use the shortcut $T$ on the positive integers. Write $h_j(x)$ for
the number of odd inputs among its first $j$ steps from $x$ and
$k(x)=\lfloor\log_2 x\rfloor$. Mark a state $x$ if
$$
 x>32,\qquad 5h_j(x)>3j\quad(1\le j\le k(x)).
$$
Call this set $E$. Equivalently start at score zero, add two at an
odd input and subtract three at an even input. Every nonempty prefix
through $k(x)$ must have **strictly positive** score. Thus 110 and
101 have equal counts but only 110 passes the three-letter test.
The numbers 32 and $3/5$ give simple rational inequalities. They
are choices for this argument.

**Time theorem.** Let $V$ count visits to $E$ with multiplicity among
the first $t$ inputs. If all these inputs exceed 32, then
$$
 t\le \lfloor\log_2(x^{32})\rfloor+33V. \tag{1}
$$
This holds on every finite prefix before reaching the base,
including the step landing in it. It assumes no termination.

Put $b(x)=\lfloor\log_2(x^{32})\rfloor$. At an unmarked start
above 32 take a witnessing length $j\le k(x)$ with $5h_j\le3j$.
On a full such block above the base,
$$
 (T^j x)^{96}
 \le 2^{-96j}(97/32)^{96h_j}x^{96}
 \le 2^{-3j}x^{96},
$$
using $97^{96}\le 32^{96}2^{155}$. Taking cube roots gives
$j+b(T^j x)\le b(x)$. If fewer than $j$ steps remain, their
number is already bounded by $b(x)$. At a marked start take one
step, using $b(Tx)\le b(x)+32$. Induct on the remaining time.
Any visits skipped inside full blocks only increase the allowance
in (1).

**Two consequences.**

* Every positive $x$ hits $[1,32]\cup E$ by time $b(x)$,
  including time zero. Avoidance for $b(x)+1$ inputs contradicts
  (1). From $x\in E$ take one step and scan from $Tx$ for at most
  $b(Tx)$ more steps. Denote the resulting value by $J(x)$.
  This is a total computable map on $E$, distinct from the
  landing and record maps. Its result is either a marked state or
  an already verified base case.
* If the number of marked visits before the base is $O(\log x)$
  on a family, (1) gives logarithmic shortcut time on that family.
  Conversely visits cost at least one step each. A bound on the
  number of visits on **all** finite prefixes would also exclude
  nontermination for that input.

## Where the visits occur on typical trajectories

**Elementary sparsity.** In $[2^k,2^{k+1})$ each length-$k$ parity
word occurs exactly once by binary parity coding. Keeping only the
last inequality in the test bounds the marked fraction by
$$
 q^k,\qquad q=(5/4)(2/3)^{3/5}=2^{H_2(3/5)-1}<1.
$$
Indeed the average weight $(3/2)^{h_k}$ is $(5/4)^k$.
Even a visit at time $i\le k-m$ requires the next $k-i$ bits to
pass the test since $T^i x\ge2^{k-i}$. Summing over $i$ gives a
fraction at most $q^m/(1-q)$ with any such visit, for $1\le m\le k$.

**Consequence of Inselmann's Theorem 1.1.** For each fixed
$0<\epsilon<1$, on a natural-density-one set of starts $n$,
the trajectory reaches $[1,n^\epsilon]$ in $O(\log n)$ steps
**before any marked input is needed**. More precisely every state
above $n^\epsilon$ in the whole time window below is unmarked.

Take $L=\log_2 n$, $\gamma=1-\log_2\sqrt3$ and
$\delta=\epsilon/100$. [Inselmann, version 3](https://arxiv.org/html/2402.03276v3#S1)
gives, simultaneously for all integer $0\le i\le L/\gamma$,
$$
 2^{-\gamma i} n^{1-\delta}
 \le x_i=T^i(n)\le 2^{-\gamma i} n^{1+\delta}
$$
on a natural-density-one set. At the last integer time the upper
bound is at most $2^\gamma n^\delta<n^\epsilon$ for large $n$.
If $x_i>n^\epsilon$, put $r=\lfloor\epsilon L/2\rfloor$.
Then $1\le r\le k(x_i)$ and $i+r\le L/\gamma$ since
$\gamma i<(1+\delta-\epsilon)L$.
A mark at $i$ would imply
$$
 2^{-\gamma r}3^{r/10}
 < \frac{3^{h_r(x_i)}}{2^r}
 \le \frac{x_{i+r}}{x_i}
 \le 2^{-\gamma r}n^{2\delta}.
$$
This is impossible for large $n$ because
$(\epsilon/20)\log_2 3>2\delta$.

This application uses the simultaneous trajectory estimates.
Sparsity of $E$ alone does not imply their conclusion. The first
small state is selected by the dynamics, so one cannot reapply
the typical-start assertion there without a distribution theorem.
There is no conclusion here about almost-all arrival at 1.

## The ordinal part of the task

Suppose a well-founded label decreases from $x\in E$ to $J(x)$
whenever $J(x)>32$. Then Collatz follows. Indeed a nonterminating
path would visit $E$ infinitely often by the deadline and give an
infinite descent. For ordinal labels $\alpha$ on $E$, choose them
positive and give the base label zero. If $z$ is the next marked
or base point including the present one and $d$ is its distance,
then
$$
 \omega\cdot\alpha(z)+d
$$
decreases at **every** shortcut step before the base. An unmarked
step spends one unit of $d$. A marked step lowers the first
component and may reset $d$. This separates ordinary progress
from whatever combinatorial measure might control the returns.

For a [Kirby–Paris hydra](https://doi.org/10.1112/blms/14.4.285)
the standard rooted-tree label sums $\omega^{\alpha(C)}$ over
child trees $C$ using natural sum, equivalently adding in decreasing
exponent order. A cut can replace a branch by many lower-ranked
copies. This explains how the encoded integer might grow on a
decreasing move. It also loses the order of siblings. An ordered
encoding would have to remember positions, for example by giving
left and right subtrees different tags. The hard requirement is to
verify the cut or the ordinal comparison for **each actual return**.
Encoding a hydra battle into selected integers in the opposite
direction would address lower bounds on difficulty.

**An obstruction even with full order.** At $x=2^m-1$, $m\ge6$,
the first $m-1$ bits are ones. Its successor $3\cdot2^{m-1}-1$
has $k=m$ and parity prefix $1^{m-1}0$. Both are marked, so
$J(x)=Tx$. In ordinary binary this inserts a zero,
$1^m\mapsto 10\,1^{m-1}$. In the tested parity word it appends
a zero. Any label nondecreasing under insertion of a digit in
the first representation, or under appending a zero in the
second, fails even on these immediate returns. This includes tree
encodings where insertion can only extend the old tree and the
rank is monotone under that extension. It leaves open encodings
where carries or parsing reorganize the tree. The earlier
[fixed-window obstruction](../shifted-runs-2026-12-12/WINDOW_RANK.md)
concerns different data and different maps.

There is no conflict between a strong worst-case termination proof
and fast behavior on a density-one set. As a toy example, run the
$m$-th encoded hydra only on input $2^m$ and stop immediately
otherwise. A universal assertion over inputs and strategies covers
all battles although at most $1+\lfloor\log_2 X\rfloor$ inputs
through $X$ even start one. For Collatz the existence of a
natural-valued return rank already follows **if** convergence holds,
by taking the least time to 1. Such an existence proof does not
supply an independent ranking algorithm. See the earlier
[distinction between intrinsic height and proof strength](../../collatz_ordinal/ordinals/RESULTS.md).

## Formal scope and examples

In namespace `Collatz.Excursion` the following statements are
verified in Lean 4.37.0-rc1.

* [ExcursionGain](../../lean/Collatz/ExcursionGain.lean) proves
  `contract` by integer powers. [Excursion](../../lean/Collatz/Excursion.lean)
  defines the decidable test and proves `time_bound` and `deadline`.
* [ExcursionRank](../../lean/Collatz/ExcursionRank.lean) proves the
  general first-return reduction for any well-founded relation.
  [ExcursionReturn](../../lean/Collatz/ExcursionReturn.lean) defines
  `jump`, proves `jump_spec`, `criterion` and `nat_iff`, using the
  existing interval proof only to discharge the base through 32.
* [CheckExcursion](../../lean/CheckExcursion.lean) checks
  $63\to95\to91\to103$ under `jump` by kernel reduction.
  The [12 axiom checks](../../lean/excursion_verification.txt)
  use only standard axioms.

With the existing interval artifacts, run in `lean/`

```sh
lake build Collatz.ExcursionReturn
lean --version
lake env lean CheckExcursion.lean
```

The density arguments, explicit ordinal extension and infinite
insertion example are written proofs. The typical-trajectory
statement is an application of the cited theorem. No priority
or proof-theoretic lower bound is claimed.
