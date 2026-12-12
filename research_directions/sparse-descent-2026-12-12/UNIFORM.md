# A recurrent subset below the entropy exponent on every interval

The [seed construction](RECURRENT.md) gives a short wait and an
initial-interval estimate. A different test gives **uniform** sparsity,
using past histories at two possible rates of growth. It is designed
for a counting theorem, with very large search depths.

Let $\mathcal A$ be the [adaptive landing set](../index-restrictions-2026-12-12/SPARSE.md).
Write $\theta=H_2(\log_3 2)$, $K=10^{11}$ and $\eta=1/K$.

**Theorem.** There is a decidable $\mathcal U\subseteq\mathcal A$
visited infinitely often by every $F$-orbit avoiding zero, with

$$
 \#(\mathcal U\cap[a,a+H))=O(H^{\theta-10^{-12}})
 \qquad (H\ge1).
$$

The constant is independent of $a$, but ineffective. As a result the
first positive return to this set or zero is computable and preserves
convergence. We do not give it the waiting bound for the other test.
This improves a candidate-set exponent, without any bound on the
length of a possible cycle. It imposes more than a projected graph
test on expanding rational walks, so the graph lower bound in
[the exponent study](../index-restrictions-2026-12-12/EXPONENT.md)
does not obstruct it.

## Definition

Require $k\in\mathcal A$ and put $y=27k+20$, $J=K\lceil\log_4 y\rceil$
and $h=\lfloor\log_3 y\rfloor$. In a backward history of positive
integers starting at $y$ let $m_i$ be the number of odd predecessors
among the first $i$ steps, $r_i=2^i/3^{m_i}$. Accept any of these tests.

1. $T^j y=y$ for some $1\le j\le J$.
2. There is a backward history of length $J$ with $r_i\le2^{109}$
   at every step.
3. There is a backward history through the $h$th odd predecessor with
   $r_i\le2^{109-\eta i}$ at every step up to and including that one.

These are finite tests. In the third test one needs fewer than
$110+2h$ steps since $(1+\eta)i\le109+m_i\log_2 3$.
All comparisons can use integer powers after clearing $K$.
Each positive integer has at most two shortcut predecessors.

## Counting

It suffices to count $y$ in intervals of length $H$, since the coordinate
change from indices costs only a fixed factor of 27. The first set is
contained in all periodic points. On their union every $T^j$ is
injective, by going forward to a common multiple of the two periods
at least $j$. The [image theorem](IMAGES.md) therefore gives
$O(H^{\theta-10^{-10}})$. For the second set use the
[long-history bound](entropy/SLOW.md) with the same exponent.

For the third, restrict first to $y\ge H\ge3$ and put
$n=\lfloor\log_3 H\rfloor$. Truncate at the $n$th odd predecessor.
With $\kappa=\log_2 3$ its length is at most
$L=\lfloor(\kappa n+109)/(1+\eta)\rfloor$.
Each forward word with $n$ odd steps determines one endpoint modulo
$3^n$, hence at most three candidates in the interval.
Put $w=1/(\kappa-1)>1$. The number of words of all these lengths is

$$
 \le w^{-n}\sum_{i=0}^L(1+w)^i
 =O\left(3^{\theta n}(1+w)^{-\kappa n\eta/(1+\eta)}\right),
$$

using $(1+w)^\kappa/w=3^\theta$. The exponent saving in $H$
is $\log_2(1+w)\eta/(1+\eta)>10^{-12}$. For $y<H$, sum the same
bound over consecutive dyadic shells. This proves the uniform count.

## Why actual orbits visit

Let $R$ denote the six shortcut residues modulo 729. Begin time at
a first visit to $R$ on an orbit avoiding one. Write $x_t=T^t x_0$.
There are infinitely many $R$ visits by the six-class theorem.

We use two estimates proved in Sections 2–3 of
[the exponent study](../index-restrictions-2026-12-12/EXPONENT.md).
The product of $1+1/(3u)$ over the odd inputs of any segment using
distinct inputs on a nonrepeating trajectory or entirely on a single cycle is below $2^{100}$.
Between consecutive $R$ visits, up to the first entry at residue
728 or 364, the value is at most $2^9$ times the preceding visit.
Indeed allow a factor 2 for departure and telescope the rank weights
from 4 to 516. From 728 or 364 the rest is a run of odd steps and at
most two halvings up to the next visit.

Take $\lambda=0$ or $\eta$. At an $R$ visit $t$ setting a record
for $\log_2 x_t-\lambda t$ among $R$ visits, every $0\le i\le t$
satisfies

$$
 x_{t-i}/x_t\le2^{9-\lambda i}.
$$

To see this, a point before the exceptional residues is controlled by
the preceding visit, whose time is at most $t-i$. For a point in the
exceptional part use the following visit. Over $l$ remaining steps
the ratio of that point to the visit is at most
$4(2/3)^{\max(0,l-2)}\le 2^{9-\lambda l}$. Combine with the
record inequality for the following visit. Thus on every suffix of
distinct inputs the exact multiplier identity gives

$$
 r_i=(x_{t-i}/x_t)\prod_{u\ {\rm odd\ input\ of\ suffix}}(1+1/(3u))
 \le 2^{109-\lambda i}.
$$

Such a record is also a record of $317o_t-200t$ at $R$ visits,
since the actual value is a record and inequality (1) of
[the practical test](../index-restrictions-2026-12-12/SPARSE.md)
applies to every suffix on this orbit. Sufficiently late such visits
therefore pass $\mathcal A$. In fact $x_t\le2^{o_t}x_0$ and
$o_t\to\infty$, so eventually $h\le o_t$ too.

* On a nonrepeating orbit, if $\log_2 x_t-\eta t$ is unbounded
  above at the visits, take successive records with $\lambda=\eta$.
  All sufficiently late ones pass test 3.
* Otherwise $\log_2 x_t\le\eta t+C$ at the visits. For all large
  $t$, $K\lceil\log_4 x_t\rceil\le t/2+O_C(K)\le t$. Actual
  record values among the visits occur infinitely often since the
  values are distinct. Take $\lambda=0$ and apply test 2.
* On an eventual cycle take a maximum among its $R$ visits.
  Each occurrence sufficiently far into the cyclic part passes
  $\mathcal A$ by starting the proof on that part. If the least
  period is at most $J$ use test 1. Otherwise the last $J$ inputs
  are distinct, so test 2 holds with $\lambda=0$.

This handles every tail. The simultaneous tests use the same visit,
so the conclusion holds inside the original adaptive set.
