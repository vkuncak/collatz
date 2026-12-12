# How many residue classes are needed at large depths?

The nested tests in [SPARSE.md](SPARSE.md) retain a vanishing fraction
of the indices. Can one keep a bounded *number* of classes using the
same residue graph method? Here we determine the exponential rate.

For $d\ge3$ consider the graph of [GRAPH.md](GRAPH.md) modulo
$M=3^{d+3}$. The edges have labels 0 or 1 and take $u$ to
$(3^b u+b)/2$ modulo $M$. We can mark only vertices $20+27k$,
with $k$ taken modulo $3^d$. Let $N_d$ be the smallest number of
marks meeting every closed walk with both labels and multiplier
$3^o/2^g>1$, with $g$ its length and $o$ its number of ones.

**Theorem.** For $\kappa=\log_2 3$ put

$$
 \beta=\frac{\kappa^\kappa}{(\kappa-1)^{\kappa-1}}
 =2.83951373\ldots,\qquad
 \theta=\log_3\beta=0.949955527\ldots .
$$

Then

$$
 \lim_{d\to\infty}N_d^{1/d}=\beta .
$$

The upper bound can be achieved to exponential order with a **nested**
family of $O(\beta^d/\sqrt d)$ classes that also captures every actual
positive nonconverging trajectory infinitely often. The lower bound
concerns the graph criterion alone. Its witnesses have negative
rational fixed points. They do not show that a positive integer
counterexample exists or that another proof must use as many classes.

## 1. An exponential family of disjoint obstructions

Fix an integer $a\ge2$ and set $L=\lfloor\kappa a\rfloor>a$.
Concatenate $b$ arbitrary blocks, each of length $L$ with exactly
$a$ ones. Every resulting word has $g=Lb$ letters, $o=ab$ ones,
and multiplier above one. Each prefix of **any rotation** has
logarithmic multiplier at least $-2L$ in base two. Whole blocks
contribute positively and at most two partial blocks remain.

For one such rotation $w$ the composition is
$(3^o x+B_w)/2^g$. With $o_i$ the number of ones strictly before
letter $i$, starting at index 0,

$$
 B_w=\sum_{i:w_i=1}2^i 3^{o-o_i-1}
 \le g\,3^o 2^{2L}.
$$

Take $b=\lfloor(d-2\log_3 d)/a\rfloor$. For fixed $a$ and
sufficiently large $d$ we have $b>0$ and $0<B_w<M$, since
$g<2d$ and $3^o\le3^d/d^2$.

Each word gives a closed walk by starting at the residue of its
rational fixed point $B_w/(2^g-3^o)$. The common denominator is
odd and invertible modulo $M$. Points along the walk are the fixed
points of the rotated words, by composing in cyclic order. If two
walks meet then two of these numerators agree modulo $M$, and hence
agree as integers.

The corresponding rational point determines the word uniquely.
Indeed the denominator is odd, so reduce the equation
$2^g x=3^o x+B_w$ modulo two to recover $w_0$. Applying that branch
leaves an odd denominator. Continue with the rotated word. Thus
walks from distinct rotation classes are vertex disjoint. There are
at least $\binom La^b/g$ such classes, and all their walks must meet
the marked set. This gives

$$
 \liminf_{d\to\infty}N_d^{1/d}\ge\binom La^{1/a}.
$$

Letting $a\to\infty$ gives $\beta$ by Stirling's formula.

## 2. A matching cover from the last odd steps

Use the six residue classes $R$ modulo 729 from [SPARSE.md](SPARSE.md).
Every mixed expanding walk projects to a walk meeting $R$, by
[the six-class graph certificate](GRAPH.md). Extend the word periodically
in both directions. Give each step score $\kappa b-1$. Among the
$R$ visits of one period select one with maximal cumulative score
measured from the beginning of that period. Its score dominates
every earlier $R$ visit, because each full period adds a positive
amount. The endpoint depends only on this walk and the projection
modulo 729, so one endpoint works at every lower depth.

Every suffix ending at this visit has score at least $-9$.
Indeed, between two $R$ visits the running product of linear
multipliers from the first visit to any intermediate position
before or at the first entry to 728 or 364 is at most
$2\cdot516/4<2^9$. Allow 2 for the departure step, then telescope
the weights in [GRAPH.md](GRAPH.md), between 4 and 516. The same
bound holds throughout an interval without such an entry. From
728 or 364 the remaining score to the next $R$ visit is at least
$-2$, by the compulsory exit. Applying these bounds to the interval
containing the start of the suffix proves the claim.

Take $h=d+3$. The suffix starting at the $h$th latest odd step has
length at most $\kappa h+9$. Its endpoint modulo $3^h=M$ is determined
by its word. The number of possibilities is at most

$$
 \binom{\lfloor\kappa h+9\rfloor}{h}
      = O(\beta^h/\sqrt h)
$$

by the same first-letter count as in [SPARSE.md](SPARSE.md) and
Stirling's formula. Keep all such endpoints in $R$. This proves
the upper bound for $N_d$, hence the claimed limit.

## 3. Control of the additive corrections for positive integers

A projected expanding walk and an actual positive cycle require
different arguments. In fact the latter has multiplier below one.
We show how to cover both at the same asymptotic cost.

We use the following elementary version of the repository's
[uniform orbit sparsity estimate](../orbit-code-separation/UNIFORM_ORBIT_SPARSITY.md).
For all the distinct values $n$ of a trajectory with no repetitions,
or of a single periodic orbit,

$$
 \sum_n 1/n<180 .
$$

To see this, work on $[2^r,2^{r+1})$ and look ahead $r$ steps.
The map $T^r$ is injective on the chosen trajectory or cycle.
Values with at most $3r/5$ odd steps have
$T^r n\le3\cdot3^{3r/5}$, by
$T^r n\le3^{o_r}(n+2^r-1)/2^r$. The numerator offset bound follows
by summing $2^i3^{o_r}$ over $i<r$. Hence at most
$3\cdot3^{3r/5}$ values of the first kind occur. The remaining
values number at most
$(5/2)^r/(3/2)^{3r/5}$ by weighting parity words by $(3/2)^{o_r}$.
Each word occurs at most once in that block because it determines
one residue modulo $2^r$. Divide both counts by $2^r$ and sum.
The two geometric ratios $3^{3/5}/2$ and $(5/4)/(3/2)^{3/5}$
are respectively below $0.97$ and $0.985$, as can be checked by
fifth powers. This gives the asserted bound.

Thus on any segment using distinct inputs of such an orbit,

$$
 \prod_{n\ \mathrm{odd}}(1+1/(3n))\le
 \exp\left(\tfrac13\sum_n 1/n\right)<2^{100}.
$$

For an unbounded trajectory without repetitions take successive
records of the **actual value** at visits to $R$. There are infinitely
many since the visits are infinite and their values are distinct.
For an eventual nontrivial cycle take a maximum among its $R$ visits
and work on the cycle with its periodic past. In each case let $y$
be the selected value. From the first $R$ visit under consideration
up to $y$, every earlier input is at most $2^9y$. This follows
from the same weight argument as in Section 2 using the actual ratios
$T(n)/n$, with the bound 2 on departure. From the exceptional
residues the remaining ratio to the following $R$ visit is at least
$1/4$.

If there are $h$ prior odd inputs available, consider the suffix
starting at the $h$th latest one. With distinct inputs, writing $u$
for its start and $g$ for its length gives

$$
 2^g=3^h(u/y)\prod_{n\ \mathrm{odd}}(1+1/(3n))
       \le 2^{109}3^h.
$$

If an input repeats in the suffix on the cycle, one least period has
$o\le h$ odd steps. It uses distinct inputs, so its length $p$
satisfies $2^p\le 2^{100}3^o$. For the cycle we may always take
a sufficiently long past. On an unbounded orbit sufficiently late
record visits have the necessary history for any fixed $h$.

## 4. An explicit nested refinement

At depth $d$ retain only $R$ residues, taking the union of the following
two finite lists, with $h=d+3$.

* Endpoints modulo $3^h$ of words beginning with 1, with $h$ ones
  and $2^g\le2^{109}3^h$. Compute them as $B_w/2^g\bmod 3^h$.
* Residues of positive integer fixed points $B_w/(2^p-3^o)$ of words
  with $1\le o\le h$ and $2^p\le2^{100}3^o$. Nonintegral and
  nonpositive candidates can be discarded.

Read the endpoints as indices by subtracting 20 and dividing by 27.
The first list has $O(\beta^h/\sqrt h)$ entries by Section 2 with
a different constant. For the second, the number of oriented words
with $o$ ones is at most
$\binom{\lfloor\kappa o+100\rfloor+1}{o+1}$ by summation over
the length. This has order $O(\beta^o/\sqrt o)$, and summing
geometrically up through $h$ gives the same upper bound.

Intersect with the lifts of these tests at all lower depths down to 3
to enforce nesting. The same selected endpoint passes every required
test in Sections 2 and 3. One can also intersect with the practical
$A_d$ in [SPARSE.md](SPARSE.md). Indeed the chosen actual maxima are
score records for the practical test by its inequality (1). For a
projected walk every suffix from an earlier $R$ visit with nonnegative
$\kappa$ score also has nonnegative score at $317/200$. The potential
argument (2) of that note then applies to the mixed periodic walk as
well. Units suffice because a mixed closed walk contains an odd step.

The adaptive choice $D(k)$ from that note still works. The extra six
odd steps required for the longer suffix compared with $A_d$ are
available eventually on an unbounded orbit since $\log_3 2<1$.
For a cycle the same maximizing visit passes every depth. Summing
over ternary size intervals as in [SPARSE.md](SPARSE.md) gives the
stronger uniform count $O(X^\theta/\sqrt{\log(2X)})$ on intervals of
$X$ indices. The generous constants in this proof are for the
asymptotic statement. Use the small-integer test from that note for
the practical finite tables.

No lower bound on the number of actual counterexamples follows from
the projected walks, and no upper bound on cycle length is used.
