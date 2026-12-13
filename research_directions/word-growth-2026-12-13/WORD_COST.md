# Charging the correction of a word with any number of visits

Keep the shortcut convention, $w$ the word of input parities,
$t=|w|$, $h$ its odd count, $x$ a start, $y=T^t x$. Write
$$
 2^t(y+1)=3^h(x+1)+C(w).
$$
For a fixed $d\ge0$, let $\mu_d(N)$ be the minimum sum of bit
costs $\lceil\log_2 c_i\rceil$ over representations of $N$ as a
sum of at most $d+1$ **positive** terms $2^{a_i}3^{b_i}c_i$.
Here $a_i,b_i$ are nonnegative integers. The empty representation
costs zero and is available only for $N=0$.

## The unrestricted-time theorem

Fix $d,e$ and any positive integer $r$. Beyond a cutoff on
$\max(x,t)$, every word realized at $x<2^k$ satisfies
$$
 \boxed{rt\le r\big(\mu_d(x)+\mu_e(C(w))\big)+k+2t.}
$$
The number of visits and the number of falls are both unrestricted.
All cutoff statements here use [the indicated form of the Subspace
Theorem](SPARSE.md#why-the-very-small-term-matters) and are ineffective.

**Proof.** Take minimum representations, add the distinguished
term 1 to the expansion of $x$, and multiply all those terms
by $3^h$. Append the terms for $C(w)$. All terms are positive.
The whole sum is divisible by $2^t$ by
[the exact word criterion](../../lean/Collatz/Coordinated.lean).
It is greater than $x$, at least $2^t$ and at most
$(x+1)3^t\le 2^{k+2t}$. The upper bound follows directly from
$3^h+C(w)\le3^t$, proved by removing the first letter.
Apply `sum_budget` to this sum. The distinguished term is $3^h$,
with cost zero. This proves the displayed estimate.

In particular, for any fixed $d$ and all sufficiently large $t$,
$$
 \mu_d(C(w))\ge t-k-(k+2t)/r,
$$
since $x$ itself costs at most $k$ bits. A word lasting at least
twice the initial bit length has correction cost at least $t/4$
for all sufficiently large $t$, by taking $r=12$.

## Consequence for the fixed-power search

Let $t=k+3n$, $k\le4500n$. For each fixed $d$ and $s>0$ an integer,
$$
 (3s-1)n\le s\mu_d(C(w))
$$
for all sufficiently large $n$. Just take $r=13506s$ since
$k+2t\le13506n$. Even using arbitrarily many visits, a word in
this range needs at least $(3-o(1))n$ bits of cofactor cost for
every fixed term budget. A cheap start increases the required
cost of the correction further.

**Cover theorem.** Additionally suppose there are at most $n$ falls.
Fix a bound $M$ on the number of disjoint intervals covering all the
fall positions. For all sufficiently large $n$, **every** such
cover includes more than $1.26n$ rises.

To prove this, group the letters into at most $M$ consecutive
blocks, placing one covering interval in each block. The letters
outside the intervals are all rises. Empty intervals can be added
if needed. Write $f_i,h_i$ for the counts of falls and rises within
the chosen interval in block $i$.

Trimming initial and final rises only strips powers of two and three
from a block correction. More precisely
$C(1^a u1^b)=2^a3^b C(u)$ and
$C(u)+3^{h_i}\le2^{f_i}3^{h_i}$. The latter follows by induction,
as for the [fixed-time envelope](README.md). Thus one term suffices
at cost at most $f_i+\lceil317h_i/200\rceil$, using $3^{200}<2^{317}$.
An empty correction needs no term. On concatenating the blocks use
$$
 C(uv)=3^{h(v)} C(u)+2^{|u|} C(v)
$$
to keep every term at no extra cost. With $H=\sum h_i$ we get
$$
 200\mu_M(C(w))\le200n+317H+199M .
$$
The indexing uses a spare term for the empty tail. Combining
with $s=1000$ and $n>1000M$ gives $50H>63n$.

The constants deliberately leave room for elementary integer
verification. Using the logarithm directly gives
$H\ge (2/\log_2 3-o(1))n$.
The result applies to successful candidates in the
[linear regime](README.md#how-short-must-the-start-be).
It excludes putting almost all rises in a bounded number of runs
while clustering the falls into short pieces. It leaves open
many well-spaced climbs. It places no lower bound on the number
of visits by itself.

## A recursive cost with a proof of minimality

For a single positive term $N$, remove all powers of two and
three and round the logarithm of the remaining cofactor up.
Call this $p(N)$, with $p(0)=0$. Then
$$
 \mu_0(N)=p(N),\quad
 \mu_{d+1}(N)=\min\left(\{p(N)\}\cup
   \{p(i)+\mu_d(N-i):1\le i<N\}\right).
$$
For example, $\mu_0(104)=4$ since the cofactor is 13, while
$\mu_1(104)=0$ since $104=2^5\cdot3+2^3$.
For nonempty sums choose the first term, then recurse on the
remaining terms. This proves both attainability and optimality.
The direct recursion takes time exponential in the bit length
even to try every first split. One can reuse a table of smaller
minima, or bound the cost above by constructing particular sums.

For the word price $P_d(w)=\mu_d(C(w))$ we have
$$
 P_{d+e+1}(uv)\le P_d(u)+P_e(v).
$$
Hence any fixed number of certificates can be combined, regardless
of the sizes of the powers in the concatenation identity. This
price and the [additive parity score](README.md#an-exact-threshold)
answer different questions. The parity score certifies sufficient
growth for a word at a small start. The price gives a necessary test
for such a start to realize it. A high price alone gives no witness.
The term budgets have to be fixed before the cutoff. Allowing one
free term for every fall would always make the price zero.

## Checked statements

* [DigitCost.lean](../../lean/Collatz/DigitCost.lean) proves the
  exact minimum, scaling and addition. See [fourteen checks](../../lean/digit_cost_verification.txt).
* [WordCost.lean](../../lean/Collatz/WordCost.lean) proves the
  compositional inequality and the cover upper bound.
  See [nine checks](../../lean/word_cost_verification.txt).
* [Words.lean](../../lean-mathlib/CollatzAnalysis/Words.lean)
  proves `word_budget`, `correction_budget`, `linear_price`,
  `cover_needs_rises` and `late_price`, assuming `SubspaceHeight`.
  It also proves `minimum_start` for the earlier bounded-visit result.
  See [the types and checks](../../lean-mathlib/verification.txt).

The representation uses the standard idea of sums of products of
powers of two and three. The application here is to the cofactor
cost of the actual shifted Collatz correction. This is a necessary
condition on each word. It does not equate an asymptotic cutoff
with a computable decision rule for any individual example.

## Double-base representations in the literature

The zero-cost case is the positive double-base number system, as
in [Dimitrov, Jullien and Miller (1999)](https://doi.org/10.1109/12.805158).
[Dimitrov and Howe (2011)](https://arxiv.org/pdf/1001.4133),
introduction and Theorem 1.1, consider signed $\{2,3\}$-integers
and minimize the number of summands, called the span. They recall
the $O(\log N/\log\log N)$ upper bound and obtain infinitely many
integers of span greater than a constant times
$\log N/(\log\log N\log\log\log N)$. They distinguish the earlier
positive version explicitly. We fix the number of positive terms
and allow arbitrary cofactors at a logarithmic cost. The sign
restriction is essential to the exceptional-relation elimination.
The point of the present application is to couple the two minima
for a start and its word, including the cover constraint above.
