# Inverse competition at equal record depth

Start from the shortcut map $T$, with the compulsory halving included
in every odd step. At $x=9n-1$, let $P(n)$ give the next index when
the count of odd inputs first exceeds the count of even inputs.
Return zero if 1 is reached first, and set $P(0)=0$.
See [the record proof](../shifted-runs-2026-12-12/RECORD.md).
This is a different clock from the first landing on $27k+20$.

## The question

Can every positive $n$ be beaten at some depth? More precisely,

$$
 \forall n>0\ \exists k>0:\quad
 P^k(n)=0\quad\text{or}\quad
 \exists\,0<m<n,\quad P^k(m)=P^k(n).
$$

A competitor need not use the same number of shortcut steps.
For instance

$$
 \begin{array}{rcrcrcr}
 52&\to&78&\to&117&\to&99\\
 39&\to&44&\to&66&\to&99 .
 \end{array}
$$

From the physical starts 467 and 350 the words 1100 and 01 already
meet at 263 with balance zero. Three subsequent odd inputs reach
890. The top row never drops below 52. In fact its corresponding
original start 207 has only larger subsequent shortcut values
through 890. The smaller source is enough for induction.

Write $K_k$ for the positive inputs with positive $k$-th record
having no smaller input with that same record. A loss is permanent,
so $K_{k+1}\subseteq K_k$. Emptiness of their intersection is
equivalent to Collatz. Every least failing index would survive
all depths, and a surviving index cannot terminate. Every finite
level contains **all positive multiples of $2^k$**, since they
attain the largest possible ratio $(3/2)^k$.

[Competition.lean](../../lean/Collatz/Competition.lean) checks
these facts, including $52\in K_2\setminus K_3$ and $39\in K_3$.
The key declarations in `Collatz.Record` are `K.nested`,
`intersection_empty_iff`, `K.multiple` and `strict_at_three`.

## Why revisit this reduction?

* A descent proof must tolerate [arbitrary finite growth](../shifted-runs-2026-12-12/PASSAGE.md).
  A smaller competitor can merge even when all sampled values grow.
* [Equal digit profiles](../shifted-runs-2026-12-12/WINDOW_RANK.md)
  defeat every ordinal rank built from a fixed window of counts.
  The inverse equations use the actual order of the letters.
* A shrinking population can still contain a fixed positive integer.
  Consequently increasing the depth and refining the density do not
  settle the proposed criterion. Study what staying least at **all**
  depths requires of a single path.

The original inverse coordinate $Y=2^b x$ from [the strip argument](../shifted-runs-2026-12-12/STRIP.md)
turns a reversed block into $(4Y-2^c)/3$. At a common endpoint
we compare the actual incoming path with other integral choices
of the exponents. A promising way to use this is to force an
ordered constraint on the surviving sequences, then test whether
the [complexity window](../shifted-runs-2026-12-12/WINDOW.md)
can operate beyond the bit length of the specified input.

## First checkpoint — the sharp strip

The previous all-depth proof bounded the excess of evens by 17.
For **every** $n\in K_k$ the sharp bound is **one**. If the balance
ever reaches $-2$, the next return to zero ends with two odd inputs
and lands at another section point. The whole balanced prefix has
contracted the shifted value. Restarting there preserves the first
hit of $k$, even if earlier records were already set. This is a
strictly smaller competitor. The first bit from $n=7$ shows
sharpness since $P(7)=8$ and $I(8)=7$.

[StripOne.lean](../../lean/Collatz/StripOne.lean) proves
`balanced_meeting`, `K.no_balanced`, `K.strip_one` and
`survives_strip_one`. The earlier fair-walk argument now gives
$d(K_k)\le2/(k+2)$, though the earlier exponential estimate is
stronger eventually.

For the least shortcut failure $m=4n-1$ we have $T^2 m=9n-1$.
Each prefix from $m$ stays at or above $m$. Odd inputs multiply
the shifted value by $3/2$ and even inputs by at most $3/5$, so
two excess even inputs from $9n-1$ would give a factor at most
$(9/4)(3/5)^2<1$ relative to $m+1$. The stronger formal calculation
uses the small verified interval to bound each odd multiplier.
For $o$ odd inputs among $t$ steps from $9n-1$ it gives

$$
 200(t+2)\le317(o+2).
$$

Only the first step can have negative balance. The first record
word must be 1 or 011. [Deficit.lean](../../lean/Collatz/Deficit.lean)
checks `minimum_score`, `minimum_deficit`, `minimum_first_record`
and `minimum_projects`. This shows why the deficit bound alone is
unlikely to exclude a least failure.

## Relation to previous work

Smaller-source mergers, parity coding and the order of inverse
words are established tools. Compare
[Monks et al.](https://arxiv.org/pdf/1204.3904v2),
[Stérin](https://arxiv.org/pdf/1907.00775v4),
[the affine coalescence study](../affine-coalescence-2026-12-12/README.md)
and [the verification comparison](../certified-prefix-2026-12-12/BARINA.md).
The additional constraint is equality of the two *first* hits of
the same balance, even when their shortcut clocks differ. The
induction principle itself is elementary. We make no claim of priority.

From `lean/` use `lake build Collatz.StripOne Collatz.Deficit`.
These incremental builds use the existing project and Lean 4.37.0-rc1.
No absolute interval was recomputed. The universal criterion remains open.

## Second checkpoint — strictness and a limit of the method

**At every depth the test eliminates a whole progression by a positive
collision.** For any $k\ge0$ put $a=k+2$ and take positive $t,s$
with $s$ even and $3^a t+2^a-1=4^a s$. Such pairs exist arbitrarily
far out by binary lifting, and adding $(2\cdot4^a,2\cdot3^a)$ gives
another. Set $n=2^k t$, $m=2^k s$. Both attain maximal growth for
$k$ records, with $m<n$. At that depth the physical values are
$2^a(2^a s-1)$ and $3^a s-1$. The first reaches the second by
$0^a1^a$ without setting a higher record. The next odd step is
common. Since $2^{k+1}\mid m$, it is a least source at depth
$k+1$. In particular

$$
 d(K_k\setminus K_{k+1})\ge 2^{-3k-5}.
$$

[PositiveCompetition.lean](../../lean/Collatz/PositiveCompetition.lean)
proves the progression as `competition_progression`. The density
corollary uses the existing existence theorem.

* [Pointwise constraints](ONE.md) give a ternary test at every
  position after an even input, verified as `K.valuation_gate` in
  [ValuationGate.lean](../../lean/Collatz/ValuationGate.lean).
* [Competing paths](COMPETITION.md) give the unrestricted
  equal-balance criterion for an infinite candidate and exact
  limits on how much common prefix can be kept.
* [Every growth word](LEAST_GROWTH.md) attains the minimum on
  each consecutive record segment. Any distinct competing source
  is at least $4/3$ times as large. The proof adapts the inverse
  discrepancy comparison of [rStation paper 1](https://rstation.ai/problems/collatz/papers/1/v3).
  In particular the test cannot by itself force low complexity
  through the bit length of a changing source.

The next issue is the role of arbitrary contractions. Keeping a
minimum for every **subinterval** is stronger than keeping the same
source at every depth. Do not transfer a necessary condition from
one problem to the other without proof.

## Third checkpoint — arbitrary factors and a fixed source

[Every binary word occurs](PADDING.md) on a surviving first record
path with at most $7m+5$ steps for $m$ prescribed bits. The start
can be chosen from a whole arithmetic progression. No smaller
positive integer can meet the segment at the same balance.
An exact criterion using two tail numerators proves this, with the
key integer lemma `Shadow.sharp` in [Lean](../../lean/Collatz/Shadow.lean).
[Earlier results](LITERATURE.md) already suggest qualitative
existence. The length bound and the exact criterion are important.

A consequence for the proposed strategy is that even an arbitrarily
complicated finite *interior* word is compatible with being least.
The relationship of the word to the same start is essential.
[Ordering by odd count](CORRECTION.md) gives such a test. Every simple
prefix from a permanent survivor above $2^{71}$ must minimize odd count
among section paths to the same state at equal balance. The correction
is below $1/10$, checked using exact fractions. Applying the height
hypothesis automatically to a nonconverging trajectory relies on
Barina's computation.

[Counting least sources](LOWER.md) gives a complementary lower
bound on the survivor density. The comparison to manuscript 178
is conditional on the stated result there. Our proof is independent.

## Fourth checkpoint — exact exponential rates

* [Ordinary odd map](ODD_RATE.md). Combining Leen's entropy theorem
  and Alhawarat and Schimmelpfennig's counting formula identifies
  the exact root $0.9613731257\ldots$, their upper endpoint. The
  weight can vary. The relative counting range also increases.
* [Fixed-count residue sets](ENTROPY.md). A self-contained
  block argument proves the exact exponent. The underlying residue
  product is formalized in [Lean](../../lean/Collatz/ResidueProduct.lean).
* [First records](RATE.md). The exact root of $d(K_k)$ is
  $0.8958590683\ldots$. The rate for the necessary additional
  condition $P^k(n)\ge4n/9$ is only $0.8759303612\ldots$.
  The difference is exponential, even though every fixed binary
  factor can occur.

Run `python3 -B check_rates.py` for the small exact comparisons.
For all seven Lean modules see [the inventory](../../lean/README.md#inverse-competition)
and [the axiom receipt](../../lean/competition_verification.txt).

**Next test.** Follow a *specified* starting integer beyond its
binary length. Its simple prefixes have to minimize the number of
odd steps at every equal-balance endpoint. In the inverse residue
description, study the time of the first shorter legal replacement
along this particular sequence of targets. A uniform result needs
control of the exceptional targets too. More precise population
rates alone cannot supply it.
