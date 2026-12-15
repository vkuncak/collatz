# How fast can the inverse error grow?

[HTML chapter](../lean/book/Chapter29.html) ·
[Proofs](../research_report/error_law.md) ·
[Exact finite values](error_sweep.md)

At step 8,192 the estimate of the least start can be
1,243 too high. Is that a typical proportion for the
**worst** error? We can give an upper bound that works
even at deadlines too large for the computation.

**Theorem.** Let $F_n$ be the largest error in starting
rows over all heights, using all visits by shortcut
time $n$. For every $\varepsilon>0$, eventually
$$
               F_n/n\le 1/(6\ln3)+\varepsilon .
$$
The constant is about 0.1517. This is an asymptotic
statement. A finite ratio such as $8/51$ can exceed it.
[Lean with Mathlib](../lean-mathlib/CollatzAnalysis/ErrorLaw.lean)
proves the result without any computation about small
starts or any assumption on first drops.

## One trick for both branches

From 27 we get 41, 62, 31, 47 and 71. Write down
four times each value plus one.

$$
 109,\ 165,\ 249,\ 125,\ 189,\ 285 .
$$

To get each entry from the previous one, first **add
one**. Then multiply by $3/2$ on a rise or by $1/2$ on
a fall. Even the even steps contribute an addition.

The best multiplier to 71 by time five is $81/32$.
Divide the multiplier of each remaining part of this
path by the best multiplier. The five weights are
$$
           1,\quad 2/3,\quad 4/9,\quad 8/9,\quad 16/27 .
$$
The sum is $291/81$. Add one for the initial coordinate
and subtract $32/81$ for the final one. Divide the result
by four and round down to get the actual one-row error.

## What if another path has a better multiplier?

Still follow the path from the **least** input $x$.
Let $p$ be the best multiplier to this target by the
deadline. If our path has multiplier $qp$, start the
weight at $q$ instead of one. A prefix of $i$ steps
with $h_i$ rises now has weight $q2^i/3^{h_i}$.
Crucially, every remaining path visits this same target
in time. So **no weight can exceed one**, regardless
of which path wins. Our initial disadvantage also
subtracts $(1-q)x$ from the predicted error.

To keep the weights as large as possible, take the
least permissible rise count at every prefix. This is
the rounded line
$$
       h_i=\lceil i\log_3 2+\log_3 q\rceil .
$$
When $q=1$ this is just the greedy rule. In general
the fractional parts advance around the same circle
with a different initial phase. Averaging the weights
around the circle gives $2/(3\ln3)$. Divide by four
to return to starting rows.

## Why a good word alone is insufficient

The cost of the greedy word, with or without the
mandatory last rise, really does have this leading
coefficient. If one of them wins at arbitrarily large
deadlines, the maximum error attains the upper rate
along those deadlines. We know that they both win
[through step 8,192](error_sweep.md).

We can recognize near equality without prescribing
a particular word. For deadlines tending to infinity,
the ratio of the error to the deadline approaches the
upper rate **exactly when** three quantities are small
compared with the deadline.

1. The time left when we reach the target.
2. The loss $(1-q)x$.
3. The number of proper prefixes whose rise counts
   differ from the rounded line above.

See the [two-sided proof](../lean-mathlib/CollatzAnalysis/ErrorShape.lean).
A different starting value can witness each example.
For a [fixed starting value](../lean/Collatz/WorstRow.lean)
the error stays bounded for all time. The height reached
can still be very large. Error measures the starting
rows misclassified by the inverse test.

[Winning with bounded multipliers](bounded_winners.md)
[NoLean] gives a positive lower rate. The existence
proof uses many possible orders of the steps.

**Open question** Can we obtain this leading coefficient
for actual errors at all large deadlines? [The starting sizes](table_margin.md)
would have to exceed every fixed power of the deadline.
