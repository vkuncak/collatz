# How much height do the winners keep?

Consider all starts $0\le x<2^n$ at **exactly** $n$ shortcut
steps. A row wins if no path from any start reaches the same
height by the deadline with a larger multiplier, or an equal
multiplier and a smaller start. See the
[race from 15 and 7](multiplier_order.md) for an example.

There are two ways to measure the surviving part of the table.

* Count the winning rows. Their fraction tends to zero.
* Give each row weight equal to the **square of its final height**.
  The fraction retained tends to a constant greater than $1/80$.

The winning heights are distinct. At time 12, for example, only
144 of 4,096 rows win. They already carry about **80%** of the
sum of squares. This example comes from the
[finite calculation](../research_directions/isolated-peaks-2026-12-14/survival.txt).
It gives no lower bound of 80% on the limit.

## Change the way we sample words

Each row corresponds to a different word of $n$ bits. Record a
one for an odd input (a rise) and zero for an even input (a fall).
We can therefore choose a row by tossing a coin $n$ times. Let
$p$ be the chance of a rise on each toss. Write $W_n(p)$ for the
chance of winning (`Survival.wins` uses odds $p/(1-p)$).

**Theorem.** For $0<p<1$ the limiting chance is positive
exactly when $p>\log_3 2$, about $0.631$. Equality belongs
to the zero side.

Here is why that number occurs. With $h$ rises in $n$ steps,
the multiplier is $3^h/2^n$. Its base two logarithm starts at
zero and changes by $\log_2 3-1$ on a rise and by $-1$ on a fall.
To survive, it must never go below zero. Otherwise the path of
length zero from the current height wins. With fair bits the
average change is negative.

Why should a positive average suffice? There are many more
rivals than the path of length zero. The key step is to charge
a losing word to a winner. Remove a prefix until the suffix
and the winner have equal numbers of rises. If the winner saves
another $g$ steps, the removed prefix can have score at most $g$.
Long prefixes with small scores have little probability. Large
savings also have little probability, once we count exactly
how many suffixes one winner can represent.
[The proof](../research_report/surviving_words.md#packing-words-by-their-winners)
makes both estimates precise and handles the zero-average
case separately.

## Why nine chances in ten?

Write $Y=T^n(x)$ and $U=Y/3^h$. Then
$$
 Y^2/10^n=(9/10)^h(1/10)^{n-h}U^2.
$$
The first two factors give exactly the probability of this word
at $p=9/10$. The last factor matters. We must still show that
the mean of $U^2$ among winning words approaches the same
$1/3$ as among all words sampled at this bias.

Use the earlier theorem that $U$ becomes uniform between
zero and one even after fixing the first few bits. For a first
approximation test only the first $k$ steps. We have a finite
list of passing prefixes, so the uniform limit still applies.
How many rows can we wrongly keep? In probability the error is
at most $W_k(p)-W_n(p)$. Since a loss is permanent, this
difference becomes uniformly small for $n\ge k$ when $k$ grows.

Consequently the two fractions, weighted by squares and
sampled at $p=9/10$, have the **same limit**. In the
[Lean proof](../lean-mathlib/CollatzAnalysis/LiveHeights.lean)
the limit lies between $1/80$ and $81/100$. A separate finite
calculation gives the upper bound $0.717$.

This result concerns the distribution of **finite** parity
words. The table and the sampling weights change with $n$.
It leaves open whether any positive integer wins forever.

[Chapter 19](../lean/book/Chapter19.html) ·
[Proofs, sequence lemma and comparison with earlier work](../research_report/surviving_words.md)
