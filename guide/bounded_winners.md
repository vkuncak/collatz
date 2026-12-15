# Large errors at every deadline

[Chapter 31](../lean/book/Chapter31.html) ·
[Written proof](../research_report/bounded_winners.md) ·
[What Lean checks](../research_report/bounded_winners.md#proof-status)

**Result [NoLean].** There is a fixed positive constant
$\lambda$ such that at every sufficiently large deadline $n$
there are targets where the inverse estimate misses the
true minimum starting value by at least $\lambda n$.
We already knew an [upper rate](error_law.md) of about
$0.1517$ per step. The new argument determines the **order**
of the largest error. It leaves a wide gap between the two
constants.

## What sort of mistake is this?

A word of $n$ parities makes $h$ rises and has multiplier
$3^h/2^n$. To estimate the least start reaching a given
height by time $n$, divide that height by the greatest
available multiplier and round down. At time five this
gives 28 for the height 71, although 27 reaches it.
The test misses 71 in the table $0,\ldots,27$.

The [exact finite calculation](error_sweep.md) reaches a
worst error of 1,243 at deadline 8,192. Could the errors
eventually stop growing? To answer that we can use a less
efficient word than the current best one, provided its
efficiency stays above some positive floor for all time.

## Two requirements on the word

1. Every prefix wins the [multiplier comparison](multiplier_order.md)
   at its own target and deadline. Resolve ties by taking
   the smaller start.
2. Some fixed $K$ bounds all the prefix multipliers from
   above. Winning already bounds them from below by one.

Each step adds one in the coordinate $4x+1$ before
multiplication. Expressed back at the input, step $i$
contributes the reciprocal of the multiplier through
the first $i$ steps. It contributes at least $1/K$.
After changing coordinates back, the total contribution
is at least $n/(4K)$. On [large copies](one_binary.md)
the error is exactly the integer part of this correction.

[Core Lean](../lean/Collatz/BoundedCredit.lean) proves
this implication under the hypothesis `BoundedWinners K`.
The [existence argument](../research_report/bounded_winners.md)
is a written proof. It gives a very large $K$.

## Why we cannot just keep appending rises

The first seventeen bits from 59,135 are
$11111111011000010$. This word wins. There are two
choices for the next bit if we may change the
representative of the binary class.

| Next bit | Start | Target | Beaten by |
| --- | ---: | ---: | --- |
| 0 | 59,135 | 39,962 | One rise from 26,641 |
| 1 | 190,207 | 385,607 | Sixteen steps from 47,551 |

In the second line both arrivals use twelve rises.
The rival is two steps faster. Even though we win at
the seventeenth step, the whole branch ends there.
[Lean checks both failures](../lean/Collatz/ClosedWinner.lean)
by kernel reduction. Changing more distant bits cannot
repair a loss.

## How to keep winning [NoLean]

Build a long winning beginning that accumulates a high
multiplier. This is possible by the [survival theorem](surviving_words.md).
Then sample large independent blocks of bits. Prescribe
a fraction close to $\log_3 2$ of rises, so that the
log multiplier keeps returning to nearly the same level.
Keep its fluctuations inside a fixed interval.

We have to prevent a first loss at any time. Short
rivals save steps and can be counted by the [packing
argument](surviving_words.md). On a long comparison
line up the last steps.

* If two bits will differ, we know that before reading
  ours. With a bias toward rises, flipping many bits
  tends to hurt the rival.
* When the bits agree, look at the remaining rise counts.
  Equal counts can allow a comparison to skip whole
  blocks without learning their letters. With unequal
  counts the exit data restricts the possible letters
  when we read backwards.

The last point controls dependence. A comparison can
span a huge interval while learning the contents of few
blocks. The [Lovász local lemma](https://arxiv.org/abs/0903.0544)
lets us rule out all first losses at once, charging each
comparison only for the blocks it actually inspects.

## One row, many times

At length $n$ take the representative $x$ between $2^n$
and $2^{n+1}-1$. The **same** starting number now realizes
the first $n$ choices. Every height $T^i(x)$ for $0\le i\le n$
is a first appearance in the table through row $x$.
Its only visit there by time $i$ is at cell $(x,i)$.
The estimate misses this height in the same table for
every $4K\le i\le n$. The heights stay below $K(x+n)$.

We can enlarge the table. At size $x+b$, for any $b\ge1$,
every deadline from $4Kb$ through $n$ still gives a miss.
[ManyMisses](../lean/Collatz/ManyMisses.lean) checks this
under the same existence hypothesis. For $b>1$ there
could be other visits. None of these claims says a
first appearance is a height record.

## What happens to the limit of the starting numbers?

We have one infinite sequence of choices, hence a compatible
residue modulo every power of two. Such a system is a
2-adic integer. It cannot be an ordinary nonnegative
integer here. A [fixed ordinary start](error_law.md)
has bounded inverse error at all times.

In fact the compatible systems in this construction,
allowing any finite cap, have the largest Hausdorff
dimension that the lower bound on rise counts permits
[NoLean]. This measures how many alternate prefixes are
possible. It says nothing about their containing any
particular integer.

**Open question** Does the largest error divided by
the deadline approach $1/(6\ln3)$? We now have a
mechanism for a positive lower rate. Reaching the
upper one would also require very few inefficient
prefixes as explained in the [rotation argument](error_law.md).
