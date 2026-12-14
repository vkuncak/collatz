# The best earlier rival stops changing its relative strength

[First appearances](first_winners.md) ·
[Proof and Lean links](../research_report/ratio_law.md) ·
[Chapter 21](../lean/book/Chapter21.html)

The shortcut path from 239 is still winning at step 19.
Watch the **ratio** of the best strictly earlier multiplier
to the actual one as we extend the path. If a word ever
loses, set the ratio to one permanently. Call it $b$.

| Steps | Ratio $b$ | Approximate fraction of copies that are first in a very large table |
| --- | --- | --- |
| 1 through 11 | $2/3$ | 33.3% |
| 12 through 18 | $64/81$ | 21.0% |
| 19 | $524288/531441$ | 1.35% |

The last column is $1-b$. In a table of $M$ complete
periods each word has $M$ copies spaced uniformly in the
normalized coordinate. Copies at or above the ratio are
first. This calculation concerns many copies of the
**same** parity pattern.

## Why does the ratio only go up?

The rival can follow every new step. Once at the same
height the two paths multiply their multipliers by the
same amount. A strictly better ratio requires a new
meeting. Also, dropping the first step of any nonempty
winner always gives a ratio of $2/3$. Only competitors
within a factor of $3/2$ can matter.

## What happens on longer words?

Choose independent rises with probability $p$. A bounded
increasing ratio could keep changing in smaller and smaller
steps. For this ratio, with probability one **there is a
last change**. When $p\le\log_3 2$ the probability of
remaining a winner tends to zero. Above this threshold
there is a positive chance of remaining a winner, yet
even there the probability of another change after $m$
steps falls exponentially in $m$.

The proof is a second use of the [first-meeting argument](late_rivals.md).
If the new rival saves many steps, a long part of the path
is described by very little information. If it saves few,
it has to travel alongside us for a long time before
meeting. Either event is unlikely.

## What can we ask with a finite precision guarantee?

Any earlier path saving $d$ steps and $k$ rises gives
ratio $2^d/3^k$. To be the best earlier rival on a winner
it needs $2^d<3^k\le3\cdot 2^{d-1}$. There is room for
at most one power of three in this interval. So by step
$m$ the $2^m$ words can have at most $m$ different winning
ratios, plus one value for losses.

Even asking whether the final ratio equals $64/81$
can be approximated by the answer after $m$ steps.
The error is at most the probability of a later change.
The same bound works for any function of the ratio
with values in $[0,1]$. This lets us use $1-b^{s+1}$
to measure the contribution of new heights of power $s$.
The finite list can still be costly to evaluate. And
each particular integer supplies a single sequence of
bits, on which probability-one conclusions need not hold.