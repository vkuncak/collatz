# When can we trust the multiplier?

[Chapter 54](../lean/book/Chapter54.html) ·
[Proof and literature](../research_report/score_paths.md)

For a parity word of length $t$ with $h$ ones, multiply
the starting value by $3^h/2^t$. The result is always a
lower bound for the exact iterate. How much have we
missed by ignoring the added ones?

Take a stretch with **no repeated input**. No time
limit is needed. The endpoint may return to the start.

| Every input is at least | Multiply the prediction by this to get a strict upper bound |
| --- | --- |
| $2^{32}$ | $e$ |
| $2^{63}$ | $4/3$ |
| $2^{96}$ | $10/9$ |

The first row makes this relevant to the [overflow problem](machine_words.md).
A wrap on a cycle loses at least a factor three relative
to the odd multiplier. The whole stretch between two
wraps can gain less than a factor $e$. The remaining issue
is to show the stretch satisfies the floor and distinctness
requirements.

The second row applies to a **new record** from the band
of 64-bit starts. A winning path cannot have encountered
a smaller band member on the way, since restarting would
reach the same height sooner. It stays above the band
after the first step. Thus the $4/3$ bound applies. A
competitor using one fewer even step would multiply by
three times as much. Even starting near the bottom
it would win. This proves [minimum fall count](../lean/Collatz/ScoreClocks.lean)
at every record for every $k\ge64$.

That conclusion also relates the clock counting steps
to the one counting falls. Let $S_b$ be the latest
time possible with at most $b$ falls. If the peak
with $b$ falls sets a new record over previous budgets,
it first appears within two steps of $S_b$. From
$k=96$ it is within one. See the [clock comparison](fall_clock.md).

## How a short count can pay for an arbitrarily long path

A step contributes at most $1/(3x)$ to the log error
on an odd input and nothing on an even input. We group
steps into blocks. Give $+2$ for an odd input and $-3$
for an even input. If the score returns to zero or below,
an increase of the inverse potential $18/x$ already
covers the odd reciprocal sum through some prefix.
Those increases cancel at adjacent block boundaries.
The [potential](../lean-mathlib/CollatzAnalysis/ScorePotential.lean)
adapts an idea from [Nadir](https://doi.org/10.5281/zenodo.24989605).

What if every short prefix has positive score? Then pay
extra and move by one step. For an input in $[2^{m+4},2^{m+5})$
the test reads $m$ parities. For each surviving low part
there are just 16 possible high parts. Distinctness lets
us count each pair once.

At positive score $s$ the average weight $2(s+2)$ over
the next two branches drops by at least one, with zero
weight on discarded words. Thus the total future share of
surviving words can be bounded with [one finite count](../lean/Collatz/ScoreTree.lean).
This is where we avoid iterating up to the highest input.
The count uses only depth and score.

## What can and cannot be transferred

The bounds are for exact $T$ and include unknown orbits.
They require no external verification. At a meeting with
an escaping trajectory from $z$, a better source must lie
below $30z/11$. This extra [application](../lean-mathlib/CollatzAnalysis/ScoreEscape.lean)
uses our compiled exact check through $2^{32}$ to guarantee
the first floor. A finite range for rivals does not yet
supply a stopping time for the search.

The [full-path estimate](global_residue.md) now proves the
first bound down to the first 1, using the same score
and two finite computations.
