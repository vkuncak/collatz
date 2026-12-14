# Which times can an odd start arrive?

[Proofs and literature](../research_report/inverse_lengths.md) ·
[Lean lesson](../lean/book/Chapter18.html) ·
[Direct search](../research_directions/isolated-peaks-2026-12-14/arrivals.txt)

Pick the destination **17**. You may choose any positive odd
start, but you must use exactly **two rises**. Vary the total
number of shortcut steps.

| Steps | Odd starts |
|---:|---|
| 2 | 7 |
| 3 | None |
| 4 | 29 |
| 5 | None |
| 6 | 117 |
| 7 | 241 |
| 8 | 469 and 483 |

All later times work. Each row can use a different start.
We do not require the visit to 17 to be the first one.

## The general rule

Let $h\ge2$ be the number of rises and $y$ the target.
A positive number divisible by three is impossible once
we start odd. For every other positive target, let $m$ be
the earliest possible time.

* If $3^h$ divides $y+1$ or $2y+1$, all times from $m$
  onwards work **except $m+1$ and $m+3$**.
* Otherwise every time from $m$ onwards works.

The minimum in the first two classes is $h$ and $h+1$,
respectively. At $y=17$ the first test works because
$9$ divides $18$. At $y=7$ neither test works for
$h=2$, and there are no gaps after the minimum.

Why does this follow from [deleting even starts](six_exceptions.md)?
An early arrival can always be delayed by starting at twice
the original number, or four times, or eight times.
This gives an **even** start. Chapter 17 tells us exactly when
we can replace it by an odd start at the same time, without
changing the number of rises. The four exceptional fall counts
become two exceptional delays in each of two target classes.

## The same rule with a different clock

For an odd destination, compress each rise and all immediately
following falls into a single jump. The result is the usual
odd-to-odd map. The sum of its division counts is the shortcut
time, so the same rule describes exactly which sums occur.
If we also require the starting number to be prime to three,
we change the question. Already the start $117$ at time six
in the example above is then unavailable.

## Allow the ancestor to have an odd predecessor

An odd number has a predecessor under the odd-to-odd map
exactly when it is prime to three. That explains the extra
condition on the ancestor in the minimum-cost problem of
[Alhawarat and Schimmelpfennig](https://doi.org/10.5281/zenodo.24998185).
It changes the list quite a bit. For $17$ after two jumps
the following are the first few possibilities.

| Divisions | Odd sources | Any prime to three? |
| ---: | --- | --- |
| 2 | 7 | yes |
| 4 | 29 | yes |
| 6 | 117 | no |
| 7 | 241 | yes |
| 8 | 469, 483 | yes |
| 9 | 965 | yes |
| 10 | 1877, 1933 | yes |
| 11 | 3861 | no |
| 12 | 7509, 7733 | yes |

**Every time from 12 onwards works.** The last gap here is
nine steps after the minimum. No two-jump problem has a
later gap relative to its minimum.

With **three or more** jumps the answer simplifies.
Let $m$ be the first time from any odd source. Even if
we now insist on a source prime to three, every time
from $m+6$ onwards works. Why can we handle unbounded
depth? Change only the way we reach the value just after
the first three rises. A replacement that arrives six
steps later can follow the entire old path from there.
The same argument works for any larger delay. The
[proof](../research_report/inverse_lengths.md#exact-costs-with-a-coprime-odd-source)
only needs two small tables.

### Can the last delay really fail?

Suppose $t$ works with the coprimality condition, with
$h\ge3$ jumps. Then $t+5$ works as well except in two cases.
The first is $t=h$ and $3^{h+1}\mid y+1$. The second is
$t=h+1$ and $3^{h+1}\mid 2y+1$. This time we need one more
ternary digit than for the two-gap theorem. Try $h=3$,
$y=161$. The odd start $47$ reaches $161$ in three rises.
Time eight fails the coprimality test, and every time from
nine onwards succeeds. See [the Lean lesson](../lean/Collatz/LastGap.lean).
