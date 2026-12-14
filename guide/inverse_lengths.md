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
