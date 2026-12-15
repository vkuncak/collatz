# How a short check can certify all later heights

[Chapter 44](../lean/book/Chapter44.html) ·
[Proofs and comparison with the literature](../research_report/drop_scan.md) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#18-a-drop-deadline-and-an-all-time-record)

## Which question does a large number answer?

| Range | Question answered in this project | Evidence |
|---|---|---|
| $1\le x\le2^{22}$ | Does every start reach 1? Yes | [Kernel reduction](../lean/Collatz/PrefixMerge.lean) |
| $1\le x\le2^{32}$ | Does every start reach 1? What is the highest value ever reached? | [Lean with one compiled check](../lean/Collatz/DropNative.lean) |
| $2^{63}\le x<2^{64}$ | What is the highest value through 73 steps? | [A different Lean certificate](../lean/Collatz/SixtyFour.lean) |
| $1\le x<2^{71}$ | Does every start reach 1? Yes, as reported by [Bařina](https://doi.org/10.1007/s11227-025-07337-0) | External computation, explicit when assumed |

All times below count the shortcut $T$. One odd step already
includes a division by two.

## Reuse a shorter row

Think of a table of trajectories, each starting number on a new
row. The first eight entries on row 7 are
$$
       7,\ 11,\ 17,\ 26,\ 13,\ 20,\ 10,\ 5.
$$
After that, we have already seen everything on row 5. Certifying
a drop below the start gives convergence by strong induction. For
the highest value this says more. Even if row 7 reaches a much
higher point later, row 5 reaches it seven steps earlier.

A bound on $M(k,t)$ below the bottom of the band would give
a simultaneous drop. It is cheaper to let every row pick its
own time. Density estimates explain why so many rows are easy.
The remaining rows still need a proof. Keep the ones that have
not dropped, with their low bits fixed and their high bits free.
The [shifted growth inequality](../lean/Collatz/PeakTail.lean)
lets us skip a whole block without missing a possible peak.
One table of 2,048 entries advances the path by eleven steps.
If the estimate is too high, or the sampled values fail to
show a drop, check that row from its start one step at a time.

## The two winning rows

Among starts through $2^{32}$, one input needs all 447 steps
to drop below itself, $2\,788\,008\,987$. The all-time peak
occurs much earlier, at step 189 from $4\,015\,548\,263$.
Writing $R(32,t)=\max_{i\le t}M(32,i)$, we have
$$
  M(32,189)=3\,562\,942\,561\,397\,226\,080=H,
  \qquad R(32,t)=H\iff t\ge189.
$$
No later **single** column is required to equal $H$. The ordinary
clock gives 729 steps for the latest first drop and 326 for the
first peak, whose height is $2H$.

## Why would a record table list a different start?

[Kontorovich and Lagarias](https://arxiv.org/pdf/0910.1944#page=13)
list $1\,410\,123\,943$ against $H$. Its path takes 197 steps
to get there. Move along that path and we can trade starting size
for time. The best choices are exactly the following.

| Time allowed | Smallest start that reaches $H$ | Extra rows in the inverse estimate |
|---|---:|---:|
| 189 | 4,015,548,263 | 1 |
| 190–192 | 2,677,032,175 | 1 |
| 193–195 | 2,379,584,155 | 1 |
| 196 | 2,115,185,915 | 2 |
| 197 or more | 1,410,123,943 | 1 |

These minima hold against starts of **any** size. Every visit
from the checked interval passes through $4\,015\,548\,263$
exactly 189 steps before reaching $H$. For an inverse comparison,
a visit with the best multiplier cannot have dropped below its
start. Removing such a prefix would improve the multiplier.
The [upper bound on the maximizing source](../lean/Collatz/LeastShift.lean)
puts it in the checked interval, so we need compare just five visits.
The row with the best multiplier is always a least start here.
Ignoring the additions still costs one or two rows, as the table shows.

**Open question.** Can we bound the rows that remain after the
progression test as a family? That would cut the expensive part
of an interval proof. Improving an average without controlling
the exceptions would leave the same difficulty.
