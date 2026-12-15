# How can 71 residues settle a 64-bit maximum?

[Chapter 47](../lean/book/Chapter47.html) · [Proof and comparison](../research_report/peak_interval.md) ·
[Lean dependencies](../lean/record64_kernel_verification.txt)

Take every positive integer of exactly 64 bits. Iterate
the shortcut $T$ for at most 73 steps. The largest value
is reached at step 73 and only from
$18045084708591108095$. Here are the three numbers that
also settle what happens if we change the starting range.

| Quantity | Value |
|---|---:|
| $D$, winning start plus one | 18045084708591108096 |
| $N$, first start that beats it | 18850102353639809023 |
| $H$, the winning height | 14347569155284272339461489915042 |

**Theorem.** Start instead with $0\le x<m$. Both the maximum
at 73 and the maximum through 73 equal $H$ exactly when
$D\le m\le N$. Throughout this interval the first visit
to $H$ is unique and occurs at 73. There are
805,017,645,048,700,928 such table sizes. One of them
is $2^{64}$. The winner is in the upper half so the result
also gives $M(64,73)$.

## The two falls

The winner has only two falls (even inputs). This means it
gets a very large multiplier, $3^{71}/2^{73}$. The
[comparison by dates](fall_lag.md) rules out any rival with
more falls at step 73, or as many at an earlier date.
A rival with one fall can only matter at 71, 72 or 73.
A tied two-fall rival would have to start at least at $D-1$.

That leaves two questions at **one** date, step 71.

1. Do all starts below $N$ already have at least two falls?
2. Does everyone with exactly two start below $D$?

The answer to both is yes. A row with one fall at 72 or
73 is therefore impossible. And a row with two at 73
has to have two at 71, so the only possible tie comes
from the winner itself.

## Counting positions instead of paths

Let $r=(2^{71}+1)/3$, so $3r$ leaves remainder 1 modulo
$2^{71}$. Form the 71 residues $u_i=(2r)^i\bmod 2^{71}$.
If there is just one fall, preceded by $i$ rises, then
$x+1\equiv-u_i$. With two falls preceded by $i$ and $j$
rises, $x+1\equiv-u_i-2u_j$. These congruences follow by
using $x+1$ as the coordinate. The odd step multiplies
this coordinate by $3/2$, and the even step adds one
then divides by two.

Every shifted start we care about lies between 1 and
$N<2^{71}$. So the congruence gives the exact candidate.
Check 71 singles and $71^2=5,041$ pairs. Trying pairs in
both orders makes this a convenient sufficient test.
No individual trajectory from the candidate list needs
to be run.

The [original proof](fall_clock.md#a-calculation-with-64-bit-starts)
tests 37,694 suffixes with native evaluation. The
[new proof](../lean/Collatz/Peak64.lean) uses kernel
reduction throughout. Both give a height with a deadline.
For convergence through $2^{32}$ and a height **without**
a deadline see [the separate drop certificate](drop_scan.md).

## The inverse question

At every date $i\le73$, the winning row reaches its
current value first and uniquely in the widest table.
Its multiplier is also the best among **all** paths
to the same value by then, even from starts outside
the table. What if we divide the height by that best
multiplier and round down? [Lean gives the entire
sequence](../lean/Collatz/Inverse64.lean). Through step
21 we get $D-1$. From step 22 to step 73 we get $D$.
In particular the predicted start is too large by one
at the peak. This only hides the peak from the inverse
test at the smallest winning cutoff.
