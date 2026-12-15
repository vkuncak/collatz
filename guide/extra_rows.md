# How can all the records be right while a height is missing?

[Chapter 40](../lean/book/Chapter40.html) ·
[Proofs and qualifications](../research_report/extra_rows.md) ·
[Giving a missed height extra time](miss_schedule.md)

Write down 100 starting numbers, from 0 to 99. In each
new column apply the shortcut map $T$ once to the previous
entry on that row. Call an entry a **record** if it is the
largest height in the table so far and strictly improves
on all earlier columns.

| Time | Complete blocks of $2^t$ rows | Winning row | Column maximum | New record? |
| ---: | ---: | ---: | ---: | :--- |
| 4 | 6 | 95 | 485 | yes |
| 5 | 3 | 95 | 728 | yes |
| 6 | 1 | 63 | 728 | no |

Why 95? The path from $32\cdot3-1$ has five odd
steps. Each multiplies the **height plus one** by
$3/2$. The four leftover starts from 96 to 99 have
to take a halving. Even filling in all the remaining
starts through 126 cannot compensate for that fall.

For $N\ge2^t$ rows, put $q=\lfloor N/2^t\rfloor$.
The last row of the last complete block, $2^tq-1$,
alone wins column $t$. The maximum both there and
through that date is $3^tq-1$. The inverse estimate
recovers that row exactly. And the first column
with **no** complete block cannot set a record.

## One more row in the estimate

Given a height $y$, work backwards along every path
of length $s\le t$ to it. Among the multipliers
$3^h/2^s$ with $h$ odd steps take the largest, $p$.
The estimate $D_t(y)=\lfloor y/p\rfloor$ predicts
a visit by $t$ when $D_t(y)<N$.

For 60 rows and five steps the peak is 242, from
31. Its estimate is exactly 31. But the last row
does this.

$$
 59\to89\to134\to67\to101\to152 .
$$

The best multiplier is $81/32$, so the estimate
is 60. It misses a smaller height, 152, on the
date of its discovery. Raising the prediction
cutoff to 61 covers every discovery by its own
date. We are still asking about the **original**
60 rows. A larger table can contain other heights.

Write $Q_n(N)$ for the least number of extra rows
needed this way, through step $n$ (`Multiplier.extraRows`).
For all $N=28+32j$ we need exactly one through step
five. For
$N=352\,581\,544\,991\,740+j\,2^{51}$ with $j\ge1$
we need exactly **eight** through step 51. The records
in this last family are all right from the start.

## The two ways of changing the table

* Fix $N$ and run longer. The cost never decreases.
  It goes up by at most one per step, and eventually
  stops changing. This holds even without knowing
  whether all trajectories stay bounded.
* Fix the horizon $n$ and add $2^n$ rows. The cost can
  only decrease. Once $N\ge2^n$ it repeats exactly.
  A winning row and its estimate both move by the
  same amount. Columns earlier than $n$ divide the
  whole shift into complete periods too.

Pick an allowance, say seven rows. The first time
arbitrarily large tables can need more than seven is
51. Even the yes or no test for this allowance has
least eventual period $2^{51}$ in $N$. Changing the
last parity bit can erase the very first failure.
The [proof](../research_report/extra_rows.md#the-first-failure-of-an-allowance)
explains why this rules out every smaller period.

A large period describes a pattern of answers. It gives
no lower bound on the time to decide a single case.
The argument concerns how to find heights by a deadline.
The [boundedness criterion](component_thresholds.md)
still needs a way to certify an unlimited future.

**Next.** [What if the record itself is missed?](missed_runs.md)
Starting at the very first possible date, this can happen
for an arbitrarily long run of consecutive dates.

[The least period at every deadline](discovery_period.md)
answers the same question for zero extra rows even after
the first failure.
