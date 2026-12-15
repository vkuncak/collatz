# Counting first drops on a partial period

[Guide](../guide/count_dates.md) · [Chapter 50](../lean/book/Chapter50.html) ·
[Code](../research_directions/inverse-error-2026-12-15/count.cpp) ·
[Measurements](../research_directions/inverse-error-2026-12-15/count_results.txt)

Use the shortcut map $T$ and strict first descent below the
original start. Count starts $2\le x<n$, **excluding** the
right endpoint. At $n=2^k$ the omitted endpoint drops in one
step for $k>0$. After $k$ steps the familiar parity count
over a whole period suffices. For $t>k$ a word occupies just
one position in the period of length $2^t$. We need to locate
it in a short interval. Estimating the count by a fraction of
the full period can miss millions even at $t=k+1$.

## A sum of four addresses

Let $h_i$ count odd letters among the first $i$ letters of
a word $w$, using the parities of the successive inputs.
Let $C(w)$ be the constant in $2^t T^t(x)=3^{h_t} x+C(w)$.
Write $B=2^t$. The address of $w$ is
$$
 A(w)=-3^{-h_t}C(w)=-\sum_{0\le j<t,\ w_j=1}
                        2^j 3^{-h_{j+1}}\pmod B.
$$
The exponents in the denominators count through the odd
letter in question. The power of two uses its zero-based
position. This identity follows by expanding the constant.
Exactly the starts congruent to $A(w)$ realize $w$.

Fix the lengths and odd counts in four successive pieces.
Each piece contributes a term determined by that piece
alone. Equivalently, multiply $C$ of the piece by $2^a$,
where $a$ letters precede it, and by $3^r$, where $r$
odd letters follow it. Sum and multiply by $-3^{-h_t}$.
Any constraint $P(i,h_i)$ required at every positive time
splits into four independent tests with the incoming
lengths and counts fixed. No two choices of pieces have
the same address within the group. Different count groups
for the same fixed cuts give disjoint choices of words.
See [WordAddress](../lean/Collatz/WordAddress.lean),
[PieceSum](../lean/Collatz/PieceSum.lean) and
[WordBarrier](../lean/Collatz/WordBarrier.lean).

## Two ranks suffice

Fix any split $a+b=t$. Prefixes $u$ are grouped by
$h=h_a$. Suffixes $v$ are tested from $(a,h)$. Use
$$
 p=-3^{-h}C(u)\bmod B,\qquad
 s=-2^a 3^{-(h+h(v))}C(v)\bmod B.
$$
For $0\le n\le B$, the test $(p+s)\bmod B<n$ selects a
cyclic interval of suffixes starting at $-p\bmod B$.
If $R(z)$ counts entries strictly below $z$, and $D$
is the size of the suffix list, its contribution is
$$
\begin{cases}
 R(n-p)+D-R(B-p), & p<n,\\
 R(B-p+n)-R(B-p), & p\ge n.
\end{cases}
$$
A sorted stream of prefix queries can therefore be answered
by two independently advancing ranks in the doubled suffix
stream. Repeated queries retain their multiplicities.

The kernel proof [CountWindow](../lean/Collatz/CountWindow.lean)
uses no ordering assumption. [WordGroups](../lean/Collatz/WordGroups.lean)
proves exact coverage and absence of repeats.
[PairAddress](../lean/Collatz/PairAddress.lean) identifies the
sum and counts by rank. In [CountDates](../lean/Collatz/CountDates.lean),
`DropScan.ranked_eq` identifies the answer with a direct count
on all $0\le x<n$ for every decidable $P$. There is no limit
on $t$ in this identity. For $n\le 2^t$ the same starts can
also be listed, each once (`joined_exact`, `joined_nodup`).

## A finite convergence test

For a first drop at exactly $t$, require $2^i<3^{h_i}$ for
$0<i<t$ and $3^{h_t}<2^t$. By the [short comparison](drop_scores.md)
this is exact for $2\le x$ and $1\le t\le447$. At $t\ge3$
the prior tests exclude both 0 and 1. This gives
`DropScan.drops_by_ranks`. The lower bound of three eliminates
a genuine issue at time two, when 1 returns to 1.

Write $W(n,t)$ for the number of $2\le x<n$ still waiting
after time $t$. For any such split with $3\le t\le447$ and
$n\le 2^t$ the exact identity is
$$
 W(n,t-1)=W(n,t)+\operatorname{ranked}(P_t,a,b,n).
$$
The sets on the right partition the previous waiting set
according to the last comparison. A zero count is equivalent
to a uniform drop deadline through $n-1$, sufficient for
convergence by strong induction. See
[CountDeadline](../lean/Collatz/CountDeadline.lean),
`next_by_ranks` and `all_drop_iff`. The small proof for
$n=9$ uses counts $2,1,0,0,1$ for the initial waiting
set at time 3 and subsequent first drops. It produces
`Deadline 8 7` without enumerating the last four iterates
of each initial start.

## A bucket implementation [NoLean]

For $n=2^k$, $a\le k<t$, write $P=3^{-h}C(u)$ with the
**positive** sign and $S=-3^{-(h+h(v))}C(v)$ in units
of $2^a$ for the suffix. The low $a$ bits of the start
are $-P\bmod2^a$. The upper bits are
$$
 x\mathbin{\mathrm{div}}2^a=(S-q)\bmod2^b,\qquad
 q=\lceil P/2^a\rceil\bmod2^b.
$$
In particular the interval of allowed $S$ starts at $q$
and has length $2^{k-a}$. The ceiling matters. Splitting
the prefix at $p$ and writing $P=P_1+2^pP_2$, compute it as
$$
 q=\left\lceil
       (\lceil P_1/2^p\rceil+P_2)/2^{a-p}
     \right\rceil\bmod2^b.
$$
It is enough to retain the inner sum modulo $2^{t-p}$.
Rounding before the final right shift keeps the carry.
Distinct prefixes can give identical $q$. The suffix
sums at fixed $h$ are distinct modulo $2^b$ by the
address bijection, so one bit per suffix position suffices.

The code uses the [integer counter](drop_scores.md) and
only attempts dates $t$ at which the floor
$\lfloor47468t/75235\rfloor$ increases. Then this floor is
the only possible final odd count, since at $t-1$ the count
was above the previous floor. The program groups by the
odd count at each cut. It sorts four short lists. For
each of the two pairs, traverse the first list backwards
and the doubled second list forwards to generate just
the sums in one high-bit bucket. Both resulting streams
have $d$ bucket bits. Store suffixes in bitmaps with
counts per machine word.

When $d<t-k$, a query lies in one bucket or extends into
the next. Otherwise the two endpoints are at the same
offset in buckets $2^{d-(t-k)}$ apart. Use the intervening
bucket totals and correct the two partial buckets. The
code checks the populations of the traversed buckets, the
prefix counts at each $h$ and the product count over the
whole period. The latter is twice the old full-period
waiting count minus the new one. The bitmaps make this
implementation different from the heap algorithm of
[Schroeppel and Shamir](https://doi.org/10.1137/0210033).
The common idea is generating sums from four short lists
while avoiding storage of the full pair lists.

## Measurements beyond 64 steps [NoLean]

The initial value $W(2^{64},64)=27,542,195,013,871,668$
has a [kernel proof](../lean/Collatz/WaitCount.lean).
The subsequent rows are separate C++ results.

| Date | First drops | Still waiting | Seconds for first cut |
|---:|---:|---:|---:|
| 65 | 3,056,696,450,454,984 | 24,485,498,563,416,684 | 0.83 |
| 66 | 0 | 24,485,498,563,416,684 | <0.01 |
| 67 | 1,719,923,707,151,186 | 22,765,574,856,265,498 | 1.70 |
| 68 | 0 | 22,765,574,856,265,498 | <0.01 |
| 69 | 1,286,134,153,849,067 | 21,479,440,702,416,431 | 2.98 |
| 70 | 2,080,947,899,834,134 | 19,398,492,802,582,297 | 6.52 |
| 71 | 0 | 19,398,492,802,582,297 | <0.01 |
| 72 | 1,231,860,315,482,785 | 18,166,632,487,099,512 | 9.96 |
| 73 | 1,889,265,287,475,751 | 16,277,367,199,623,761 | 15.67 |

At date 65 the full-period count is 6,113,392,816,333,320.
Dividing by two misses **42,288,324** starts. At date 73
the number waiting is about 59.10% of those waiting at
64. We also know the [exact peak](peak_interval.md) up to
that date. A peak bound through 73 does not say how
much further we need to follow the remaining starts.

[The driver](../research_directions/inverse-error-2026-12-15/table.py)
repeats the calculation with different cuts and bucket sizes,
using three OpenMP threads. The largest child reached 83,712 KiB
RSS on Linux. Times are single runs. The program checks both
bucket cases against direct iteration for $4\le k\le15$,
$k<t\le k+7$ at all supported central cuts. The small suite
also passed with undefined-behavior checks. At 32 bits the
16,477,799 starts remaining at 46 agree with the independent
[modular bitmap](modular_screen.md). No C++ value supplies
a premise to Lean.

The counts use essentially the number of **pairs**, with
additional scans over the short lists and bitmaps per bucket.
Computing every first-drop date up to a much larger horizon by
this algorithm would become expensive even when the final
count was tiny. The natural next use is to choose a modest
horizon, report only the surviving starts and finish those
individually.
