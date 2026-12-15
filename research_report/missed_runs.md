# One high endpoint detects a run of missed records

[Guide with examples](../guide/missed_runs.md) · [Chapter 41](../lean/book/Chapter41.html) ·
[Prior question](extra_rows.md#relation-to-previous-work) ·
[Independent checks](../research_directions/inverse-error-2026-12-15/runs.txt)

For the shortcut map $T$ use all starts $0\le v<N$ and count
ordinary shortcut steps. A **record** at time $t$ is the largest
height seen through $t$ if it strictly exceeds all earlier values.
For a height $y$ let $p$ be the greatest multiplier $3^h/2^s$
among **all** visits of length $s\le t$ with $h$ odd steps,
including the empty visit. The estimate $D_t(y)=\lfloor y/p\rfloor$
misses a visit at cutoff $N$ if $D_t(y)\ge N$.

## A finite equivalence for every table

Write $N=2^a m$ with $m$ odd, $2^r\le m<2^{r+1}$, $k=a+r$.
The [early maximum](extra_rows.md#the-exact-column-maximum)
is $3^k-1$ through time $k+1$ and no record has been missed.
For $L\ge0$ write $R_L(N)$ for a missed record on **every**
date $k+2,\ldots,k+2+L$ (`MissedRun N (k+2) L`).

**Theorem.** We have
$$
 R_L(N)\iff
 a\ge2,\qquad 3m\ge2^{r+2},\qquad 2^{r+2+L}\mid 3^a m+1 ,
$$
where all three conditions are required. Each such record at
$t=k+2+j$ has exactly one visit by $t$ in the original table.
It comes at $t$ from $x=N-1$. Its estimate is exactly $N$.

### The one-fall inverse

Suppose the row $x$ with $x+1=2^a m$ makes $a\ge2$
rises, one fall and $u$ more rises. Put $t=a+1+u$
and $y=T^t(x)$. By the [one-fall rule](../lean/Collatz/OneFall.lean)
this path occurs exactly for $2^{u+1}\mid 3^a m+1$, and
$$
 2^{u+1}(y+1)=3^u(3^a m+1),\qquad
 2^t(y+1)=3^{t-1}(x+1)+2^a3^u .
$$
No path with a fall by $t$ improves on $3^{t-1}/2^t$.
For any all-rise rival of length $s$, $3^s\mid y+1$,
so $s\le u$. Saving at least three steps puts its multiplier
below ours since $2^3<3^2$. If $u\ge2$ then
$0<2^a(3^u-2^{u+1})<3^{t-1}$, giving $D_t(y)=x+1$.
See `single_profile` and `single_estimate` in
[OneFallEstimate](../lean/Collatz/OneFallEstimate.lean).

In fact no other visit from $v\le x$ occurs by $t$.
With a fall and $s<t$ use
$2^s(T^s(v)+1)\le3^{s-1}(v+2)$ and $2(v+2)\le3(x+1)$.
With $s=t$ and $v<x$ use $v+2\le x+1$. Without a fall
use $s\le t-3$ as above. In every case the shifted height
in units of $2^{-t}$ is at most $3^{t-1}(x+1)$.
See [SingleVisit](../lean/Collatz/SingleVisit.lean),
`one_visit`, `single_visit` and `single_least`.

### Why only one fall is possible

At date $t\ge k+2$ every row has already used a fall.
If any height $z$ seen by $t-1$ satisfies
$$
                 3^{t-2}(N+3)\le2^t(z+1),
$$
then no row with two or more falls can set a record.
Indeed the [charged upper bound](../lean/Collatz/OneFall.lean)
gives $2^t(T^t(v)+1)\le3^{t-2}(v+4)$ for such a row.
This comparison holds initially at $t=k+2$ with $z=3^k-1$.
With one fall at $v<N-1$ the analogous upper bound gives
$2^t(T^t(v)+1)\le3^{t-1}N$, so the path predicts its endpoint.
Thus a missed record must use row $N-1$ with one fall.

After this visit the comparison for $t+1$ follows from
$2^t(y+1)\ge3^{t-1}N$ and $2N\ge N+3$ when $N\ge3$.
This is the induction in [RecordEdge](../lean/Collatz/RecordEdge.lean),
`first_ceiling`, `edge_visit`, `next_ceiling` and `run_edge`.

The first visit forces $a\ge2$. Otherwise after the first
fall the value is already below $N$ and we could start there
to reach the record earlier. In particular $N\ge3$. At
$t=k+2$ use $u=r+1$ in the one-fall formula. Beating the old
peak is equivalent to
$$
                    3(3^a m+1)>3^a 2^{r+2},
$$
which for $3^a>3$ says exactly $3m\ge2^{r+2}$. This excludes
$r=0$. Staying at one fall through $k+2+L$ gives the final
divisibility condition. Conversely it prescribes all the rises.
The first peak beats the previous one. At every date in the
run the final row wins the column by the one-fall comparison,
and each rise is a strict increase. The inverse computation
above proves the misses. See [FirstRun](../lean/Collatz/FirstRun.lean),
`early_return`, `beats_old_peak`, `run_record` and `run_test`.

## Exact frequency under doubling

Fix an odd $m$ as above. No exponent works unless
$3m\ge2^{r+2}$ and $m\bmod8\in\{5,7\}$. In the eligible
case exactly one $a$ in **every** interval of $2^{r+L}$
consecutive exponents starting at $C\ge2$ gives $R_L(2^a m)$.
Exactly one in each interval of twice that length gives a run
of exactly $L+1$ before the first interruption.

Indeed $3^a$ is 1 or 3 modulo eight. For $m\equiv5$ use
[the lifting lemma](../lean/Collatz/Realize.lean) on $m3^a+1$.
For $m\equiv7$ apply it to $(3m)3^{a-1}+1$ instead. Two solutions
would give $3^{|a-b|}\equiv1\bmod 2^{r+2+L}$, requiring the
difference to be a multiple of $2^{r+L}$ by the
[order of three](../lean/Collatz/SharedPrefix.lean).
Of the two hits in the doubled interval exactly one continues.
Taking $m=7$ gives arbitrarily long runs at arbitrarily large
cutoffs. See [RunFrequency](../lean/Collatz/RunFrequency.lean),
`run_eligible`, `run_frequency`, `run_ends` and `seven_runs`.

## The maximum at a single time

**Theorem.** Fix $k\ge1$, $L\ge2$, $t=k+2+L$ and
$2^k\le x<2^{k+1}$. The following are equivalent.

1. $2^L(T^t(x)+1)>3^{k+L}$.
2. $x$ has one fall through $t$ and $3(x+1)\ge2^{k+2}$.
3. $x+1<2^{k+1}$ and $R_L(x+1)$.

**Proof.** Two falls violate the first inequality by the charged
upper bound, since $x+4\le2^{k+2}$. Zero falls are impossible.
A one-fall path from $x=2^{k+1}-1$ would require
$8\mid 3^{k+1}+1$. For the other starts factor $x+1=2^a m$
as above. We have $a\ge2$, since otherwise $3^a m+1$ is too
small to be divisible by $2^{r+2+L}$. On a one-fall path the
last $L$ steps are rises, so the first inequality simply says
$T^{k+2}(x)\ge3^k$. Apply the size test and the run theorem.

By taking the maximum, **some** $2^k\le N<2^{k+1}$ has the
run iff
$$
              2^L(M(k+1,k+2+L)+1)>3^{k+L}.
$$
The bottom cutoff $2^k$ never has such a run. See
[RunWindow](../lean/Collatz/RunWindow.lean),
`window_size`, `window_run` and `maximum_run`.

## A search with one candidate per fall position

Filter [the one-fall list](../lean/Collatz/BinaryRoot.lean)
for $k+1$ bits and $L$ extra steps by the size test and add one
to each surviving row. This gives every desired cutoff using at
most $k+2$ binary congruences. If nonempty the largest cutoff
ends at the **unique** band maximizer. Every competing maximizer
would pass the same test, and the largest such row beats every
smaller row at this column.

At $k=22$, $L=2$ the list is $[7456540,7643136]$. Hence
$M(23,26)=T^{26}(7643135)=96499056779$. See
[RunSearch](../lean/Collatz/RunSearch.lean), `cutoffs_iff`,
`cutoffs_winner`, `cutoffs22` and `maximum23`. The kernel
checks the list and the winning path. No native check is used.

The [independent scan](../research_directions/inverse-error-2026-12-15/check_runs.py)
updates real column maxima one row at a time. It checks inverse
predictions directly on records and compares the initial run
length (capped at 14) with the formula for every $2\le N<2^{15}$.
It also checks the endpoint equivalence for $2\le L\le13$ and
all 2- through 15-bit starts.

## Two density laws

Fix $L\ge2$. The set of cutoffs $N$ satisfying $R_L(N)$
has **natural density zero**. The set of bit lengths $b$ for
which some $2^{b-1}\le N<2^b$ satisfies it has **natural
density one**. Thus the displayed strict inequality for $M$
holds for a density-one set of bit lengths $b=k+1$.

**Proof.** The first count through $N<2^b$ is at most $(b+2)^2$
by adding the list lengths. For the second, apply
[the earlier finite theorem](../lean/Collatz/FallLengths.lean)
with $g=2$, $s=L+1$, $B=2^{L+3}$. In $2B^j$ consecutive bit
lengths starting at $C\ge5+(L+3)j$, at most $2(B-1)^j$ lack a
one-fall start with $x+1>3\cdot 2^{b-2}$. Such a start passes
the size test. For the density statement take $j$ large enough
to give any prescribed failure fraction, then split long prefixes
into complete blocks, an initial part and a final remainder.
See `near_cutoff` and `empty_bands` in [RunSearch](../lean/Collatz/RunSearch.lean)
and `typical_of_blocks`, `typical_runs`, `typical_maximum`,
`sparse_runs` and `typical_cutoffs` in
[RunDensity](../lean-mathlib/CollatzAnalysis/RunDensity.lean).

### Growing lengths [NoLean]

In the dyadic range $2^H\le b<2^{H+1}$ let $L=L(H)\ge2$
with $2^L=o(H)$. The [overlapping position estimate](../research_directions/word-growth-2026-12-13/NEAR.md#2-overlapping-positions-give-a-stronger-range)
with $g=2$ and $s=L+1$ supplies the same close one-fall
start for all but a vanishing fraction of these $b$. This gives
runs of at least $L+1$ at some cutoff for almost every bit length
in this range. For instance one can take the integer part of
$(1-\epsilon)\log_2 H$ for fixed $0<\epsilon<1$ and large $H$.
The step using overlapping positions is a written argument.
The fixed-length density theorems above are formalized.

## Relation to earlier work and limits

The parity blocks of [Terras](https://doi.org/10.4064/aa-30-3-241-252)
and the comparison of paths to one target in
[manuscript 207](https://rstation.ai/problems/collatz/papers/207/v1)
provide context. [Inselmann](https://arxiv.org/abs/2402.03276)
studies typical **starts**. Here we count table sizes and
bit lengths, and use exceptional starts to detect the failure
of an inverse test against all rivals. Within the project the
new step is the equivalence between a single high endpoint and
a string of record misses in a changing table. It transfers
the earlier one-fall search and supply estimates directly.

**Open question** What happens at the **next** run of records,
after the first interruption? The proof propagates a comparison
with all two-fall rows for one more date. Once this comparison
fails it gives no description of later runs. A separate question
is whether those misses are permanent at the original cutoff.
Neither density law implies unbounded height on any one fixed row.
