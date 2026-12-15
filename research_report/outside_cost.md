# The last exit, a short correction list and a criterion for first visits

[Guide](../guide/outside_cost.md) · [Chapter 43](../lean/book/Chapter43.html) ·
[First-date comparison](first_winners.md) · [Earlier fall bound](fall_charges.md)

For $s\le n$ write $T^s(x)=y$, $h$ for the number of rises
and $f=s-h$ for the number of falls. Let $D_n(y)$ be the floor
of $y$ divided by the largest $3^h/2^s$ among all such visits.
The table has rows $0\le x<N$. We call $y$ missed by $n$ when
it has appeared there but $D_n(y)\ge N$. The word “missed”
concerns this test and this deadline.

## Half a row

**Theorem.** Suppose $x<N$ and every positive step of the
visit lands at least at $N$. Write $d=N-x$. If $f\le2d$ then
$$
          2^s(y+1)\le (x+1+f/2)3^h\le (N+1)3^h .
$$
If the visit is missed by $n$ then
$$
  x\equiv3\pmod4,\quad 3x+1\ge2N,\quad
  f\ge2d-1,\quad h\ge3d+1,\quad s\ge5d .
$$

**Proof.** At an intermediate state $z$ let $p$ be the
multiplier so far. The quantity $(z+1)/p$ starts at $x+1$,
is constant on rises and increases by $1/p$ on falls.
While at most $2d$ falls are being charged, just before
the next fall the inductive upper bound is at most $N+1/2$.
Also $z\ge2N$. Hence $1/p\le(N+1/2)/(2N+1)=1/2$.
This proves the first display. For $f\le2d-2$ it gives
$2^s y<N3^h$, a successful prediction by $s$ and hence by $n$.

A missed path of this kind takes at least two steps.
A fall at the start would return inside the table,
and one rise alone gives a successful prediction.
An initial rise followed by a fall would send a positive
$x$ to $(3x+1)/4\le x$. The two initial rises imply
the residue and size conditions.

Let $P_i$ be $2^i$ times the best multiplier for the height
at step $i$ by that date. For $h_i$ rises the
[earlier induction](corner_records.md) gives
$3\cdot2^i T^i(x)\le P_i(3x+h_i)$.
This inequality is strict at the second step, since
$4T^2(x)=9x+5$ and $P_2\ge9$. Strictness persists.
On a fall the left side stays fixed and $P$ cannot decrease.
On a rise the left side triples and adds $3\cdot2^i$,
whereas $P_{i+1}\ge3P_i$ and $P_i\ge2^i$.
Thus $3x+h\le3N$ would again give a positive prediction.
Add the two integer bounds to get $s\ge5d$.

See [OutsideCost](../lean/Collatz/OutsideCost.lean)
(`outside_credit`, `outside_miss`) and
[LastExit](../lean/Collatz/LastExit.lean)
(`last_exit`, `missed_counts`). At $N=28$ the visit
from 27 to 71 has $d=1$, $h=4$, $f=1$ and $s=5$.

## Sparse corrections at a fixed cutoff

For an arbitrary missed visit, start again at the last
state $x<N$ before or at its end. This suffix meets the
preceding hypotheses with no increase in duration or fall
count. In particular this is a bound on the distance of a
**sufficient** source. The earlier [quarter bound](fall_charges.md)
for $D_n(y)$ minus the minimum start remains a different statement.

**Theorem.** To correct the prediction, try the rows
$$
    x=N-1-(N\bmod4)-4j,\qquad
    0\le j< \left\lfloor
    \frac{\min(w,\lfloor(N+2)/3\rfloor)+3-(N\bmod4)}4
    \right\rfloor .
$$
Take $w=\lfloor n/5\rfloor$ to recover exactly all heights
seen by $n$, using at most $\lfloor(n+15)/20\rfloor$ rows.
Take $w=\lceil b/2\rceil$ to include every visit with at
most $b$ falls, using at most $\lceil b/8\rceil$ rows.
These are forward searches in addition to the inverse test.

**Proof.** The formula enumerates exactly those $x<N$
satisfying $N-x\le w$, $x\equiv3\bmod4$ and $3x+1\ge2N$.
Apply the last-exit result and use soundness of the inverse test.

For $N=2^k$ with $k>0$, this second choice gives the exact
**running maximum** at every deadline through $S_b(k)$,
the latest time achievable in the $k$-bit band with at most
$b$ falls. For $3b<2N$ the [clock theorem](fall_clock.md)
gives such a path at the first attainment of that maximum.
For $3b\ge2N$ we have $w\ge\lceil N/3\rceil$, so the list
already covers every possible last exit of a miss. Compare
the maximum with any threshold at each of the deadlines to
recover its first crossing. No claim about the last column
alone follows from this argument.

See [SparseRepair](../lean/Collatz/SparseRepair.lean),
`tries_iff`, `try_budget`, `try_time`, `repair_visit`, `repair_all`,
`repair_maximum` and `repair_first`.

## First visits with the best multiplier

**Theorem.** Let a first appearance at date $t$ come
from $x<N$ with $f\le2(N-x)$ falls. This path gives
the best multiplier by $t$ and $D_t(y)\le N$. If it
also wins the tie by least start, it wins the inverse
comparison including ties (`¬Loss x t`).

**Proof.** First appearance precludes a return to the starting
interval, so the shifted quotient is at most $N+1$.
A strictly better multiplier would give a competing start $v$
with $v+1<N+1$ by the shifted lower bound. By
[trimming](../lean/Collatz/FreeTest.lean) first, we may
choose the competitor with at most as many rises, still with a
strict advantage. It must therefore arrive earlier, which is
impossible. Tied multipliers have equal time and equal counts
by unique factorization. A smaller start would be inside
the table. See [ShortWinner](../lean/Collatz/ShortWinner.lean),
`short_pass`, `short_winner` and `short_estimate`.

**Corollary.** If a first visit with at most two falls
is missed, then $x=N-1$, $4\mid N$, $D_t(y)=N$ and the
visit is unique in the table by that date. For a strict
record with at most two falls the visit is missed iff
$x=N-1$ and $f>0$.

Indeed $2d-1\le f\le2$ forces $d=1$. Any tied arrival
with at most two falls must have the same start. With
at least three falls a rival $v<N$ would satisfy
$$
  2^t(T^t(v)+1)\le3^{t-3}(v+8)
   \le 3^{t-3}(N+7)<3^{t-2}N\le2^t(y+1)
$$
since $N\ge4$. Conversely if the last row sets a record
with one or two falls, its multiplier is best. Prediction
would require one of [two ending patterns](corner_records.md).
Only an all-rise word among these can set a strict record.
See [FewRecords](../lean/Collatz/FewRecords.lean),
`few_unique` and `short_record`.

## Relation to prior work and scope

The multiplier and additive term are the classical affine
description of an iterate. See the [references on finite
words](../lean/book/related-work.html) and the
[earlier comparison](fall_charges.md). The first-arrival
argument uses a fixed cutoff, with the right to restart inside
it. It connects the earlier comparison for complete binary
blocks to a fall criterion for **arbitrary** table sizes.
The row count is for this particular inverse prediction
problem. It is not a count of the inputs needed to verify
convergence below a given bound. All the theorems above
are checked in the core Lean project.
