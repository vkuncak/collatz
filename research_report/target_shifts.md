# When does a best multiplier give a least starting value?

[Guide](../guide/target_shifts.md) ·
[Chapter 25](../lean/book/Chapter25.html) ·
[Uniform error](recovery_rows.md) ·
[Words and first arrivals](first_winners.md)

Fix the shortcut deadline $n$. Write $a_n(y)$ for the
least nonnegative start reaching $y$ in at most $n$ steps.
The largest multiplier $3^h/2^s$ of such a visit is
$P_n(y)/2^n$, where $s$ counts steps and $h$ counts odd
inputs. Write $b_n(y)$ for the smallest start attaining
this multiplier. Every target has the empty path.
The [inverse test](corner_records.md) uses
$$
  D_n(y)=\lfloor 2^ny/P_n(y)\rfloor,\qquad
  E_n(y)=D_n(y)-a_n(y).
$$
We distinguish two sources of error. The choice of
path costs $b-a$. Ignoring the additive constant on
that path costs $D-b$. Both are nonnegative. Subscripts
are omitted when $n$ is fixed.

## Strides and their separation

**Lemma (Lean).** On moving from $y$ to $y+3^n$ all visits
correspond bijectively with the same time $s$ and odd count $h$.
Their starts increase by $L=2^s3^{n-h}$. The smallest stride
is $S=6^n/P_n(y)$, an integer. Distinct strides differ by
more than $q=\lfloor n/3\rfloor$.

Indeed the move adds a multiple of $2^s$ to the start,
so it preserves the parity word and has the required effect
on the endpoint. Conversely a start below $L$ ends below
$3^n$ by `block_ceiling`. We can subtract $L$ from every
start at the higher target. A path's stride times its
multiplier equals $3^n$.

To separate $2^s3^a$ and $2^t3^b$, take $s\le t$.
Here $s,t\le n$ and $s+a,t+b\ge n$. If $s+\min(a,b)\ge q$,
the common divisor $2^s3^{\min(a,b)}$ is at least $2^q>q$.
Otherwise $s+b<q$ and $a\ge n-q+b+1$. In groups of three
factors $8\le9$ gives $2^n\le3^{n-q}$, so the first stride
is at least $3\cdot 2^n3^b$, and the second at most $2^n3^b$.
See [StrideGap](../lean/Collatz/StrideGap.lean),
`stride_down`, `stride_exact` and `stride_separation`.

## One period suffices

**Theorem (Lean).** For each $y\ge0$,
$$
 a_n(y+3^n)=b_n(y)+S,\qquad
 D_n(y+3^n)=D_n(y)+S .
$$
For **every** $z\ge3^n$, every visit to $z$ by the
deadline from $a_n(z)$ attains its best multiplier.

First, the exact computation of $a$ follows the tree of
predecessors, taking the minimum with the empty path.
This gives `leastInput`. The condition $a<N$ agrees with
a visit from the first $N$ starts by `least_seen`.

Take a path to $y+3^n$ from its least start. Lower it to
a path to $y$ from $v$ with stride $L$. By the old
[bound on additions](corner_records.md#correcting-the-last-few-rows)
we have $b\le D\le v+\lfloor s/3\rfloor$. If $L>S$ then
$v+L>b+S$, which is impossible. Thus the lowered path
is maximizing. A smaller maximizing start would also beat
the translated path. This gives $v=b$ and the formula for
$a$. Since $P_n$ has period $3^n$ and $S$ is integral,
the estimate moves by $S$ as well.
See [LeastShift](../lean/Collatz/LeastShift.lean),
`shifted_origin`, `Preferred.step` and `one_shift`.

## A finite test for the largest error

**Theorem (Lean).** For every $y\ge0$ and $r\ge1$,
$$
 a_n(y+3^n r)=b_n(y)+Sr,\qquad
 E_n(y+3^n r)=D_n(y)-b_n(y).
$$
Thus one shift decreases the error by $b_n(y)-a_n(y)$
and every further shift leaves it unchanged. In particular
$E_n(y)\le E_n(y\bmod 3^n)$. A bound at all targets
is equivalent to the same bound in the first period.

This follows by iteration, using $b=a$ after the first
shift. See `Preferred.progression`, `excess_eq_iff`,
`excess_stable`, `excess_mod` and `excess_bound`.
The reduction is exponential in the deadline.

**Example (Lean).** At time five, 27 reaches 71 with four
odd steps. The minimum is 27 and $D=28$. This attains
the global upper bound of one at that deadline
(`error71`, `worst_five`).

**Finite check [NoLean].** [Direct forward enumeration](../research_directions/rival-ranges-2026-12-14/shift.py)
checks three periods for $0\le n\le10$. A maximizing
source is at most $y$ by the empty path and the
nonnegative additive term, so starting below $3^{n+1}$
suffices. There were [no strict decreases](../research_directions/rival-ranges-2026-12-14/shift.txt)
in that range. The [general comparison](clock_agreement.md)
now settles every target through deadline 1,024 by a
different method in Lean, with a separate native check.

## A family with error five

**Theorem (Lean).** Put $N_r=2^{46}+2^{57}3^{19}r$ and
$y_r=659595565270016+3^{57}r$ for $r\ge0$.
Among all $x<N_r$ the only visit to $y_r$ by time 57 is
from $N_r-5$ at time 57. The inverse estimate misses this
target exactly for the five table sizes $N_r-4,\ldots,N_r$.

The [original example](recovery_rows.md) gives $a=b=N_0-5$
and $D=N_0$. With 38 odd inputs the stride is $2^{57}3^{19}$.
Apply the theorem above. For uniqueness, lower any
visit by $r$ periods. Its start drops by at least
$Sr$, so this gives a visit from below $N_0$ at the
original target. Its time and word are fixed there.
The general interval of missed sizes is $a<N\le D$.
See [MissIntervals](../lean/Collatz/MissIntervals.lean),
`miss_period`, `misses46`, `only46_step` and `first46_step`.

This is an infinite family of general table sizes.
The shift alone leaves the error unchanged. For unbounded
errors see [bounded winners](bounded_winners.md). The table
sizes in that construction are also unrestricted.

## Relation to prior work

The affine lift is classical. Compare the coding of
[Terras](https://doi.org/10.4064/aa-30-3-241-252)
and [Bernstein and Lagarias](https://doi.org/10.4153/CJM-1996-060-x),
and the [earlier inverse comparisons](multiplier_order.md#relation-to-earlier-work).
The result here combines the stride separation with a
uniform estimate for additions to compare linear
multipliers with **actual** least starts at a fixed deadline.
We do not assert priority.

The [written construction](bounded_winners.md) [NoLean]
answers the question about additions. Their contribution
alone can grow at least linearly in the deadline. It
occurs on arbitrarily large targets with the right row.

**Open question** Can the maximizing path ever require a
strictly larger start than the minimum? The test is now
confined to $y<3^n$ and $n>1024$. The
[equivalent question on starts](clock_agreement.md#a-general-equivalence-with-periodicity)
is whether the first-visit test ever changes under a
shift of the starting value by one binary period.
