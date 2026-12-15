# Eventual periodicity of the inverse error for each start

[Guide](../guide/repeating_error.md) · [Chapter 37](../lean/book/Chapter37.html) ·
[Exact estimates](exact_inverse.md) · [Research log](../research_directions/inverse-error-2026-12-15/README.md)

At target $y_n=T^n(x)$ and deadline $n$, let $A_n$ be the
least visiting source, $B_n$ the least source attaining the
greatest multiplier $q_n$ and $D_n=\lfloor y_n/q_n\rfloor$.
The integer profile is $P_n=2^n q_n$. At any target $y$ write
$E(n,y)$ for the estimate minus the least visiting source.

**Theorem (core Lean).** For every natural $x$ the triple
$(A_n,B_n,D_n)$ eventually repeats with a common positive
period. So do all the sequences $E(n,y_n+r3^n)$, with the
**same** starting date and period for all $r\ge0$.
On escape we can use period one. There is no general upper
bound here on the date of stabilization. This statement does
not imply any periodicity of the orbit itself.

## A finite preparation time for all winners

Put $K=\lfloor10\max(x,3\cdot2^{499})/9\rfloor$.
[The bound on the estimate](../lean/Collatz/WorstRow.lean)
gives $D_n\le K$ at every date. In particular every
maximizing source is at most $K$.

A start $v$ is eligible if it reaches $y_n$ in at most $n$
steps. Each start remains eligible after its first eligible
date by following the common suffix. By finiteness there
is a date $m$ at which all starts up to $K$ that ever
become eligible have done so. The least row is then fixed.
See `ready_exists` and `Ready.row` in [ReadyRows](../lean/Collatz/ReadyRows.lean).

**Theorem (core Lean).** If $x$ escapes and $m$ is such a
date, then all maximizing visits at $m+d$ are exactly the
extensions by $d$ steps of the maximizing visits at $m$,
including all ties. In particular
$$
                 P_{m+d}=P_m\,3^{h_d(y_m)}
$$
where $h_d$ counts rises in $d$ steps. The preferred
source wins forever on its own row.

Indeed an escaping path has no repeated height. A later
winner has an earlier visit by $m$ and its later visit is
forced to be that unique extension. The common suffix
multiplies all scores by the same factor. Maximizers at
$m$ can all take the extension. This proves both
directions. Loss at an earlier prefix of the selected
row would persist, contradicting its later wins. The
[earlier result for strictly earlier arrivals](../lean/Collatz/FixedRivals.lean)
compares the optimal scores. Here the deadline is inclusive
and we keep the whole set of winning visits.

## Two error constants on an escape

**Theorem (core Lean).** If $x$ escapes, then there exist
$a,b,D$ and $N$ such that for all $n\ge N$,
$$
        (A_n,B_n,D_n)=(a,b,D),\qquad a\le b<D .
$$
For $r=0$ the error is $D-a$. For **every** $r>0$
we have $E(n,y_n+r3^n)=D-b>0$.

Once all maximizers extend, the ratio $y_n/q_n$ cannot
decrease. Its numerator gets multiplied by the suffix
multiplier plus a nonnegative contribution, and its
denominator by just the multiplier. Its integer part
is bounded by $K$ and eventually constant. If $D=b$,
a maximizing visit from $b$ has positive rounding room.
[The height bound](exact_inverse.md#the-largest-height-with-zero-error)
would bound $y_n$ by a constant depending on $b$, which
is impossible on escape. Finally apply the [ternary
shift formula](target_shifts.md) for all positive shifts.
See `steady_escape`, `Steady.strict` and `escape_constants`
in [SteadyEstimate](../lean/Collatz/SteadyEstimate.lean).

## The periodic case and the two clocks

For fixed $y$, all possible winners and least starts
are at most $y$ by the empty path. Eventually all such
sources that reach $y$ have arrived. Each maximizing
visit selected by the tie rule is the source's first visit
to $y$. A second one includes a positive loop. Its
multiplier is strictly less than one by the shifted growth
comparison and the distinct powers of two and three.
So extra time cannot improve either contest once all
these first visits have occurred. See `CompleteAt.winner`
in [FixedTarget](../lean/Collatz/FixedTarget.lean).

Take a maximum waiting time over the finite set of
heights visited by a repeating trajectory. If dates
$i<j$ have the same height, then $j-i$ is a valid
eventual period for all the answers. Combining with
the escape case proves `periodic_answers` and
`periodic_errors`. Reaching one is equivalent to the
eventual triple $(1,1,1)$ by `steady_one`.
By [Chapter 36](exact_inverse.md), eventual **zero error**
alone suffices for a positive start. The recurrence of
some positive error alone cannot be used in this argument.

## When do errors become compulsory at first arrival?

Take the finite table $0\le x<N$. A height is new on
its first occurrence in the table. Use the least
winning row $x$ when the first date $n$ is tied.
Then $x=A_n$. At $n>0$ the height is outside the
initial interval and $x$ is positive. A visit from
$x$ by that date cannot be any shorter.

**Theorem (core Lean).** Zero error on such a discovery
requires $n<2r(x)+3$, with $r(x)$ the number of trailing
binary ones. Indeed the exact witness from $x$ must
have length $n$, so apply the [duration estimate](exact_inverse.md#paying-for-a-change-of-row).
For $N\le 2^k$ every discovery at $n\ge2k+3$ has positive
error, even before the permanent winners have emerged.
See `first_exact_length` and `first_late_error` in
[DiscoveryErrors](../lean/Collatz/DiscoveryErrors.lean).

## A stable list for each finite table

At date $n$ order the newly discovered heights by
their first source $x$. Record the triples
$(x,u,v)=(x,D_n-x,D_n-B_n)$, where the subscripted
quantities are evaluated on the path from $x$.

**Theorem (core Lean).** This computable list is
eventually constant with $0<v\le u$ on every entry.
It is empty at some date iff every row in the table
is bounded. The winning source can be recovered as
$B_n=x+u-v$. At this same deadline the missed cutoffs
are exactly $x<M\le x+u$.

The [first-arrival theorem](../lean/Collatz/FirstRows.lean)
already gives a stable list of **rows**, one per
escaping component present in the table. Apply the
escape result above simultaneously to the finitely
many permanent representatives. The cutoff formula
follows from $A_n=x$. See `stable_list`,
`reading_miss` and `reading_winner` in
[DiscoveryErrors](../lean/Collatz/DiscoveryErrors.lean).

## What this changes

[207](https://rstation.ai/problems/collatz/papers/207/v1)
uses comparison with competing starts on lifts and an
absolute representative on an escaping component. We
use finite eligible sets with a moving target and
deadline. The conclusion is about the sequence of three
specific integer answers and the errors of the new
heights. In the [linear lower bound](bounded_winners.md)
the input is allowed to change with the deadline. That
written argument [NoLean] is independent of all proofs
here.

**Open question** How do these lists change when the
cutoff is increased by one? Stability for a fixed table
alone supplies no bound on changes across different
tables.

## Verification

The [core receipt](../lean/fall_clock_verification.txt)
contains the axiom queries. All four modules replay in
the kernel without native computation or Mathlib.

```sh
cd lean
lake build Collatz.DiscoveryErrors
lake env leanchecker -v Collatz.ReadyRows Collatz.SteadyEstimate Collatz.FixedTarget Collatz.DiscoveryErrors
```
