# The two cutoffs of an escaping component

[Guide](../guide/component_thresholds.md) · [Chapter 39](../lean/book/Chapter39.html) ·
[Research log](../research_directions/inverse-error-2026-12-15/README.md)

Fix the shortcut $T$. Use the [actual and predicted sets](miss_schedule.md)
$S_N(t)$ and $P_N(t)$ for $0\le x<N$ and $0\le i\le t$.
For each $y$ let $A_t(y)$ be the least start reaching it by
$t$, and $B_t(y)$ the least start attaining the greatest
multiplier $p_t(y)$ among these visits. Write
$D_t(y)=\lfloor y/p_t(y)\rfloor$. Thus membership in the
two sets is given by $A_t(y)<N$ and $D_t(y)<N$ respectively.
We have $A_t(y)\le B_t(y)\le D_t(y)$.

**Summary (core Lean).** For each escaping component the
table sizes giving a positive contribution to the eventual
growth of $|S_N(t)\setminus P_N(t)|$ form a single finite
nonempty interval of integers. If any trajectory escapes,
one table loses all sufficiently high records, even with
unlimited extra time. Increasing the cutoff instead lets
the inverse estimate give a finite certificate of a bound
on all future heights of the original table.

## An estimate with no deadline

Paths belong to the same component when they ever meet.
Every path in an escaping component eventually exceeds
each bound. Let $a$ be its least element. Let $b$ be
its [best unrestricted start](../lean/Collatz/BestSource.lean),
breaking multiplier ties by the smaller start. For every
$i$ the visit from $b$ to $T^i(b)$ wins against **all**
visits, including later ones. Thus whenever $t\ge i$,
$$
 B_t(T^i(b))=b,\qquad
 D_t(T^i(b))=\left\lfloor\frac{2^iT^i(b)}{3^{h_i(b)}}\right\rfloor
$$
with $h_i(b)$ the number of odd steps. The integer on
the right is eventually constant by [the result for fixed
paths](repeating_error.md). Write $D$ for this constant.
It is strictly larger than $b$ by the same result, which
uses the [height limit for exact estimates](exact_inverse.md).

For each $x$ in this component there is an $L$ such that
for all $n\ge L$ and all $t\ge n+L$,
$$
   (A_t,B_t,D_t)(T^n(x))=(a,b,D),\qquad a\le b<D.
$$
Take a common tail with $a$ and $b$, go far enough for
the estimate on $b$ to settle, and allow the two fixed
differences in arrival times. At the original deadline
$t=n$ the eventual triple on $x$ need not be identified
by this argument. The constants $a,b,D$ are unique and
unchanged by replacing $x$ with a meeting path.

Applying the [uniform inverse estimate](rival_ranges.md)
at one such common visit gives
$$
 D\le\left\lfloor\tfrac{10}{9}\max(a,3\cdot2^{499})\right\rfloor .
$$
For every positive integer $q$ all components with
sufficiently large $a$ satisfy $q(D-a)\le a$.
These assertions require no assumption on how many
escaping components exist. See `cost_exists`,
`ComponentCost.full`, `ComponentCost.strict`, `ComponentCost.cap`
and `relative_threshold` in [ComponentCost](../lean/Collatz/ComponentCost.lean).

## The interval of table sizes

**Theorem (core Lean).** In a given escaping component
actual visits are unbounded in height exactly when $a<N$,
predicted visits exactly when $D<N$. Its contribution
to the eventual per-step increase in outstanding misses
is therefore one for $a<N\le D$ and zero otherwise.

For the second assertion, if $D<N$, row $b$ is active.
Its unrounded cost is nondecreasing and eventually has
integer part $D$. Conversely any active row in this
component supplies predictions on a common tail. Allow
enough time to include $b$ as well. The integer estimate
there is $D$ and must be below $N$. Only finitely many
predictions can come from rows that retire. This proves
the assertion even for heights away from the reference
path. Apply the [delay law](miss_schedule.md) to count
the misses, using one representative per component.

Intervals can overlap. The total rate is the number
covering $N$. A positive rate is equivalent to membership
in their union. See `ComponentCost.visits`, `ComponentCost.high`,
`ComponentCost.forever` and `miss_rate_positive` in
[EntryCutoffs](../lean/Collatz/EntryCutoffs.lean).

## Two global thresholds

Suppose an escaping start exists. Write $x$ for the least
one and $d$ for the **minimum of $D$ over all escaping
components**. We do not assume the two minima occur in
the same component. Every $b$ above is escaping. Hence
$x\le b<D$ and $x<d$. The component of $x$ provides
the same upper bound on $d$ as for $D$ above with $a=x$.

The actual maximum grows without bound exactly when $N>x$.
The predicted maximum grows without bound exactly when
$N>d$. Indeed, in a finite table, all sufficiently high
visits lie on escaping paths. The other paths repeat.
It now suffices to apply the interval theorem. When the
predictions are bounded their entire set eventually
stabilizes, by inclusion and finiteness.
See `global_thresholds`, `fixed_predictions` and
`escape_table` in [GlobalCutoff](../lean/Collatz/GlobalCutoff.lean).

## Boundedness from misses and records

At $N=x+1$ only row $x$ escapes. It supplies one new
height at every step. Eventually all other rows supply
none. Both the total number of heights and the number
missed then grow by exactly one per step. The predicted
set stabilizes. Choose any bound above all predictions.
The largest height at the first date the table exceeds
that bound sets a new record and will never be predicted.

**Theorem (core Lean).** The following conditions are equivalent.

1. Every trajectory is bounded.
2. For every $N$, if actual heights are unbounded then
   predicted heights are unbounded.
3. For every $N$ there is a $B$ such that every new
   running maximum exceeding $B$ is eventually predicted.
4. For every $N$ the outstanding count $|S_N(t)\setminus P_N(t)|$
   is bounded in $t$.

Under boundedness, every fixed table sees only finitely
many heights. If boundedness fails, the table through
the least escaping row violates all three tests.
See `bounded_by_prediction` in [GlobalCutoff](../lean/Collatz/GlobalCutoff.lean)
and `FirstEscape.rates`, `FirstEscape.records`,
`bounded_by_records` and `bounded_by_misses` in
[RecordMisses](../lean/Collatz/RecordMisses.lean).
All three tests allow nontrivial cycles.

## A larger table at the same deadline

Say that size $M$ covers size $N$ when $S_N(t)\subseteq P_M(t)$
for **every** $t$. For every fixed positive integer $q$
the size $M=N+\lfloor N/q\rfloor$ suffices for all large $N$.
In fact, for $A=A_t(y)<N$ sufficiently large the uniform
bound gives $D_t(y)-A\le\lfloor A/q\rfloor$. The remaining
finitely many $A$ have estimates bounded independently
of $t$ and $y$. Directly from the explicit cap, $M=2N$
suffices whenever $N\ge2^{500}$.

Write $r_N$ for the eventual rate of growth of $|S_N(t)|$
and $q_N$ for the rate of outstanding misses. The cover gives
$$
                 r_N+q_M\le r_M
$$
because the larger predicted count eventually has
increment $r_M-q_M$. In particular an escaping component
can contribute to the miss rate at **at most one** cutoff
$2^k$ with $k\ge500$. Once present, it is visible at
every higher bit length. This does not show that any of
the intervals $a<N\le D$ contains a power of two.
See `covers_fraction`, `next_bit`, `ComponentCost.one_bit`,
`CoversTable.rates` and `rates_at_bits` in
[LargerTables](../lean/Collatz/LargerTables.lean).

## A certificate for every future height

Write $P(k,t)=\max P_{2^k}(t)$ and $R(k,t)=\max S_{2^k}(t)$.
For $k>0$ the latter is the maximum of $M(k,i)$ over
$0\le i\le t$ by [FirstBand](../lean/Collatz/FirstBand.lean).
Soundness and the cover give
$$
                 P(k,t)\le R(k,t)\le P(k+1,t)
                 \qquad(k\ge500).
$$

**Theorem (core Lean).** Put $C_m=29^m+2\cdot27^m$. If
$k\ge500$, $t>C_m$ and $P(k+1,t)<32^m$, then every height
ever reached from below $2^k$ is predicted in the larger
table by $5m+t-1$ and is strictly below $3^{5m}$.

Indeed $R(k,t)<32^m$. The [volume bound](../lean/Collatz/VolumeHeight.lean)
gives $t$ times the number of new heights at $5m+t$ at
most $C_m$. That number is zero, so no new heights occur
from then on. Apply the cover at the last possible date.
For the numerical ceiling consider a first visit at $i$.
If $i\le t$, use the original height bound. Otherwise
$5m\le t<i<5m+t$. The height $z$ at $i-5m$ is less than
$32^m=2^{5m}$. The [elementary growth bound](../lean/Collatz/TwoSided.lean)
gives $2^{5m}(T^{5m}(z)+1)\le3^{5m}(z+1)$.

Consequently all trajectories are bounded **if and only if**
for every $k\ge500$ there exists an $m$ with
$P(k+1,C_m+1)<32^m$. For necessity use the earlier criterion
for the actual maximum in the larger table. For sufficiency
choose a smaller table containing the given start.
See `peak_sandwich`, `last_discovery`, `all_predictions`,
`peak_ceiling` and `bounded_by_peaks` in
[PeakCertificate](../lean/Collatz/PeakCertificate.lean).

## What this changes

The minimum charge argument of
[Alhawarat and Schimmelpfennig](https://doi.org/10.5281/zenodo.24998185)
and the unrestricted comparison in [manuscript 207](https://rstation.ai/problems/collatz/papers/207/v1)
give context for the [earlier representative theorem](multiplier_order.md#relation-to-earlier-work).
The extra step here is to turn the cost into a cutoff for predictions,
compare two finite tables at the same date and apply the
earlier volume bound to an inverse estimate. There is no
claim of a fast procedure or a proof that a certificate
exists at every bit length. All six new modules use core
Lean, with no native check or external estimate required.

**Open question** Compare the minimum enlargement needed
to cover all visits with that needed just for new running
records. A large error on a height inside a table need
not cost a single extra row. Enlarging a table can also
produce spurious candidates for the original maximum.

**Partial answer.** [The exact early maximum](extra_rows.md)
shows a separation. Through time 51 some arbitrarily
large tables need eight extra rows for all heights
and zero for records.
