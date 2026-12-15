# A fixed delay law and the growth of outstanding misses

[Guide and two examples](../guide/miss_schedule.md) · [Chapter 38](../lean/book/Chapter38.html) ·
[Research log](../research_directions/inverse-error-2026-12-15/README.md)

For the starts $0\le x<N$, let $S_N(t)$ be the set seen
through shortcut date $t$, including date zero. Let
$P_N(t)$ be the predicted set. A height $y$ belongs to
it if the greatest multiplier $q$ of any visit to $y$
by $t$ satisfies $\lfloor y/q\rfloor<N$. Put
$$
                    U_N(t)=|S_N(t)\setminus P_N(t)|.
$$
Both sets grow with time. The difference need not do so.

**Main result (core Lean).** Fix $N$. Every escaping
component present in the table has a single eventual
delay to prediction, either a fixed nonnegative integer
or infinity. If $a$ components escape and $q$ have
infinite delay among them, the three counts
$|S_N(t)|,|P_N(t)|,U_N(t)$ eventually increase by
exactly $a,a-q,q$ per step, respectively.

## Which rows supply predictions?

The [finite prediction identity](../lean/Collatz/PartialPeriod.lean)
says that a prediction by $t$ is equivalent to a witness
$T^i(v)=y$, $v<N$, $i\le t$, with
$$
       C_i(v)=2^iT^i(v)/3^{h_i(v)}<N,
$$
where $h_i$ counts odd inputs. This is a separate
inequality for the witness. Another row reaching $y$
earlier may fail it. Along a fall $C_i$ is unchanged.
Along a rise its increment is $2^i/3^{h_i(v)+1}$.
Once a row exceeds or attains the cutoff it stays out
of the comparison for **new** predictions by that row.
Old predictions persist.

Call $v$ active at $N$ if $v<N$ and $C_i(v)<N$ for
every $i$. A component is visible if it contains such
a row. Of the $N$ rows, those which cease to be active
have a final retirement date in common, meaning an
upper bound on their first failures. The bound is
existential. See `prediction_path` and `retirements` in
[DatedPrediction](../lean/Collatz/DatedPrediction.lean).

## The delay of every late discovery in one component

Eventually the only first sources are the permanent
representatives, one per escaping component, by
[the first-arrival theorem](../lean/Collatz/FirstRows.lean).
For a permanent representative $x$ put $y_n=T^n(x)$.
Every visit from the table to $y_n$ takes at least
$n$ steps. Hence for all sufficiently large $n$, a
prediction at **any** deadline for $y_n$ must come
from an active row.

**Theorem (core Lean).** If the component is visible,
let $d$ be the minimum of the nonempty set
$$
 \{s-i:T^s(v)=T^i(x),\ v\text{ active at }N\}.
$$
Then for every sufficiently large $n$ and every $t$,
$$
                   y_n\in P_N(t)\quad\Longleftrightarrow\quad n+d\le t .
$$
If invisible, every sufficiently late $y_n$ is absent
from $P_N(t)$ for **all** $t$.

An active witness realizing the minimum can append
every common suffix without retiring. Conversely any
prediction of a sufficiently late $y_n$ supplies a
candidate difference at least $d$. This proves both
directions at once. The first date of prediction is
therefore exactly $n+d$ (`delay_first`). The theorem
concerns each late discovery, with one delay shared
by all of them. See `delay_law`, `no_delay` and
`late_prediction` in [DatedPrediction](../lean/Collatz/DatedPrediction.lean).

## From a delay to an exact integer growth rate

Let $W(n,t)$ count the heights discovered at $n$ and
missing at $t$, and $U(n,t)$ those discovered by
$n$ and missing at $t$. In particular $U_N(t)=U(t,t)$.
All counts are of distinct heights. For some $s$,
$$
               W(n+1,t+1)=W(n,t)\qquad(n\ge s,\ t\ge0).
$$
In fact the lists of **sources** agree by
`InStep.shift` in [MissSchedule](../lean/Collatz/MissSchedule.lean).
This follows from the delay law for each of finitely
many permanent representatives.

For all sufficiently large $t$, $U(s,t)$ stays fixed
and $W(s+1,t+1)$ equals the number $q$ of invisible
components represented by these rows. This uses only
finiteness of the old heights and persistence of each
positive prediction. Match all later layers by the
shift identity. We obtain
$$
                 U(n+1,t+1)=U(n,t)+q
$$
for all $n\ge s$ and sufficiently large $t$.
Specializing to the diagonal proves the main result
for $U_N$. Subtract from the known affine count of
actual discoveries. The predicted set is a subset
by soundness, so its size increases eventually by
$a-q$. See `InStep.diagonal`, `miss_rate_iff` and
`two_rates` in [MissGrowth](../lean/Collatz/MissGrowth.lean).

The exact number $q$ is characterized by a list
without duplicates of all permanent first sources
whose components have no active row. Existence of
a finite list in this formulation is not a finite
decision procedure for its membership predicate.

## The very same heights at two cutoffs

**Theorem (core Lean).** For $9\le i\le55$ put
$y_i=T^i(31)=T^{i+3}(27)$. These 47 heights are distinct.
At cutoff 28 the first date is $i+3$ and there is no
prediction at any deadline. At cutoff 32 the first date
is $i$ and the first prediction is at $i+3$.
In particular 4,616 is a new five-bit running maximum
at 42, first predicted at 45.

The [existing sole-visit proof](../lean/Collatz/OnlyVisit.lean)
handles cutoff 28. For cutoff 32, append $55-i$ steps
to any visit by $i+3$. It reaches 46 by date 58.
The [earlier screen for 46](../lean/Collatz/ScreenRivals.lean)
allows only rows 27 and 31 and determines both visit
lengths. Now $C_9(31)\ge32$ and $C_{58}(27)<32$.
Monotonicity supplies the whole interval.
See `same47` and `peak_three_later` in [ThreeLater](../lean/Collatz/ThreeLater.lean).

## The count at every deadline for two tables

**Theorem (core Lean).** With $z_+=\max(0,z)$, for
every $t\ge0$,
$$
 U_{28}(t)=\min(54,(t-4)_+),\qquad
 U_{32}(t)=\min(3,(t-8)_+,(58-t)_+).
$$

Below 28 every miss is on row 27 at a date in
$[5,58]$ by the cutoff comparisons and the closed
set of 35 heights visited by smaller starts.
Those heights are all predicted by step four. For
cutoff 32, the extra rows 28, 29 and 30 are in this
set after one step. Row 27 supplies its predictions
through date 58, entering the set at 59. Row 31
predicts through step eight, then its discoveries
at dates 9 through 55 are delayed by three steps
and at 56 it is in the set too.

Thus count the first dates $5\le i\le\min(t,58)$
on row 27 and $\max(9,t-2)\le i\le\min(t,55)$
on row 31. The earlier dates cannot give additional
misses by the short cost bound. See `missed28`,
`missed32`, `interval_misses`, `count28` and `count32`
in [TwoTables](../lean/Collatz/TwoTables.lean).

## Relation to the earlier questions

The [allowances in 207](https://rstation.ai/problems/collatz/papers/207/v1)
let competing paths take extra time. Here a fixed
initial interval is used throughout, and the event
is the first positive **prediction** of each new
height. [The earlier discovery count](discovery_sums.md)
also counts each height once, in a growing table with
a weight on the height. Here the table size is fixed
and the time grows. We make no independence assumption
on competing trajectories.

**Open question** Can the rate $q$ be positive for
any cutoff? Even $q=0$ leaves room for many permanent
misses at individual heights, as the example shows.

## Verification

The [axiom receipt](../lean/fall_clock_verification.txt)
covers the new proofs. The finite checks use kernel
reduction. No Mathlib or native evaluation is required.

```sh
cd lean
lake build Collatz.TwoTables
lake env leanchecker -v Collatz.DatedPrediction Collatz.MissSchedule Collatz.ThreeLater Collatz.MissGrowth Collatz.TwoTables
```

[The next chapter](component_thresholds.md) shows that
existence of a positive rate at some cutoff is equivalent
to existence of an escaping trajectory. It remains open
whether either exists.
