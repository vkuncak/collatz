# A small error that can hide the record

[Guide](../guide/corner_records.md) ·
[Chapter 21](../lean/book/Chapter21.html) ·
[Complete periods](first_winners.md) ·
[Power sums](power_limit.md)

Take all $0\le x<N$ and the shortcut map $T$, including $T(0)=0$.
At a deadline $n$ distinguish the set of all values seen through
$n$ from the set first seen at $n$. For each target $y$ let
$$
 P_n(y)=\max_{i\le n,\, T^i(v)=y}2^{n-i}3^{h_i(v)},
 \qquad B_n(y)=
 \begin{cases}0& n=0,\\2P_{n-1}(y)& n>0.\end{cases}
$$
Here $v$ ranges over all nonnegative integers and $h_i$ counts
the odd inputs. The inverse profile $P_n$ includes the empty path.
Predict $y$ by deadline $n$ if $2^ny<NP_n(y)$.
The predicted first date is $n$ exactly when
$$
 NB_n(y)\le 2^ny<NP_n(y).
$$
This test is exact when $2^n\mid N$. We study what happens for
arbitrary $N$. There are two questions. Is this test good enough
to estimate a sum? Is it good enough to find the largest height?

## Correcting the last few rows

**Theorem.** The test gives a subset of the true cumulative set.
Adding the heights visited by time $n$ in the last
$\min(N,\lfloor n/3\rfloor)$ rows restores equality. Outside this
same set of extra visits, first dates agree through $n$ as well.
For both the cumulative set and the layer at $n$ the symmetric
difference has at most $\lfloor n/3\rfloor(n+1)$ members.

Indeed, the test is equivalent to some $x<N$ and $i\le n$ with
$T^i(x)=y$ and $2^iy<N3^{h_i(x)}$. For the forward direction use
a path attaining the maximum. Its source satisfies $3^{h_i}x\le
2^iy$, so lies in range. Conversely use this path as a candidate
in the maximum.

For **every** path, with $y=T^i(x)$, one has
$$
 2^i y\le P_i(y)(x+h_i(x)/3).
$$
Induct on $i$. On appending a fall, the left side stays fixed and
the profile cannot decrease. On appending a rise it triples and
gains $2^i$. The profile at least triples and $P_i(y)\ge 2^i$,
so the increment of $1/3$ inside the parentheses pays for this.
A miss by time $n$ therefore forces $3(N-x)\le h_i(x)\le i$
at every visit up to $n$. For a discrepancy in dates, apply
the same argument at the **true** first date. This also covers
a later predicted date equal to $n$.

The core lemmas are in [PartialPeriod](../lean/Collatz/PartialPeriod.lean),
in particular `prediction_iff`, `profile_cost`, `missed_sources`,
`due_first` and `due_disagrees`. The finite sets and counts are
`restore` and `prediction_count` in
[CutError](../lean-mathlib/CollatzAnalysis/CutError.lean).

## A power sum pays little for these rows

**Theorem.** In either comparison, the absolute error in the sum
of the distinct $s$th powers, $s\ge0$, is at most
$$
 \lfloor n/3\rfloor(n+1)\bigl(N(3/2)^n\bigr)^s.
$$
At zero exponent use $0^0=1$. This follows from the count and
$T^i(x)+1\le (x+1)(3/2)^i$. Put $R=N/2^n$ and
$\eta_s=(1+3^s)/2^{s+1}$. Dividing the bound by
$N^{s+1}\eta_s^n=R^{s+1}(1+3^s)^n$ gives, for $N>0$,
$$
 \frac{\lfloor n/3\rfloor(n+1)}R
 \left(\frac{3^s}{1+3^s}\right)^n .
$$
This tends to zero whenever $R$ stays bounded below by any
fixed positive constant. The comparison is with a **discrete**
prediction, before any replacement of sums by integrals.
See `prediction_error` in [CutError](../lean-mathlib/CollatzAnalysis/CutError.lean)
and `relative_error`, `scaled_strip` in
[CutScale](../lean-mathlib/CollatzAnalysis/CutScale.lean).

## Fifty-four permanent misses

**Example.** With $N=28$, the heights $T^i(27)$ for
$5\le i\le58$ are all different and each has exactly one
visit in the entire infinite table. None is predicted at any
deadline. They include $4616$ at step $45$, the unique maximum
over all rows and times.

At step five the path reaches $71$, with $32\cdot71=2272>
28\cdot81=2268$. Once $2^iy\ge N3^{h_i}$, extending the path
preserves this inequality. A second path to the same target
might still give a prediction. To rule this out, take the closed set
$$
 \{0,\ldots,26\}\cup\{29,32,35,38,40,44,53,80\}.
$$
The path from 27 is outside at step 58 with value 46 and
inside at step 59 with value 23. No visit before entry can
repeat, since determinism would then preclude entry. No
smaller start can reach any such visit either. Check the
maximum through step 58 and use the bound 80 thereafter.
See `sole_before_entry`, `permanent_misses`, `missed_peak`
and `peak28` in [OnlyVisit](../lean/Collatz/OnlyVisit.lean).

## A parity criterion in the least table

**Theorem.** Suppose $x$ is first to reach $y=T^n(x)$ among
starts through $x$, comparing time first and breaking ties by
smaller start. In this smallest table containing $x$, the
prediction at $n$ succeeds exactly for the words
$$
 1^a0^b \quad\text{or}\quad 1^a01\,0^b,\qquad a,b\ge0.
$$
One denotes a rise. Track $D=T^i(x)+1-3^{h_i}(x+1)/2^i$.
Only this visit could certify the prediction by $n$,
so the condition is $D<1$ at the end. Starting at zero,
a rise multiplies by $3/2$ and a fall sends $D$ to $(D+1)/2$.
The first fall gives $1/2$ and either next step gives $3/4$.
Further falls preserve $[3/4,1)$, while a rise leaves it
and $D\ge1$ persists.

If this is a strict new maximum on its own row, only all
rises work. One rise immediately after a fall from $2u$
cannot exceed $2u$ for $u\ge1$. Hence the prediction now
holds exactly when $2^n\mid x+1$. Further, suppose $x$ is
the least source *ever* to reach $y$. The same criterion is
then equivalent to a prediction at **some** deadline, by
persistence on the only possible row. See `corner_rule`,
`corner_peak` and `least_peak` in
[CornerRule](../lean/Collatz/CornerRule.lean).

## Which records can ever be predicted?

Call $(x,n)$ a record if $x>0$, $n$ is the first time $x$
reaches its own all-time maximum, and this maximum strictly
beats every height ever reached from any smaller start.
This definition allows later ties on the same row.

**Theorem.** At a record, a prediction at some deadline
with $N=x+1$ is equivalent to $x+1=2^n$. In that case the height is $3^n-1$.

Indeed, every row at step $n+1$ is strictly below the peak.
The row from $x$ changes value because the peak is positive.
Write $x+1=2^nm$ in the predicted case. If $m\ge2$,
take $q=\lfloor m/2\rfloor$. Then $2^{n+1}q-1\le x$.
Its shifted height at $n+1$ is $3^{n+1}q\ge3^nm$, a
contradiction. The converse follows from the whole-period
criterion. See `one_period`, `record_prediction` and
`HighRecord.predicted` in [CornerRule](../lean/Collatz/CornerRule.lean).

## Exceptional bit lengths

**Theorem.** For all but $O(X^{287/320})$ bit lengths
$1\le k<X$, **every** record with $2^{k-1}\le x<2^k$ is
missed at **every** deadline with $N=x+1$.

A predicted record requires $x=2^k-1$, $n=k$ and
$T^j(v)<3^k$ for every $v<2^k$ and every $j$. Apply the
[coordinated climb theorem](coordinated_climbs.md#large-winners-with-prescribed-time-and-multiplicity)
with parameters $(4,20,1,3,2)$. Outside the stated exceptional
set, with $m=\lfloor(\log_2 k)/20\rfloor\ge960$, it supplies
a $v<2^k$ with
$$
 2\cdot8^m T^{k+3m}(v)\ge 3^k9^m .
$$
Already $9^6\ge2\cdot8^6$, so this rules out the necessary
cap. See [HiddenRecords](../lean-mathlib/CollatzAnalysis/HiddenRecords.lean),
`climb_exclusion` and `hidden_records`. The exponent is the
existing `PowerSaving 20 2`, written in Lean as a bound on
the 320th power of the number of exceptions.

The quantifier is over bit lengths. The theorem neither
assumes convergence nor counts lengths in which records occur.
It gives no guarantee of finding a record by increasing the
deadline while holding the cutoff fixed. Increasing $N$ is a
different operation.

## Relation to earlier work

[Oliveira e Silva](https://doi.org/10.1090/S0025-5718-99-01031-5)
studies excursion and stopping time records.
[Kontorovich and Lagarias, Definitions 2.6–2.7](https://arxiv.org/abs/0910.1944)
give the maximum excursion for a variable time and one fixed
input. We use shortcut steps throughout. The new comparison
asks whether an inverse multiplier test detects such an
excursion when the range of starting values ends exactly
at the record holder. It connects the [earlier binary
delays](binary_delays.md) and fixed-time climbs with
the limits of a method for estimating sums.
