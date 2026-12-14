# Period bounds without an external interval premise

[Guide](../guide/short_periods.md) · [Proof and reproduction](../research_directions/landing-period-2026-12-13/LOCAL.md)
· [Larger intervals](cycle_bound.md)

For the shortcut $T$ itself we obtain $P\ge14187$ and $O\ge8951$
odd inputs, hence at least 23,138 ordinary steps. These bounds
in [`Grid.Local.length` and `ordinary_length`](../lean-mathlib/CollatzAnalysis/LocalLength.lean)
reuse the interval through $2^{22}$. A violation would force
$1054/665<P/O<12079/7621$ and then $(P,O)=(13133,8286)$.
The [balanced-word bound](short_values.md) limits that minimum
to less than 4,001,000, a contradiction. See the
[details](../research_directions/landing-period-2026-12-13/LENGTH.md),
[conversion](../lean/Collatz/StepCounts.lean) and [axiom checks](../lean-mathlib/local_length_verification.txt).

The formalization now yields lower bounds on nontrivial periods
of the landing and index maps without taking Bařina's external
interval as an assumption. It uses the existing
[`Prefix.reaches22`](../lean/Collatz/PrefixMerge.lean), the
[local port of Marshall's estimate](../lean-mathlib/CollatzAnalysis/Gelfond/README.md)
and the [sharp per-return correction](return_charge.md).
Both results concern visits to $20\bmod27$. This is a different
statistic from the local minima in the work of
[Hercher, Alick and Marshall](../research_directions/related-work-notes-2026-12-12/10-formalizations.md#two-other-projects-that-inform-the-period-bound).

| Result | Additional trust beyond the standard Lean axioms |
|---|---|
| [`Lap.periods17`](../lean-mathlib/CollatzAnalysis/Periods17.lean) | None |
| [`Lap.periods23`](../lean-mathlib/CollatzAnalysis/Periods23.lean) | One `native_decide` axiom for 385 trees |

Both conclusions have type `LapPeriod.Periods n`. Its four
fields cover shortcut arrivals, positive periods of `landing`
away from 1, successful loops of `jumps` and nonzero periodic
indices. The [axiom report](../lean-mathlib/local_periods_verification.txt)
also shows that the theorem giving 23 from tree success has no
native dependency. Both external enumerators agree on
[2,164,894 nodes](../research_directions/landing-period-2026-12-13/local-windows.txt).

## A bound with a short final stretch

Put $M=2^{22}$, $k=317/200$. A cut below $168M$ gives a bound
$A+Dk^j$ on the number of loop steps at distance $j$ visits.
The elementary price is $(A,D)=(0,28.4)$. The
[14-row table](../lean/Collatz/SmallPlan.lean) reduces this to
$(500,1.55)$. The important change is to stop processing rows as
soon as there are at most six visits left to a specified cut.
This prevents the early additive allowance from growing with
the number of rows checked.

For $J\le22$ the general reduction and a cut below $2^{90}$
give $P<17087915$. Then the three thresholds 17087915, 301994
and 125743 on $P$ imply lower bounds $0.27,15,45$ respectively
on $M(P\ln 2-O\ln 3)$. With $c$ cuts below $168M$, its upper
bound is $0.012J+2.001c$. At the first threshold $c\ge1$, at
the second $c\ge8$, and at the third $c>22$. The ordered sum
moves between these thresholds with either price, excluding
$J\le16$ and $J\le22$ respectively.
