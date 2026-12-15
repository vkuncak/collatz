# Period bounds without an external interval premise

[Guide](../guide/short_periods.md) · [Proof and reproduction](../research_directions/landing-period-2026-12-13/LOCAL.md)
· [Larger intervals](cycle_bound.md)

## The larger interval on two clocks

The [interval proof through $2^{32}$](drop_scan.md) has one
native-evaluation axiom. Its application to hypothetical cycles
gives the following lower bounds, with no external coverage
premise. Let $P$ count shortcut steps on any closed nontrivial
positive path, $O$ its odd inputs and $J$ its visits to
$20\bmod27$. We have
$$
          P\ge125743,\quad O\ge79335,\quad
          P+O\ge205078,\quad J\ge33.
$$
The [application](../lean-mathlib/CollatzAnalysis/FromDrop32.lean)
also handles ordinary cycles, positive cycles of the landing
index $F$ and successful calls of the partial evaluator.
[The receipt](../lean-mathlib/from_drop32_verification.txt)
separates the implications from their application.

Rotate the walk to its minimum $x$. The interval gives $x\ge2^{32}$.
Write $\Lambda=P\log 2-O\log3>0$. If either of the first two
bounds fails then $P\le158670$, since $P<2O$. In this range
$$
       50508\,O < 31867\,P,\qquad 47468\,P < 75235\,O.
$$
The first inequality follows from the logarithms. Failure of
the second would give $\Lambda>P/10^{10}$ and hence
$2(x+1)P<(P-O)(10^{10}+P)$ by the suffix estimate
[`CyclePair.price`](../lean-mathlib/CollatzAnalysis/CyclePair.lean).
This contradicts the floor and $2(P-O)<P$.
The two positive integer differences $i=31867P-50508O$ and
$j=75235O-47468P$ give
$$
          (P,O)=i(75235,47468)+j(50508,31867)
$$
by the determinant-one identity. This contradicts either
failure. [Lean comparison](../lean-mathlib/CollatzAnalysis/DropLength32.lean).

## Two thresholds for 33 visits

Use the [ordered list of cuts](cycle_bound.md) and suppose $J\le32$.
For the one chosen cut per return, let $A$ count the values below
$2^{37}$ and $B$ those below $2^{42}$. The counts overlap.
Each cut $w$ contributes at most $2.001/w$ to the upper bound
on $\Lambda$. Thus in units $G=1000\cdot2^{32}\Lambda$ we have
$$
                        G<2J+63B+2001A.
$$
Indeed above the larger threshold the scaled contribution is
at most $2001/1024$, and above the smaller one it is at most
$2001/32$. Below both, use $w\ge2^{32}$.

With at least $b+1$ cuts below $2^m$, the elementary climb
bound and the cyclic sum give, for $r=317/200$,
$$
      (83/317)P < 32(2+m+1) + \frac{m+1}{r-1} r^{32-b}.
$$
The [general reduction](../lean-mathlib/CollatzAnalysis/BasicAccount.lean)
using the [local port of Marshall’s logarithm estimate](../lean-mathlib/CollatzAnalysis/Gelfond/README.md)
first supplies one cut below $2^{90}$. Apply the preceding formula
and four rational Farey comparisons successively.

| Known about $P$ | Implied lower bound | Consequence for the cuts |
|---:|---:|---|
| $P<10\,439\,860\,591$ | $G>400$ | $A\ge1$ or $B\ge2$ |
| $P<630\,138\,897$ | $G>7000$ | $A\ge3$ |
| $P<272\,500\,658$ | $G>22000$ | $A\ge10$ |
| $P<17\,087\,915$ | $G>270000$ | impossible with $A,B\le J\le32$ |

For instance in the first row either $(m,b)=(37,0)$ or
$(42,1)$ works for the next comparison. The final two
transitions use $(37,2)$ and $(37,9)$. No binary tree
table is needed. [Lean proof](../lean-mathlib/CollatzAnalysis/DropVisits32.lean).

These are local formal bounds. The [stronger bounds with
external inputs](cycle_bound.md) use a larger verified interval.
The visits to $20\bmod27$ differ from the local minima counted
in the work of Hercher, Alick and Marshall.

## With the earlier kernel interval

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
