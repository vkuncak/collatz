# How many jumps before a return to the starting number?

[Guide](README.md) · [Report](../research_report/local_periods.md)
· [Proof](../research_directions/landing-period-2026-12-13/LOCAL.md)

Take a number congruent to $20$ modulo $27$. Follow the shortcut
until you next see that residue or reach 1. That is one jump
(`landing`). A long jump still counts only once. Can two jumps
bring you back to the start? What about ten?

**The larger local check gives at least 33 jumps.** This applies
to the positive index map $F$ too. Use the
[interval through $2^{32}$](drop_scan.md). A cycle cannot
intersect it. Each return gives a value whose reciprocal
bounds the effect of the additions. If too few values are
small, an exceptionally close ratio of powers of 2 and 3 is
needed to close the path. If many values are small, they
limit the climbs before the next returns. With only 32
visits, the two requirements conflict. [The proof](../research_report/local_periods.md#two-thresholds-for-33-visits)
uses the one compiled interval check and no further native
calculation.

**Earlier checks through $2^{22}$.** At least 17 jumps are needed. The [Lean proof](../lean-mathlib/CollatzAnalysis/Periods17.lean)
uses only the standard axioms. **At least 23 are needed** if we
also use [one short native check](../lean/Collatz/SmallTrees.lean).
Both statements use the project's own interval proof. Neither
requires a bound on how long a jump takes.

## What if we count individual steps?

The larger [Lean verification](../lean-mathlib/CollatzAnalysis/FromDrop32.lean)
gives at least 125,743 shortcut steps and 79,335 odd inputs.
Counting each forced halving separately gives 205,078 ordinary
steps. The number of jumps remains a different question since
a single jump may take many steps.

The earlier interval through $2^{22}$ gives the following bounds with
[just the standard Lean axioms](../lean-mathlib/local_length_verification.txt).

| Map or event | Minimum count on a nontrivial cycle |
|---|---:|
| Visits to $20\bmod27$ | 17 |
| Odd inputs to the shortcut | 8,951 |
| Shortcut steps | 14,187 |
| Ordinary steps | 23,138 |

Only the first row counts jumps. In the last row we add one
forced halving for each odd input. To convert an ordinary
cycle back, begin the lap at an odd number, where no step
can be half finished. The [proof for individual steps](../research_directions/landing-period-2026-12-13/LENGTH.md)
combines the [suffix comparison](inverse_word.md) and the
[balanced-word bound](short_values.md). Neither another orbit
search nor an external interval is needed. Much larger
bounds follow using published computations.

## Why count small values?

Imagine recording a value on each return, just before or earlier
than its first long climb at residue 26. We can choose that value
so it bounds the total [effect of the added ones](return_charge.md)
during the return. A large value means that the multiplication
alone has predicted the endpoint very accurately.

Suppose most of the recorded values are large. The product of
the approximate multipliers must then come extremely close to
one, because the path actually closes. A comparison between
powers of two and three puts a lower bound on the number of
shortcut steps needed for that to happen.

A small value helps in the other direction. Starting from it
gives a limit on how long a later climb could be. Every time we
see another small value we can start this estimate afresh. If a
cycle has few visits, several small values put a strong upper
bound on the number of shortcut steps.

In the [calculation](../research_directions/landing-period-2026-12-13/LOCAL.md)
we use just one threshold, 168 times the verified interval
length. First there must be one small value, then at least eight,
then more values than there are visits. No guess about the
distribution of the visits is used.

## What changes between 17 and 23?

Suppose a particular climb is seven visits away. A check that
is guaranteed to finish in at most six visits is safe to use.
If the climb is six visits away, we might overshoot it, because
we could pass the climb without seeing a seventh visit. We
therefore stop using the table and apply the elementary estimate
for the remaining distance.

With no extra table we get 17. The table takes advantage of how
one climb constrains the next and gives 23. The [larger bounds](cycle_bound.md)
use the same idea together with a much longer externally verified
interval. None of the bounds proves that a cycle exists or sets
an upper limit on its period.

For the index map $F$ the statement is especially short. If
$k>0$, $i>0$ and $F^i(k)=k$, then $i\ge23$
([`Lap.index_period`](../lean-mathlib/CollatzAnalysis/Periods23.lean)).
Here $F$ is `indexStep`. The fixed state 0 represents exit and is
excluded.
