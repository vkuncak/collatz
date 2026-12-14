# How many small values must a short cycle contain?

[Guide](README.md) · [Report](../research_report/short_values.md) ·
[Proof and arithmetic](../research_directions/landing-period-2026-12-13/FREQUENCY.md)

Here one step means one application of the shortcut $T$.
Suppose a cycle stays at or above $2^{71}$ and takes fewer
than 332,185,122,221 steps to return. How many witnesses to
its existence must lie below $2^{75}$?

**At least 176,343,254 different odd inputs.** That is a
[Lean theorem](../lean-mathlib/CollatzAnalysis/ShortValues.lean)
about a hypothetical cycle. It includes all
[three pairs of counts](inverse_word.md#the-minimum-of-a-cycle-cannot-have-a-smaller-start-on-that-cycle) that
the earlier argument leaves open. The same theorem gives
more than three billion witnesses below $2^{76}$.

## Why the position of an odd step matters

Number the steps from zero. When you clear the powers of two
in the formula for an orbit, an odd step at position $t$ adds
$2^t$ to the numerator. Each later odd step triples this
contribution. Write $p$ for the length and $q$ for the odd
count. For the moment suppose $p$ and $q$ are coprime.

At each point after $t$ steps, of which $j$ were odd, write
down $qt-pj$. This goes back to zero after a lap. Start a new
lap at a maximum of these numbers. Then the new score stays
at or below zero. In particular, the odd input with $j$ earlier
odd inputs comes no later than $\lfloor pj/q\rfloor$.

This is the idea behind the upper bound of [Halbeisen and
Hungerbühler](https://doi.org/10.4064/aa-78-3-227-239). It
limits the numerator and hence the minimum. It also suggests
how to count more than one small input.

## Move the cut when a value is small

Pick a threshold $H$ no more than twice the minimum. For the
estimate, double every input below $H$. All measured values
now reach $H$, but parities are still read from the original
path. How much did this cost?

Subtract $q$ from the score at the doubled inputs before
choosing the maximum. Each small odd input can now contribute
one extra copy of its term. An even step adds nothing.
[The proof](../lean/Collatz/LiftCut.lean) shows how to move
the cut, and [the estimate](../lean-mathlib/CollatzAnalysis/LiftEstimate.lean)
bounds the cost of the extra copies. If there are too few
small odd inputs, the additions are insufficient for the
path to close.

For $H$ up to sixteen times the minimum we can multiply by
sixteen instead. Each small odd input then pays for at most
fifteen extra copies. If the counts have a common factor,
we also bound the number of times a value can occur. These
two observations give the result above.

## What the count would let us skip

Suppose all positive inputs below $2^{71}$ are verified to
reach 1. Suppose also all odd inputs in the extra interval up
to $2^{75}$ are verified except for at most 176,343,253. A
short cycle would need more different exceptions than that.
So this [verification with gaps](../lean-mathlib/CollatzAnalysis/ShortValues.lean)
would also rule out short cycles.

The second verification is missing. The allowed gaps amount
to less than one part in $10^{14}$ of the extra odd inputs.
The main use of the count is to tell us what a hypothetical
cycle must look like. A separate [period bound](cycle_bound.md)
counts visits to $20\bmod27$.

## Why the location of a gap matters

An input between $2^{74}$ and $2^{75}$ needs one doubling to
reach the threshold. One between $2^{71}$ and $2^{72}$ needs
four. So we can [count the unresolved starts by band](../research_directions/landing-period-2026-12-13/FREQUENCY.md#a-separate-weight-for-each-band).

| Unresolved odd start | Cost |
|---|---:|
| $2^{71}\le y<2^{72}$ | 15 |
| $2^{72}\le y<2^{73}$ | 7 |
| $2^{73}\le y<2^{74}$ | 3 |
| $2^{74}\le y<2^{75}$ | 1 |

Any combination with total cost at most 2,645,148,804 would
suffice under the same assumption below $2^{71}$. This
[stronger implication](../lean-mathlib/CollatzAnalysis/GridWeight.lean)
takes account of how much each small odd input can contribute.
For [a result on length using just the local verification](short_periods.md#what-if-we-count-individual-steps),
the corresponding ordinary period bound is 23,138.

**Open question** Can the locations of the many small inputs,
together with their allowed predecessors, force a contradiction?
