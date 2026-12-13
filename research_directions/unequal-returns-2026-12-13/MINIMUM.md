# Which counterexamples do the comparisons exclude?

Let $T$ be the shortcut map, $S=20+27\mathbb N$, and $L$ the
first positive return to $S$, stopping at 1. Call a positive
start a failure if it never reaches 1. Suppose all positive
integers through $B$ reach 1 (`Spread.CheckedThrough`). For the
numerical statements use [Bařina's verification below $2^{71}$](https://doi.org/10.1007/s11227-025-07337-0)
and the elementary orbit of the endpoint. This hypothesis is
explicit in [the Lean proofs](../../lean/Collatz/MinimumStarts.lean).

## Two minima and a third quantity

A smaller positive source of the same future excludes a least
failure. If both sources lie in $S$, it also excludes a least
failure **in that section**. The minimum of a given cycle can be
larger than an off-cycle source that joins it. And if two sources
meet after different times, the time difference need not be a
period. The [96-landing bound](../landing-period-2026-12-13/PERIOD.md)
requires a separate argument on the cycle.

Every $y=27k+20$ has the smaller four-step source $m=16k+11$,
with $T^4m=y$ and $16y=27m+23$. No such $y$ is the global least
failure. Any failure $y$ in this section has $m\ge B+1$, so
$$
                         16y\ge27B+50.                          \tag{1}
$$

## Five extra falls

Suppose $x>y$ in $S$ meet after $t,u$ shortcut steps respectively
and visit $S$ equally often in those steps, excluding starts and
including endpoints. Require at least two rises before the first
fall and between successive falls from $x$. With exactly **five**
extra falls from $y$, the [earlier theorem](README.md) forces
$r\ge9$ extra rises and $2^r(32x+35)=3^r(y+1)$.
If $x$ fails then so does $y$. Substitute (1) into
$32x+35\ge(3/2)^9(y+1)$ to get
$$
          262144x\ge531441B+1012358.
$$
At $B=2^{71}$ this implies $x\ge531441\cdot 2^{53}+4>2^{72}$.
The statement is about failures admitting this comparison, whether
or not their common endpoint lies in $S$. A least failure in $S$
has no such smaller rival in the first place.

## An explicit progression

The meeting with the shortest delay gives, for every $n\ge0$,
$$
     T^7(43598459+68024448n)=T^{25}(21505819+2^{25}n).
$$
Indeed the four-step source on the right goes to
$36291071+56623104n$, the smaller member of the comparison.
Lift both meeting words by multiples of $2^7$ and $2^{21}$.
The factors after those powers are $3^{12}n$ and $3^3n$.
The words have five and fourteen rises, so both endpoints
increase by $3^{17}n$. Thus every displayed left input for
$0\le n<2^{46}$ reaches 1. The last one is above $2^{72}$.
This progression leaves gaps and gives no longer consecutive
interval starting at 1.

## Seven extra falls and a shorter explanation

In the [different second landings problem](LATER.md), seven
extra falls force $2^r(128x+167)=3^r(y+1)$ with $r\ge12$.
Since $128(x+7)=128x+167+729$, we get $243\mid(x+7)$.
Write $x=243k+236$. The branch $101$ gives the smaller
predecessor $z=216k+209\in S$ with $L(z)=x$ and $9z+7=8x$.
Hence (1) at $z$ gives $128x\ge243B+562$. This exclusion
already follows from the three-step branch before using a
meeting further along the orbit.

From `lean/` run `lake build Collatz.MinimumStarts` followed by
`lake env lean CheckMinimumStarts.lean`. See [the axiom checks](../../lean/minimum_starts_verification.txt).
