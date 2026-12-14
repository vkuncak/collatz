import Collatz.HeightShare

/-!
# A height test at the moment of discovery

The previous lesson had one cutoff for the whole list.
What if we write the first discovery time on each entry
and give later entries a higher cutoff?

Try $N=16$ again. At step $j$ write down **only** the
values seen for the first time (`FirstRows.layer`).
Keep a value $y$ when
$$
                  16^j y^4 < 27^j N^4 .
$$
The fourth power lets us work with integers. The rule
(`FirstRows.atStep`) is exactly $y<Ne^{\gamma j}$ with
$\gamma=\tfrac34\log3-\log2$. At step zero it keeps the
whole starting interval.
-/

namespace Collatz.FirstRows

def atStep (N j y : Nat) : Bool := decide (16^j*y^4 < 27^j*N^4)

def keptAt (N j : Nat) := (layer T N j).filter (atStep N j)

theorem kept_iff (N j y : Nat) :
    y ∈ keptAt N j ↔ y ∈ layer T N j ∧ 16^j*y^4 < 27^j*N^4 := by
  simp [keptAt,atStep]

theorem discovery_example :
    ((List.range 4).map fun i => layer T 16 (i+1)) = [[17,20,23],[26,35],[53],[80]] ∧
    ((List.range 5).flatMap (keptAt 16)) = List.range 16 ++ [17] ∧
    ((List.range 5).flatMap (keptAt 16)).sum = 137 := by
  decide +kernel

/-!
The first new column contributes 17 to the kept list.
Its other two entries, 20 and 23, are already above
the line. Through step four the kept sum is 137 out
of 374. The test uses $j$ separately for every entry.

## The moving cutoff

**Theorem.** Put $N=2^t$ and use all the columns through
step $t$. In the limit the kept entries carry **half the
sum** of all the different values. Stop keeping entries
at a fraction $a$ of the deadline, $0<a\le1$, still
using the entire sum as denominator. The limiting share
is then $a/2$. [See the precise statements](results.html#r-own-height)
(`CollatzAnalysis.Table.own_half`).

The [earlier test](results.html#r-half-height) also kept
half the sum. It used a *fixed* line at the midpoint of
the log-height scale. This test runs along the sloping
line of first appearances. The two tests can disagree
on many values.

## Why the discovery time matters

Think of giving each new value a weight equal to itself.
One answer tells us **how much** weight arrives at a time.
A second describes **where** it arrives on the height scale.

In the inverse profile put $Q_j=\operatorname{avg} U_j^2$.
The increase in $Q_j/2$ models the weight added in column
$j$, after dividing by $N^2$. Its successive increases are
nonincreasing. On the even predecessor branch the square
of the multiplier contributes a factor $1/4$. The other
branch gives $9/4$ but occurs on only a third of the roots.
This gives $1/4+3/4=1$. When two paths compete for a root,
the winning gain can only be smaller than their combined gain.

So the [average slope](results.html#r-height-share) $\gamma K$
is also the limit of the **individual** increases. For
the actual new column this holds if $2^j/N\to0$ and
$j\to\infty$. To locate the weight within that column,
apply the comparison separately below and above the
cut. The [two bounds meet](results.html#r-new-layer)
because the loss in total weight after a sufficiently
late column is small. This gives the same score comparison
as for the high counts, with the direction reversed for
a cut from below.

## The same height at two different times

For $256^n$ starts, the moving line reaches $432^n$ at step
$4n$. In the limit, the values below $432^n$ carry half
the sum in **each** of these lists.

* Values first reached at step $4n$.
* All distinct values through step $8n$.

[Lean proves both statements](results.html#r-two-halves).
For the first list the shares at $n=1,2$ are only about
29% and 21%. A limit is no promise of a good estimate
from the first few cases.

For the moving test across the whole table, the last few
columns may have too few starts to use the one-column
estimate. The errors form a geometric sum. Relative to the
weight across *all* columns their total is small even for
$N=2^t$. The [estimate for arbitrary cuts](results.html#r-moving)
works even if a different height is chosen at every step.
-/

end Collatz.FirstRows
