import Collatz.HighWindow

/-!
# At the boundary, a square root more

In [the central example](results.html#r-table-center) the
table has $16^n$ starts and $4n$ steps. Keep each different
value at least $27^n$ (`FirstRows.highThrough`). The fraction
of rises in the binomial comparison is now $3n/(4n-1)$.
It is greater than three quarters, but the difference tends
to zero.

For $n=1$, the [last three entries](results.html#r-top-three)
are easy to locate. If we stop two steps early we have
only 35 above the cut. With one more step we also have 53.
-/

namespace Collatz.FirstRows

def highThrough (N i L : Nat) := (seen T N i).filter (fun y => L ≤ y)

theorem high_member {N i L y : Nat} : y ∈ highThrough N i L ↔
    (∃ x j, x<N ∧ j≤i ∧ orbit T j x=y) ∧ L≤y := by
  simp only [highThrough,List.mem_filter,all_seen,decide_eq_true_eq]

theorem earlier_subset {i t : Nat} (r : i≤t) (N L : Nat) :
    highThrough N i L ⊆ highThrough N t L := by
  intro y h
  obtain ⟨⟨x,j,a,b,c⟩,d⟩ := high_member.mp h
  exact high_member.mpr ⟨⟨x,j,a,Nat.le_trans b r,c⟩,d⟩

theorem top_by_time :
    (List.range 5).map (fun i => highThrough 16 i 27) = [[],[],[35],[35,53],[35,53,80]] := by
  decide +kernel

/-!
## Why the last few columns no longer suffice

Write $H_n$ for the count at the full deadline. In Chapter 13
we proved $H_n(27/256)^n\to K/2>0$. How large is the
[binomial count](results.html#r-high-count) on this scale?

Multiply out $(1+3)^{4n}$. The central term as a fraction
of that sum is $\binom{4n}{3n}(27/256)^n$. It is of order
$1/\sqrt n$. Lean proves that multiplying it by $\sqrt{n+1}$
gives a decreasing sequence bounded away from zero
(`CollatzAnalysis.Near.peak_steps`, `CollatzAnalysis.Near.peak_floor`).
Use $\binom{4n-1}{3n}=\frac14\binom{4n}{3n}$. We get
$$
 \frac{H_n}{\sqrt{n+1}\binom{4n-1}{3n}}\longrightarrow c>0 .
$$
That [extra square root](results.html#r-center-factor) rules
out a constant valid through the boundary.

## A clock for first discovery

As we reveal the columns, mark the first one where at least
half the eventual list has appeared. Keep the **same starts
and the same cutoff** throughout. This mark is a distance of
order $\sqrt n$ from the end (`CollatzAnalysis.Table.median_discovery`).
The same order holds for any fixed proportion strictly between
zero and one (`CollatzAnalysis.Table.Fits.percentile`).

For an example with only integer powers, replace $n$ everywhere
by $k^4$. The first appearance of a uniformly chosen high entry
then lies, with probability tending to one, **after** step
$4k^4-k^3$ and **by** step $4k^4-k$. See
[the two limits](results.html#r-center-time). All the probability
here means is counting each member of a finite list once.

The proof compares the smaller table with the same inverse
search used for the full table. The comparison error can only
get smaller if we stop earlier. Moving the deadline by much less
than the width $\sqrt n$ keeps the same midpoint limit. Moving
it back by much more takes us into the region where the scaled
count tends to zero. These two facts also force the percentile
bounds. Otherwise some sequence of marked times would contradict
one of the two limits.
-/

end Collatz.FirstRows
