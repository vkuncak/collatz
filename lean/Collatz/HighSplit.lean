import Collatz.BoundaryTime

/-!
# Same proportions, very different sums

Continue watching after the central time. Does the second
half of the table give the same distribution of heights?

For a small example, return to the
[16 starts in Chapter 13](results.html#r-half-height). Cut
at 21. The values in the high part fall into two groups.

* **Early** values have already appeared by column two.
  They are 23, 26 and 35, adding up to 84.
* **Late** values are new in columns three and four.
  They are 53 and 80, adding up to 133.

We always remove a repeat, even if it is in a different
row. This is why `FirstRows.highLater` removes everything
already seen through the chosen time.
-/

namespace Collatz.FirstRows

def highLater (N t i L : Nat) :=
  (highThrough N t L).filter (fun y => !(highThrough N i L).contains y)

theorem later_member {N i t L y : Nat} : y ∈ highLater N t i L ↔
    y ∈ highThrough N t L ∧ y ∉ highThrough N i L := by
  simp [highLater]

theorem high_split :
    highThrough 16 2 21 = [23,26,35] ∧ highLater 16 4 2 21 = [53,80] ∧
    (highThrough 16 2 21).sum=84 ∧ (highLater 16 4 2 21).sum=133 := by
  decide +kernel

/-!
## Let the two groups grow

Take all $256^n$ starts from zero through $256^n-1$. Write
$X=432^n$. Keep only the distinct values at least $X$.
Put a value in the early group if we see it by step $4n$,
in the late group if we first see it afterward, through
step $8n$. Here are exact figures for $n=1,2$.

$$
\begin{array}{c|c|r|r|r}
 n & \text{Group} & \text{Count} & \ge 2X & \text{Sum}\\\hline
 1 & \text{Early} & 33 & 6 & 22683\\
   & \text{Late}  & 25 & 14 & 37085\\
 2 & \text{Early} & 6005 & 1566 & 2055654251\\
   & \text{Late}  & 3482 & 2066 & 2829402256
\end{array}
$$

**Theorem.** In the limit the two groups have the same
size as a fraction of the high list, one half each
(`CollatzAnalysis.Table.equal_counts`). Within **each**
group the fraction reaching $bX$ tends to $1/b$ for every
fixed real $b\ge1$ (`CollatzAnalysis.Table.same_tails`).
Half reach twice the height, a tenth reach ten times the
height, and so on.

Yet the early group contributes a **vanishing** fraction
of the sum of this list. The late group contributes a
fraction tending to **one** (`CollatzAnalysis.Table.unequal_sums`).
Thus the late group alone carries half of the sum across
[the entire table](results.html#r-half-height).

## Why these answers fit together

A fixed factor $b$ adds only $\log b$ to the target on the
logarithmic scale. The transition in time is much wider.
The [midpoint argument](results.html#r-center-time) gives
half the eventual count at each of these targets by step
$4n$. The [height tail](results.html#r-two-tails) gives
the factor $1/b$. The early high values are all errors for
[the prediction by time](results.html#r-time-cut). Their
share of the sum must vanish.

There is no contradiction. The rule for the counts holds
for each **fixed** factor. The sums are sensitive to factors
that themselves grow with $n$.

## Exercise 14.2

**Statement.** Start with just the high list. What fraction
of it is late and between $2X$ inclusive and $4X$ exclusive
in the limit? Can this part carry a positive fraction of
the high sum?

<details class="proof" markdown="1">
<summary>Solution</summary>

The fraction tends to $\tfrac12(\tfrac12-\tfrac14)=1/8$.
For the sum, each such value is at most $4X$ and each early
value is at least $X$. The ratio of the two counts stays
bounded. The whole early group has vanishing share, so this
part has vanishing share as well.

</details>
-/

end Collatz.FirstRows
