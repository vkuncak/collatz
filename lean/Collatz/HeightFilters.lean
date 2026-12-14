import Collatz.HeightNeighbors

/-!
# Can neighboring heights cancel?

Take the change from each height to the next, then repeat
the operation on the changes. The result is the **second
difference**
$$
 Y_x-2Y_{x+1}+Y_{x+2}.
$$
At time three the first three heights are $0,2,1$, giving
$0-4+1=-3$. Use signed integers to keep both signs.
-/

namespace Collatz.Neighbors

def secondDiff (t x : Nat) : Int :=
  (walk t x : Int) - 2 * walk t (x+1) + walk t (x+2)

theorem second_example :
    (List.range 8).map (secondDiff 3) = [-3,4,-5,2,6,12,-43,35] ∧
    ((List.range 8).map (fun x => (secondDiff 3 x)^2)).sum = 3308 :=
  by decide +kernel

/-!
## Every fixed list of coefficients

Replace $1,-2,1$ by any fixed list of real coefficients $a_i$
at different shifts $i$ in a finite set $S$ of natural
numbers. We keep using all starts $0\le x<2^t$. Some shifted
starts may be larger. Put
$$
 Z_x=\sum_{i\in S} a_iY_{x+i}.
$$
Then the [limit for combinations](results.html#r-shift-energy) is
$$
 \frac{\sum_x Z_x^2}{\sum_x Y_x^2}
 \to Q=\sum_{i,j\in S} a_i a_j\rho(|i-j|).
$$
For the second difference this gives
$6-8\rho(1)+2\rho(2)$. Our small example gives $3308/769$
at time three (`Neighbors.second_example`).

**No fixed nonzero combination cancels the order of growth.**
If $A=\sum_{i\in S}a_i^2$, then
$$
 \frac{33}{625}A\le Q\le\frac{1217}{625}A.
$$
The denominator in the limit grows like $10^t/3$ by
[the column theorem](results.html#r-column-square).
So the same exponential rate holds for the numerator
whenever $A>0$.

How can we get a bound independent of the list? Expand a
square. The diagonal gives $A$. Bound every other product
by $2|a_i a_j|\le a_i^2+a_j^2$. The sum of all other
correlations in each row is at most
$2\sum_{d\ge1}\rho(d)<1$. This is the [same estimate](results.html#r-gap-series)
that left room for isolated heights.

When $\sum_i a_i=0$, the combination vanishes wherever all
the selected heights agree. By the [written density result](statements.html#guide-D10)
this includes a fraction tending to one of the starts.
So a vanishing fraction of rows can still carry the entire
$10^t$ scale. The Lean proof of the bounds on $Q$ is independent
of this comparison by count.
-/

end Collatz.Neighbors
