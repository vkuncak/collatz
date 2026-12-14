import Collatz.FirstSquares

/-!
# Can we add all the column estimates?

Consider the sum $W_s(N,n)$ of $y^s$ over **all** different
entries, at all times through $n$ (`CollatzAnalysis.Powers.total`).
We count a value once, even when it occurs in several rows
and several columns. For a natural power we already have
`FirstRows.votes`. Compute the same number by adding the
weights of discoveries (`Multiplier.layerVotes`) one date
at a time. Each date contributes just its own new heights
(`FirstRows.layer`).
-/

namespace Collatz.Multiplier

open FirstRows

def layerVotes (N p i : Nat) := ((layer T N i).map (fun y => y^p)).sum

theorem all_layers (N p n : Nat) :
    votes N n p=((List.range (n+1)).map (layerVotes N p)).sum := by
  induction n with
  | zero => simp [votes,seen,layerVotes]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,← ih]
    simp [votes,seen,layerVotes]

theorem compare_squares :
    (List.range 5).map (layerVotes 16 2)=[1240,1218,1901,2809,6400] ∧
    (List.range 5).map (layerVotes 40 2)=[20540,17752,23206,31005,30410] ∧
    votes 16 4 2=13568 ∧ votes 40 4 2=122913 := by
  decide +kernel

/-!
## Keep the starting interval fixed

The last column contributes about 47 percent of the square
weight with 16 starts, and only 25 percent with 40. Both
calculations use exactly four steps. When adding the columns
for 40 starts we must also use 40 starts in column zero.
Changing the row count can change when a height first appears.

At time $i$ write $a_s(i)$ for the finite integral average
in the previous lesson (`CollatzAnalysis.Survival.finiteMean`).
With $\eta_s=(1+3^s)/2^{s+1}$ the model for the total
$W_s(N,n)/N^{s+1}$ is
$$
       \sum_{i=0}^n \eta_s^i a_s(i).
$$
The terms depend only on the power and the column. Why is
it legitimate to add so many estimates? A small error in
each of $n+1$ columns need not add up to a small error.

## Count back from the end

The last column has $R=N/2^n$ binary periods. The column
$j$ places earlier has $2^jR$ periods. Each extra period
fills in more points of the grid. The error after dividing
that column by its own scale is at most $C_s/(2^jR)$.
This [bound](results.html#r-wide-layer) holds even for the
worst possible shift, with a constant independent of $n$.

On the **last** column's scale this costs at most
$C_s(2\eta_s)^{-j}/R$. We always have $2\eta_s>1$, so
one geometric tail controls all the distant columns.
At each fixed distance, the two quantities being compared
tend to the same number $J_s$ on the column's own scale.
Thus the [total error](results.html#r-whole-comparison),
divided by $\eta_s^n$ after scaling by $N^{s+1}$, tends
to zero whenever $N\ge c2^n$ for fixed $c>0$.

For $s<1$ this is particularly useful. Though the sum
may already be dominated by early terms, the precision
of the estimate still tracks the shrinking last column.
-/

end Collatz.Multiplier
