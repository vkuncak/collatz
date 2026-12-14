import Collatz.DiscoveryHeight

/-!
# Two tests, four equal shares

In our 16-start example we kept the values below 21.
Later we used the column $j$ in which the value $y$ first
appears. Put both tests on the same page by writing
$$
 B(k,y):\quad 16^k y^4 < 27^k N^4.
$$
For the **fixed** test use $k=2$ for every entry. With
$N=16$ this keeps exactly the integers below 21.
For the **moving** test use $k=j$ (`FirstRows.atStep`).

The two tests have an order within each column.
The boundary rises with time, so an early value passing
the moving test also passes the fixed one. After the chosen
time the implication runs the other way.
-/

namespace Collatz.FirstRows

theorem higher_cut {N j k y : Nat} (le : j ≤ k) (h : atStep N j y) : atStep N k y := by
  simp only [atStep,decide_eq_true_eq] at h ⊢
  induction le with
  | refl => exact h
  | step e ih =>
    rw [Nat.pow_succ,Nat.pow_succ 27,Nat.mul_right_comm _ 16,Nat.mul_right_comm _ 27]
    omega

/-- The part of the fresh list on which the fixed and moving
tests have the prescribed yes/no answers. -/
def answers (N t k : Nat) (a b : Bool) :=
  (List.range (t+1)).flatMap fun j =>
    (layer T N j).filter fun y => atStep N k y == a && atStep N j y == b

theorem four_sums :
    (answers 16 4 2 true true).sum = 137 ∧
    (answers 16 4 2 true false).sum = 20 ∧
    (answers 16 4 2 false true).sum = 0 ∧
    (answers 16 4 2 false false).sum = 217 := by
  decide +kernel

/-!
## A result that the small tables hide

Here is the same experiment with $N=256^n$ starts and $8n$
steps. The fixed test at $4n$ is exactly $y<432^n$. We
sum each of the four groups (`FirstRows.answers`) and
divide by the sum of the entire list.

$$
\begin{array}{c|rrrr}
 & \text{Both} & \text{Fixed only} & \text{Moving only} & \text{Neither}\\\hline
 n=1 & 35.7\% &11.4\% & 2.0\% &50.9\%\\
 n=2 & 30.6\% &18.8\% & 2.7\% &47.8\%
\end{array}
$$

**Theorem.** In the limit **all four shares are one quarter**
(`CollatzAnalysis.Table.four_quarters`). We have been adding
the values in each group. The four **counts** behave quite
differently. The [fixed test alone](results.html#r-half-height)
keeps almost the whole list by count.

## What can the time tell us?

Two [prediction results](results.html#r-predict) explain
the equal quarters. The penalty for guessing wrong about
$y$ is $y$ itself. Choose a single answer for each discovery
column. You may even inspect the whole table before choosing.

* For the fixed test, say yes through the chosen column
  and no afterward. The penalty as a fraction of the whole
  sum tends to **zero**. In fact this works at any chosen
  column (`CollatzAnalysis.Table.Broad.close`).
* For the moving test, the penalty tends to **one half**
  of the sum for **every** choice of answers, including
  the best possible one (`CollatzAnalysis.Table.Broad.every_forecast`).

So the time almost completely determines the fixed answer
by weight. Even knowing it exactly leaves the moving answer
balanced in aggregate. The individual columns need not
look balanced in a small table.

To finish the [four-group proof](results.html#r-quarters),
use the yes-through-halfway rule to predict both tests.
Since it gets the fixed test almost perfectly right, the
tests themselves disagree on half the weight in the limit.
Each test accepts half the weight. The two off-diagonal
shares must therefore be equal and add to one half. This
gives one quarter for each, and then for the other two as well.

The numerical reason behind the successful prediction is
the [spread around the sloping line](results.html#r-time-cut).
Away from the crossing of the two lines, a discovery has
little chance by weight to be on the wrong side. We prove
a bound by adding those errors. No Gaussian approximation
is needed for any of the four shares.
-/

end Collatz.FirstRows
