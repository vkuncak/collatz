import Collatz.WindowPlan

/-!
# Using the initial interval we can check in Lean

The repository already proves that all positive starts through
$M=2^{22}$ reach one (`Prefix.reaches22`). This lets us prove
a period bound without taking a large external verification on
trust. We will need a rule at just one threshold,
$168M=21\cdot 2^{25}$. It fits a budget of 26400.

We choose fourteen rows with at most six visits per window.
Up to row 13 the table satisfies $B_i+2000\le1550k^i+30000$.
From row 14 onwards the extra 30000 is gone. Since $30k^6<500$,
this table gives the bound $500+1.55k^j$ for the number of
loop steps at distance $j$. All these budget comparisons use
kernel reduction.

The next module supplies the computation for 385 binary trees.
We separate it so that the earlier bound with **no additional
trees** has no dependency on native evaluation.
-/

namespace Collatz.Windows.Small

def budget : Nat → Nat
  | 0 => 26400
  | 1 => 28000
  | 2 => 30000
  | 3 => 32755
  | 4 => 36580
  | 5 => 41872
  | 6 => 49918
  | 7 => 63157
  | 8 => 85000
  | 9 => 119841
  | 10 => 175101
  | 11 => 263364
  | 12 => 403206
  | 13 => 625119
  | 14 => 976902
  | 15 => 1549560
  | 16 => 2457223
  | 17 => 3895869
  | 18 => 6176123
  | 19 => 9790325
  | 20 => 15518836
  | _ => 0

def plan : Plan := ⟨budget,14,6⟩

theorem ready : plan.Ready := by
  have t : ∀ i : Fin 14, budget i+1170≤budget (i.val+1) := by decide +kernel
  exact ⟨by decide,by decide,fun i hi => t ⟨i,hi⟩⟩

theorem priced : plan.Priced 1550 30000 :=
  Plan.priced_of_table (by decide +kernel)

theorem begin_at {m : Nat} (small : m<21*2^25) : Bound m (plan.budget 0) :=
  Plan.enter (f:=1400) small (by decide +kernel) (by decide)

def count (i : Nat) :=
  budget i/1000 - (budget (i+1)-budget i-1170)/585

theorem trees : ((List.range 14).map count).sum=385 := by decide +kernel

end Collatz.Windows.Small
