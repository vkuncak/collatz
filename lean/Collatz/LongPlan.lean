import Collatz.WindowPlan

/-!
# Why use a longer table?

Suppose the same cycle contains two recorded values, with $j$
returns between them. In the length estimate we pay for a climb at
the second one using the size of the first. The part of the price
that grows with $j$ is proportional to $k^j$, where $k=317/200$.
To rule out two more returns with this estimate, we need to reduce
the coefficient by roughly $k^2$.

Here we use the actual thresholds for the first four rows.
For instance $45\cdot 2^{69}$ fits the budget 71500. It helps
even to save a fraction of a bit at this point. The full table
gives $B_i+2000\le 1970k^i+100000$, with no additive term from
row 16 onward (`Windows.Long.priced`). The argument for stopping before a
specified climb (`Windows.Plan.finish`) makes the additive term harmless.
It can grow by at most $k^8$.

The coefficient is now $1.97$ and the price in computation is
much higher. The proof below spells out the exact finite
hypothesis (`Windows.Long.Remaining`), so that the implication is usable
independently of the external calculation.
-/

namespace Collatz.Windows.Long

def budget : Nat → Nat
  | 0 => 71500
  | 1 => 75000
  | 2 => 79580
  | 3 => 85000
  | 4 => 91100
  | 5 => 99350
  | 6 => 110000
  | 7 => 126740
  | 8 => 154000
  | 9 => 197860
  | 10 => 268000
  | 11 => 379900
  | 12 => 557670
  | 13 => 840000
  | 14 => 1287920
  | 15 => 1997950
  | 16 => 3123600
  | 17 => 4952076
  | 18 => 7850211
  | 19 => 12443755
  | 20 => 19724522
  | 21 => 31264538
  | 22 => 49555463
  | 23 => 78546579
  | _ => 0

def plan : Plan := ⟨budget,16,8⟩

theorem ready : plan.Ready := by
  have t : ∀ i : Fin 16, budget i+1170≤budget (i.val+1) := by decide +kernel
  exact ⟨by decide,by decide,fun i hi => t ⟨i,hi⟩⟩

theorem priced : plan.Priced 1970 100000 :=
  Plan.priced_of_table (by decide +kernel)

def offset : Nat → Nat
  | 0 => 0
  | 1 => 3
  | 2 => 8
  | 3 => 13
  | _ => 16

theorem begin_at {m i : Nat} (hi : i≤4) (small : m<45*2^(69+offset i)) :
    Bound m (plan.budget i) := by
  have t : ∀ j : Fin 5, 2500+1000*(69+offset j)≤budget j := by decide +kernel
  exact Plan.enter (f:=2500) small (by decide +kernel) (t ⟨i,by omega⟩)

def first (i : Nat) := (budget (i+1)-budget i-1170)/585+1
def count (i : Nat) := budget i/1000+1-first i

theorem roots (i r : Nat) : plan.need i r ↔
    i<16 ∧ ∃ k, k<count i ∧ r=first i+k := by
  change (i<16 ∧ 1000*r≤budget i ∧ budget (i+1)<budget i+585*r+1170) ↔ _
  unfold count first
  constructor
  · rintro ⟨a,b,c⟩
    have d : budget i+1170≤budget (i+1) := ready.2.2 i a
    refine ⟨a,r-first i,?_⟩
    unfold first
    omega
  · rintro ⟨a,k,b,c⟩
    exact ⟨a,by omega,by omega⟩

theorem widths {i r : Nat} (h : plan.need i r) : width (budget i) r≤83 := by
  have a : ∀ j : Fin 16, budget j≤1000*first j+83000 := by decide +kernel
  obtain ⟨small,k,_,e⟩ := (roots i r).mp h
  have v : budget i≤1000*first i+83000 := a ⟨i,small⟩
  unfold width
  omega

theorem total : ((List.range 16).map count).sum=1239 := by decide +kernel

/-- Check the four longest initial climbs in each row. -/
theorem examples : ∀ i : Fin 16, ∀ k : Fin 4,
    plan.test i (budget i/1000-k.val) := by decide +kernel

/-!
## What has to be checked?

Consider the first row. Its budget increases by $75000-71500=3500$.
A climb of length three costs at most $1170+3\cdot585=2925$,
which fits. At four the same estimate gives 3510, just too much.
So we check $r=4,\ldots,71$. The four largest $r$ leave the
fewest choices of the odd factor. The kernel handles those
four in every row (`Windows.Long.examples`). The proposition
`Windows.Long.Remaining` asks for the other 1,175 trees.

**External calculation [NoLean].** Two programs agree on all
[16 rows](statements.html#note-N96), including the number of
nodes, the largest visit count (7) and the greatest depth (127).
The deepest branch stopped with just one bit to spare.

**Putting the chapter together.** In the optional Mathlib project,
[the last implication](results.html#r-lap-length) takes `Windows.Long.Remaining`
and the interval below $2^{71}$ (`LapPeriod.Below`). If $k>0$,
$i>0$ and $F^i(k)=k$, it gives **$i\ge98$**. A least period
back on the original shortcut map can be much longer, since $i$
counts only visits. The proof places no upper bound on $i$.
-/

def Remaining : Prop :=
  ∀ i : Fin 16, ∀ k : Fin (count i-4), plan.test i (first i+k.val)

theorem outstanding :
    ((List.range 16).map (fun i => count i-4)).sum=1175 := by decide +kernel

theorem tested (remaining : Remaining) : plan.Tested := by
  intro i r h
  obtain ⟨small,k,le,rfl⟩ := (roots i r).mp h
  by_cases short : k<count i-4
  · exact remaining ⟨i,small⟩ ⟨k,short⟩
  unfold count at le short
  let d := budget i/1000-(first i+k)
  have size : d<4 := by unfold d; omega
  have e : first i+k=budget i/1000-d := by unfold d; omega
  rw [e]
  exact examples ⟨i,small⟩ ⟨d,size⟩

end Collatz.Windows.Long
