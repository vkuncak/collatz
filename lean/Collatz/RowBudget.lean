import Collatz.ExactBlocks

/-!
# A bound before the least row has settled

How much larger could the count be if the least
start changes during our observation? We can charge
each change to the row that we are leaving. Rather
than pay for the full bit length of every possible
row, count **trailing ones**.

Let $r(a)$ count the final consecutive ones of $a$
in binary (`Multiplier.finalOnes`). This equals the
number of initial rises, since $2^i$ divides $a+1$
exactly when $i\le r(a)$. For instance $a=11$ is
$1011$ in binary. There are two trailing ones. The
trajectory starts $11,17,26,13$.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {x a n i s L t : Nat}

def finalOnes (a : Nat) : Nat :=
  if a%2=0 then 0 else finalOnes (a/2)+1
termination_by a
decreasing_by omega

def digitSum (a : Nat) : Nat :=
  if a=0 then 0 else digitSum (a/2)+a%2
termination_by a
decreasing_by omega

theorem final_even (a : Nat) : finalOnes (2*a)=0 := by
  rw [finalOnes,ite_eq_left (by omega)]

theorem final_odd (a : Nat) : finalOnes (2*a+1)=finalOnes a+1 := by
  rw [finalOnes,ite_eq_right (by omega),show (2*a+1)/2=a by omega]

theorem final_iff (a i : Nat) : i≤finalOnes a ↔ 2^i ∣ a+1 := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    by_cases h : a%2=0
    · have e : finalOnes a=0 := by rw [finalOnes,ite_eq_left h]
      have f : ¬2^(i+1) ∣ a+1 := by
        intro u
        have : 2 ∣ a+1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.succ_pos i)) u
        omega
      omega
    let b := a/2
    rw [show a=2*b+1 by unfold b;omega,final_odd,Nat.succ_le_succ_iff,ih,
      Nat.pow_succ',show 2*b+1+1=2*(b+1) by omega,Nat.mul_dvd_mul_iff_left (by decide : 0<2)]

theorem digit_even (a : Nat) : digitSum (2*a)=digitSum a := by
  by_cases h : a=0
  · subst a; rfl
  rw [digitSum,ite_eq_right (by omega),show (2*a)/2=a by omega,
    show (2*a)%2=0 by omega,Nat.add_zero]

theorem digit_odd (a : Nat) : digitSum (2*a+1)=digitSum a+1 := by
  rw [digitSum,ite_eq_right (by omega),show (2*a+1)/2=a by omega,show (2*a+1)%2=1 by omega]

/-!
# What is the total cost of changing rows?

Write $s(a)$ for the sum of the binary digits
(`Multiplier.digitSum`). Adding one turns $r(a)$
ones to zeros and adds a one, so
$$
             s(a+1)+r(a)=s(a)+1 .
$$
A correct date on row $a$ uses at most $r(a)+1$
rises. By the duration bound it uses one of at most
$c(a)=2r(a)+3$ positions. Summing the identity over
$a=1,\ldots,x$ gives
$$
     W(x)=\sum_{a=1}^x c(a)=5x+2-2s(x+1)\le 5x .
$$
Thus the total cost (`Multiplier.rowBudget`) is
linear even if the least start takes every value
from $x$ down to $1$.
-/

theorem digit_balance (a : Nat) : digitSum (a+1)+finalOnes a=digitSum a+1 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    let b := a/2
    by_cases h : a%2=0
    · rw [show a=2*b by unfold b;omega,digit_odd,digit_even,final_even]
    have w := ih b (by unfold b;omega)
    rw [show a=2*b+1 by unfold b;omega,show 2*b+1+1=2*(b+1) by omega,
      digit_even,digit_odd,final_odd]
    omega

theorem digit_pos (p : 0<a) : 0<digitSum a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rw [digitSum,ite_eq_right (Nat.ne_of_gt p)]
    by_cases h : a%2=0
    · have := ih (a/2) (by omega) (by omega)
      omega
    omega

def rowCost (a : Nat) := 2*finalOnes a+3

def rowBudget : Nat → Nat
  | 0 => 0
  | a+1 => rowBudget a + rowCost (a+1)

theorem budget_sum (x : Nat) : rowBudget x+2*digitSum (x+1)=5*x+2 := by
  induction x with
  | zero => rw [rowBudget,show 0+1=2*0+1 from rfl,digit_odd,show digitSum 0=0 by rw [digitSum];decide]
  | succ x ih =>
    have := digit_balance (x+1)
    rw [rowBudget,rowCost]
    omega

theorem budget_bound (x : Nat) : rowBudget x≤5*x := by
  have : 0<digitSum (x+1) := digit_pos (by omega)
  have := budget_sum x
  omega

theorem budget_mono (h : a≤x) : rowBudget a≤rowBudget x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rowBudget];omega

theorem budget_drop (h : a<x) : rowBudget a+rowCost x≤rowBudget x := by
  cases x with
  | zero => omega
  | succ b =>
    rw [rowBudget]
    exact Nat.add_le_add_right (budget_mono (by omega)) _

theorem rowCost_bound (a : Nat) : rowCost a≤rowLimit a := by
  have e := (final_iff a _).mp (Nat.le_refl _)
  have h : finalOnes a≤a.log2+1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (Nat.le_trans (Nat.le_of_dvd (Nat.succ_pos a) e) Nat.lt_log2_self)
  unfold rowCost rowLimit
  omega

theorem ExactVisit.row_cost (v : ExactVisit a s) (p : 0<a) (l : a≤walk s a) :
    s<rowCost a := by
  obtain ⟨i,_,h,u,_⟩ := (exact_shape ..).mp v
  have := (final_iff a i).mpr ((no_falls i a).mp (by unfold falls;omega))
  have := v.duration p l
  unfold rowCost
  omega

theorem LongLaps.cost (long : LongLaps) (p : 0<x)
    (f : ∀ t, n≤t → t<n+L → rowAt x t=a)
    (nc : ∀ t, n≤t → t<n+L → walk t x≠1)
    (l : L≤10*rowCost a) :
    (zeroTimes x n L).length≤rowCost a := by
  have low (t) (b : n≤t) (c : t<n+L) : 2^a.log2≤walk t x ∧ walk t x≠1 := by
    have ap : 0<a := by rw [← f t b c]; exact least_positive _ (walk_pos p t)
    refine ⟨Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt ap)) ?_,nc _ b c⟩
    rw [← f t b c]
    exact (row_at_bounds ..).2
  have h := Nat.le_trans l (Nat.mul_le_mul_left 10 (rowCost_bound a))
  refine count_images (a:=a) ?_ (long.distinct p low h)
  intro t b c z
  have e : leastInput t (walk t x)=a := f t b c
  obtain ⟨s,_,w,q⟩ := (zero_iff_exact (least_spec t (walk t x))).mp z
  have ap := least_positive t (walk_pos p t)
  have u : leastInput t (walk t x)≤walk t x := (row_at_bounds ..).2
  rw [e] at w q ap u
  exact ⟨s,q.row_cost ap (w.symm ▸ u),w⟩

end Collatz.Multiplier
