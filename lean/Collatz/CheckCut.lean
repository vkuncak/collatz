import Collatz.CutTree
import Collatz.Timely

/-!
# Why each accepted branch is safe

At the node with starting value $x$, current value $y$
and multiplier $P/Q$, consider any further $i$ steps.
If every value since this node is at least $x$,
we still require
$$ Q2^i\le P3^{h_i(y)}. $$
This is the meaning of a successful continuation
(`DropScan.TailOrder`). A strict drop makes the
hypothesis false even for $i=0$. Otherwise, the
current comparison and the test for the next node
give the property at this one.

Splitting the parameter only chooses which child
to use (`DropScan.cut_sound`). The checked tree
therefore settles every deadline, including those
beyond the fuel used in the tree.
-/

namespace Collatz.DropScan
open WordGrowth WordComparison Lesson

variable {x y t k m n P Q : Nat}

def TailOrder (x y P Q : Nat) := ∀ i, (∀ j≤i, x≤walk j y) → Q*2^i≤P*3^oddCount i y

theorem TailOrder.done (h : y<x) : TailOrder x y P Q :=
  fun _ a => (Nat.not_lt_of_ge (a 0 (Nat.zero_le _)) h).elim

theorem TailOrder.stepBack (c : Q≤P) (a : TailOrder x (step y) (slope y P) (2*Q)) :
    TailOrder x y P Q := by
  intro i h
  cases i with
  | zero => simpa [oddCount] using c
  | succ i =>
    rw [step_eq] at a
    have b := a i (fun j e => h (j+1) (by omega))
    have s : slope y P=P*3^(y%2) := by
      unfold slope
      rcases (show y%2=0 ∨ y%2=1 by omega) with d|d <;>
        rw [d,Nat.mul_comm P] <;> rfl
    rw [s,Nat.mul_comm 2 Q,Nat.mul_assoc,Nat.mul_assoc P,← Nat.pow_add,← Nat.pow_succ'] at b
    exact b

theorem strict_sound (h : strictScan x n y P Q=true) : TailOrder x y P Q := by
  induction n generalizing y P Q with
  | zero => contradiction
  | succ n ih =>
    rw [strictScan,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
    exact h.elim TailOrder.done (fun c => TailOrder.stepBack c.1 (ih c.2))

theorem cut_sound (h : cutTree k x y P Q=true) (l : m<2^k) :
    TailOrder (x+Q*m) (y+P*m) P Q := by
  induction k generalizing x y m P Q with
  | zero =>
    rw [cutTree] at h
    simpa [show m=0 by omega] using strict_sound h
  | succ k ih =>
    rw [cutTree,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Nat.blt_eq,Nat.blt_eq,Nat.ble_eq] at h
    rcases h with ⟨a,b⟩ | ⟨⟨c,even⟩,odd⟩
    · exact TailOrder.done (Nat.add_lt_add_of_lt_of_le b (Nat.mul_le_mul_right _
        (Nat.le_of_lt a)))
    rw [Nat.pow_succ'] at l
    have q : m/2<2^k := by omega
    apply TailOrder.stepBack c
    rw [step_eq]
    rcases (show m%2=0 ∨ m%2=1 by omega) with g | g
    · have e (a b : Nat) : a + b*m = a + 2*b*(m/2) := by
        conv => lhs;rw [show m=2*(m/2) by omega,Nat.mul_left_comm b 2,← Nat.mul_assoc]
      have f : slope (y+P*m) P=slope y P := by
        unfold slope
        rw [e y P,Nat.mul_assoc, show (y+2*(P*(m/2)))%2=y%2 by omega]
      rw [f,e x Q,e y P,Prefix.push]
      exact ih even q
    · have e (a b : Nat) : a+b*m = a+b+2*b*(m/2) := by
        conv => lhs;rw [show m=1+2*(m/2) by omega,Nat.mul_add,Nat.mul_one,
          Nat.mul_left_comm b 2,← Nat.mul_assoc]
        omega
      have f : slope (y+P*m) P=slope (y+P) P := by
        unfold slope
        rw [e y P,Nat.mul_assoc, show (y+P+2*(P*(m/2)))%2=(y+P)%2 by omega]
      rw [f,e x Q,e y P,Prefix.push]
      exact ih odd q

theorem small_tail (h : 2≤x) (l : x<2^16) : TailOrder x x 1 1 := by
  apply TailOrder.stepBack (Nat.le_refl 1)
  have e := step_eq x
  rw [e]
  by_cases a : x%2=0
  · exact TailOrder.done (by rw [T,ite_eq_left a];omega)
  have b : x%2=1 := by omega
  have s : slope x 1=3 := by unfold slope;rw [b]
  rw [s]
  apply TailOrder.stepBack (by decide : 2*1≤3)
  rw [step_eq]
  by_cases j : x%4=1
  · exact TailOrder.done (by unfold T;split <;> split <;> omega)
  have r : T x%2=1 := by unfold T;split <;> omega
  have q : slope (T x) 3=9 := by unfold slope;rw [r]
  rw [q,show T (T x) = 8+9*(x/4) by unfold T;split <;> split <;> omega]
  have c := cut_sound checkedSmall (by omega : x/4<2^14)
  rwa [show 3+4*(x/4)=x by omega] at c

theorem small_timely (x : Nat) (h : 2≤x) (l : x<2^16) (t : Nat) : Timely x t := by
  intro k
  simpa only [Nat.one_mul] using small_tail h l t k

end Collatz.DropScan
