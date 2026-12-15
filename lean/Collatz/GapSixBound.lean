import Collatz.GapMiddle
import Collatz.GapTime
import Collatz.GapTest

/-!
# The right time scale

Say that $n$ steps are possible if both outside
bits stay clear but the last value still has
some intervening bit set (`Gap.Middle`).

* $19\cdot3^n\le2^b$ is sufficient (`Gap.possible`).
* $3^n\le4\cdot3^7\cdot2^b$ is necessary (`Gap.necessary`).

Taking logarithms, the greatest such $n$ is
$b\log_3 2+O(1)$ as $b$ grows. Lean proves the two
integer inequalities. The leading coefficient is
the same on both sides.
-/

namespace Collatz.Gap

open Digit Wrap

def Middle (b n : Nat) : Prop :=
  ∃ x>0, ZeroRun b n x ∧ ZeroRun (b+6) n x ∧ 2^b≤walk n x%2^(b+7)

variable {b x n : Nat}

theorem possible (size : 19*3^n≤2^b) : Middle b n := by
  obtain ⟨y,p,u,v,k,_⟩ := six size
  refine ⟨y,p,u,v,?_⟩
  apply Nat.le_of_not_gt
  intro w
  have g := k n (Nat.le_refl n)
  have l := Nat.lt_of_lt_of_le w (Nat.pow_le_pow_right (by decide) (by omega : b≤b+3))
  rw [← bit_mod (a:=b+7) (by omega),bit,Nat.div_eq_of_lt l] at g
  contradiction

theorem duration (ok : pass=true) (r : run b 6 n x) :
    3^n ≤ 3^7*(4*2^b) := by
  by_cases v : n≤7
  · have p : 0<4*2^b := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) v) (Nat.le_mul_of_pos_right _ p)
  have l : 3≤b := by
    apply Nat.le_of_not_gt
    intro small
    refine deadline (x:=x) (b:=b) ok (by decide : 0<6) (by decide) (fun i d => r i ?_)
    rw [delay,ite_eq_left rfl] at d
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7≤n)
  rw [Nat.add_comm 3,Nat.add_comm 7] at r
  have h := time_limit ((Bool.and_eq_true _ _).mp ok).1 (n:=k) (a:=a) (x:=x) r
  rw [Nat.add_comm 3,Nat.pow_add 3]
  exact Nat.mul_le_mul_left _ h

theorem necessary (h : Middle b n) : 3^n ≤ 3^7*(4*2^b) := by
  obtain ⟨y,_,u,v,k⟩ := h
  have size : y%2^(b+7)<2^(b+6) := by
    rw [show b+7=b+6+1 by omega,erase (x:=y) (v 0 (by omega))]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have run' : Clear b 6 n (y%2^(b+7)) := by
    intro i e
    rw [show b+7=b+6+1 by omega,← v.trace i e,bit_mod (by omega)]
    exact u i e
  apply duration (x:=y%2^(b+7)) checked
  refine still size run' ?_
  rw [show b+7=b+6+1 by omega,← v.trace n (Nat.le_refl _)]
  exact k

theorem six57 (s : x<2^63) (l : 45≤n) (c : Clear 57 6 n x) :
    orbit (step 64) n x<2^57 := by
  apply Nat.lt_of_not_ge
  intro high
  have f := Nat.le_trans (Nat.pow_le_pow_right (by decide) l)
    (duration checked (x:=x) (still s c high))
  exact Nat.not_le_of_gt (by decide : 3^7*(4*2^57)<3^45) f

end Collatz.Gap
