import Collatz.StreamRun
import Collatz.BinaryRoot

/-!
# Recovering a state from its answers

Suppose we can try every positive continuation $u$ but cannot see
the state. Can we recover $r,h,c$? Measure the increase in the
answer when we add a large power of two to $u$. Every halving
divides the difference by two. Every rise makes the difference
strictly larger than a halving would. So the **smallest** increase
comes from an entirely even continuation.

If the increase in the input to $H^r$ is $2^r a$, its output
increases by at least $a$ (`Stream.least_increase`). Equality forces
the original input to be exactly $2^r$ times the output.
This argument works with either clock.
-/

namespace Collatz.Stream

theorem even_step (slow : Bool) (x : Nat) :
    rule slow (2*x)=x := by
  cases slow <;> simp [rule,T,ordinary]

theorem even_run (slow : Bool) (r x : Nat) :
    orbit (rule slow) r (2^r*x) = x := by
  induction r with
  | zero => simp [orbit]
  | succ r ih => rw [orbit,Nat.pow_succ',Nat.mul_assoc,even_step,ih]

theorem least_increase (slow : Bool) (r x : Nat) {a : Nat} (pa : 0<a) :
    let f := orbit (rule slow) r
    f x+a ≤ f (x+2^r*a) ∧
      (f x+a = f (x+2^r*a) → 2^r*f x=x) := by
  induction r generalizing a x with
  | zero => simp [orbit]
  | succ r ih =>
    dsimp only
    simp only [orbit,Nat.pow_succ',Nat.mul_assoc]
    by_cases e : x%2=0
    · have t : rule slow x = x/2 := by rw [show x=2*(x/2) by omega, even_step]; omega
      have t' : rule slow (x+2*(2^r*a)) = x/2 + 2^r*a := by
        rw [show x+2*(2^r*a)=2*(x/2 + 2^r*a) by omega,even_step]
      rw [t,t']
      have v := ih (x/2) pa
      exact ⟨v.1,fun h => by have := v.2 h; omega⟩
    · let b := if slow then 6*a else 3*a
      have big : a < b := by unfold b; split <;> omega
      have t : rule slow (x+2*(2^r*a)) = rule slow x+2^r*b := by
        cases slow <;> simp [rule,T,ordinary,e,b,Nat.mul_left_comm (2^r) 3,
          Nat.mul_left_comm (2^r) 6] <;> omega
      rw [t]
      have := (ih (rule slow x) (show 0<b by omega)).1
      constructor <;> omega

/-!
## Making all the remaining steps even

The multiplier $3^h$ is odd. We can therefore choose $u$ so
that $3^h u+c$ is divisible by $2^r$. Adding $2^r$ if needed
makes $u$ positive. These two inputs also show that no next
output bit is forced yet (`Stream.both_parities`).
-/

open WordGrowth

theorem even_choice (s : State) :
    ∃ u v, 0<u ∧ 3^s.h*u+s.c = 2^s.r*v := by
  obtain ⟨v,hv⟩ := binaryRoot_dvd (odd_three_pow s.h) s.c s.r
  refine ⟨binaryRoot (3^s.h) s.c s.r + 2^s.r,v+3^s.h,
    Nat.add_pos_right _ (Nat.two_pow_pos _),?_⟩
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm (3^s.h) (2^s.r)]
  omega

theorem both_parities (slow : Bool) (s : State) :
    ∃ u v, 0<u ∧ 0<v ∧ s.value slow u % 2 ≠ s.value slow v % 2 := by
  obtain ⟨u,v,p,h⟩ := even_choice s
  refine ⟨u,u+2^s.r,p,Nat.add_pos_left p _,?_⟩
  have eq : 3^s.h*(u+2^s.r)+s.c=2^s.r*(v+3^s.h) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm (3^s.h) (2^s.r)]; omega
  unfold State.value
  rw [eq,h,even_run,even_run]
  have := odd_three_pow s.h
  omega

def slope (s : State) (D : Nat) := 2^(D-s.r)*3^s.h

theorem slope_le (slow : Bool) (s : State) {D : Nat} (d : s.r≤D) (u : Nat) :
    s.value slow u + slope s D ≤ s.value slow (u+2^D) ∧
    (s.value slow u + slope s D = s.value slow (u+2^D) →
       2^s.r*s.value slow u = 3^s.h*u+s.c) := by
  have pos : 0 < slope s D := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  have eq : 3^s.h*(u+2^D)+s.c = 3^s.h*u+s.c+2^s.r*slope s D := by
    unfold slope
    rw [Nat.mul_add,← Nat.mul_assoc (2^s.r),Nat.mul_comm (2^s.r),Nat.pow_sub_mul_pow _ d]
    rw [Nat.mul_comm (3^s.h) (2^D)]; omega
  unfold State.value
  rw [eq]
  exact least_increase slow s.r _ pos

theorem slope_attained (slow : Bool) (s : State) {D : Nat} (d : s.r≤D) :
    ∃ u, 0<u ∧ s.value slow u+slope s D=s.value slow (u+2^D) := by
  obtain ⟨u,v,p,h⟩ := even_choice s
  refine ⟨u,p,?_⟩
  have eq : 3^s.h*(u+2^D)+s.c=2^s.r*(v+slope s D) := by
    unfold slope
    rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc (2^s.r),Nat.mul_comm (2^s.r) (2^(D-s.r)),
      Nat.pow_sub_mul_pow _ d, Nat.mul_comm (3^s.h) (2^D)]; omega
  unfold State.value
  rw [eq,h,even_run,even_run]

end Collatz.Stream
