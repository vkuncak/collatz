import Collatz.StreamDoubleQuestion

/-!
# Why two steps in the index suffice

Apply $x\mapsto3x+1$ twice in each sequence. On the first
side of the bridge we get
$$g(2x+1)=g(18x+13)=h(27x+20).$$
On the second we get $h(3x+2)=h(27x+22)$. Thus $h$ agrees
at positions two apart for the progression $27x+20$.

Every residue modulo the period of $h$ occurs on that
progression since the period is prime to three. We can
remove one factor of three at a time by adding multiples
of the period. Hence two is a period as well. Having an
odd period and period two makes $h$ constant. Now the
bridge makes $g$ constant with the same answer.
-/

namespace Collatz.TwoBases

open Basin

variable {g h : Question} {p d : Nat}

theorem gap (a : Fixed g 3) (b : Fixed h 3) (link : ∀ x, g (2*x+1) ↔ h (3*x+2)) (x : Nat) :
    h (27*x+22) ↔ h (27*x+20) := by
  rw [show 27*x+22=3*(3*(3*x+2)+1)+1 by omega,b _,b _,← link x,
    show 27*x+20=3*(9*x+6)+2 by omega,← link (9*x+6),
    show 2*(9*x+6)+1=3*(3*(2*x+1)+1)+1 by omega,a _,a _]

theorem strip_three (per : Period h p) (unit : p%3≠0)
    (eq : ∀ x, h (d*3*x+22) ↔ h (d*3*x+20)) (x : Nat) :
    h (d*x+22) ↔ h (d*x+20) := by
  obtain ⟨t,r⟩ : ∃ t, (x+t*p)%3=0 := by
    rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with e|e|e
    · exact ⟨0,by omega⟩
    · by_cases z : p%3=1
      · exact ⟨2,by omega⟩
      exact ⟨1,by omega⟩
    · by_cases z : p%3=1
      · exact ⟨1,by omega⟩
      exact ⟨2,by omega⟩
  have k := eq ((x+t*p)/3)
  rw [Nat.mul_assoc d 3,show 3*((x+t*p)/3)=x+t*p by omega,Nat.mul_add,← Nat.mul_assoc,
    Nat.add_right_comm (d*x) (d*t*p) 22,Nat.add_right_comm (d*x) (d*t*p) 20,per.many,per.many] at k
  exact k

theorem second_constant (good : GoodPeriod h) (eq : ∀ x, h (27*x+22) ↔ h (27*x+20))
    (x : Nat) : h x ↔ h 0 := by
  obtain ⟨p,z,per,t,b,_⟩ := good
  have e := strip_three (d:=1) per b
    (strip_three (d:=3) per b (strip_three (d:=9) per b eq))
  have two : Period h 2 := by
    intro i
    have big : 20≤20*p := Nat.le_mul_of_pos_right _ z
    have r := e (i+20*p-20)
    rwa [show 1*(i+20*p-20)+22=i+2+20*p by omega,
      show 1*(i+20*p-20)+20=i+20*p by omega,per.many,per.many] at r
  induction x with
  | zero => rfl
  | succ x ih =>
    have k := two.many (x+1) (p/2)
    rw [show x+1+p/2*2=x+p by omega,per x] at k
    exact k.symm.trans ih

theorem agreement (u : GoodPeriod g) (v : GoodPeriod h)
    (link : ∀ x, g (2*x+1) ↔ h (3*x+2)) (x : Nat) : g x ↔ h 0 := by
  obtain ⟨p,_,per,t,_,a⟩ := u
  obtain ⟨_,_,_,_,_,b⟩ := (show GoodPeriod h from v)
  have odd (i : Nat) (z : i%2=1) : g i ↔ h 0 := by
    have r := (link (i/2)).trans (second_constant v (gap a b link) _)
    rwa [show 2*(i/2)+1=i by omega] at r
  by_cases w : x%2=1
  · exact odd x w
  exact (per x).symm.trans (odd _ (by omega))

end Collatz.TwoBases
