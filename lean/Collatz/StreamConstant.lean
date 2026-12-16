import Collatz.StreamBreakPeriod

/-!
# The order of two operations makes a difference of one

We now know that $g(3x+1)=g(4x+1)=g(x)$ for all $x$.
Compare the two possible orders of application.
$$
 \begin{aligned}
       3(4x+1)+1&=12x+4,\\
       4(3x+1)+1&=12x+5.
 \end{aligned}
$$
Thus $g$ has the same answer at $12x+4$ and $12x+5$.
The reduced period $p$ is prime to 12. By adding a
suitable multiple of $p$, **any** pair of consecutive
integers can be put into these two classes. So $g$ is
constant.

For the original question $S$, every positive integer
prime to three can be put in the class $1\bmod3$ by at
most one doubling. Every other positive integer can be
halved until odd. One more step takes it to $2\bmod3$.
Thus $S$ is constant on all positive integers. There is
no requirement on its answer at zero.
-/

namespace Collatz.TwoBases

open Basin

variable {g S : Question} {p : Nat}

theorem adjust (two : p%2≠0) (three : p%3≠0) (x : Nat) :
    ∃ t y, x+t*p=12*y+4 := by
  have inv : (p*p)%12=1 := by
    rw [Nat.mul_mod]
    rcases (show p%12=1 ∨ p%12=5 ∨ p%12=7 ∨ p%12=11 by omega) with h|h|h|h <;> rw [h] <;> decide
  let t := (16-x%12)*p
  have e : (x+t*p)%12=4 := by
    unfold t
    rw [Nat.mul_assoc,Nat.add_mod,Nat.mul_mod _ (p*p),inv]
    omega
  exact ⟨t,(x+t*p)/12,by omega⟩

theorem neighbors (per : Period g p) (two : p%2≠0) (three : p%3≠0)
    (a : Fixed g 3) (b : Fixed g 4) (x : Nat) : g (x+1) ↔ g x := by
  obtain ⟨t,y,e⟩ := adjust two three x
  rw [← per.many (x+1) t,← per.many x t,Nat.add_right_comm x 1,e,
    show 12*y+4+1=4*(3*y+1)+1 by omega,show 12*y+4=3*(4*y+1)+1 by omega,
    b _,a _,a _,b _]

theorem constant (four : Fixed g 4) (rule : EvenRule g) (e : Eventual g) (x : Nat) :
    g x ↔ g 0 := by
  obtain ⟨p,z,a⟩ := from_tail four e
  obtain ⟨_,_,per,t,u,three⟩ := reduce four rule z a
  induction x with
  | zero => rfl
  | succ x ih => exact (neighbors per t u three four x).trans ih

theorem promote (a : Invariant S) (same : ∀ x, third S x ↔ third S 0)
    (x : Nat) (p : 0<x) : S x ↔ S 1 := by
  have one (n : Nat) (u : n%3=1) : S n ↔ S 1 := by
    have e : S (1+3*(n/3)) ↔ S 1 := same (n/3)
    rwa [show 1+3*(n/3)=n by omega] at e
  have two (n : Nat) (u : n%3=2) : S n ↔ S 1 :=
    (a.double n).symm.trans (one _ (by omega))
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases b : x%2=0
    · exact (a x).symm.trans (ih (T x) (by unfold T;split <;> omega) (T_pos p))
    · exact (a x).symm.trans (two _ (by unfold T;split <;> omega))

theorem rigidity (a : Invariant S) (reg : Regular S) (x : Nat) (p : 0<x) :
    S x ↔ S 1 :=
  promote a (constant (rules a).1 (rules a).2 (restricted a reg)) x p

end Collatz.TwoBases
