import Collatz.BandBranch

/-!
# Why the test suffices

Each step doubles the input spacing. After 33
steps it is exactly $D$. The combined lookup
therefore applies (`Band.trace_complete`).

Now suppose the test reported success despite
a missed start. Its 26th odd state would have
a stored key and the required high continuation.
It occurs in the initial list of **all** odd
states $H+1+2k$. That list would have failed
the test (`Band.first_odd`), a contradiction.
This proves `Band.verified`, conditional only
on the result returned by the executable test.
-/

namespace Collatz.Band

variable {A : Table} {x y d p n k i : Nat}

theorem stride0 (e : k%2=0) (a : Nat) : a*k=2*a*(k/2) := by
  rw [Nat.mul_comm 2, Nat.mul_assoc,show 2*(k/2)=k by omega]

theorem stride1 (e : k%2≠0) (a : Nat) : a*k=a+2*a*(k/2) := by
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  calc
    a*k = a*(1+2*(k/2)) := by rw [show 1+2*(k/2)=k by omega]
    _ = _ := by rw [Nat.mul_add,Nat.mul_one]

theorem trace_complete (w : 2^i*d=D) : Complete A i d (trace A i) := by
  induction i generalizing d with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at w
    intro x y p n k _ b m t
    rw [trace]
    rw [w] at m
    exact join_impossible m b t
  | succ i ih =>
    have h : Complete A i (2*d) (trace A i) := ih (d:=2*d) (by rwa [← Nat.mul_assoc,← Nat.pow_succ])
    intro x y p n k pos b m t
    rw [trace]
    by_cases e : k%2=0
    · rw [stride0 e d] at m
      rw [stride0 e p] at t
      rw [branch_complete h pos (by omega : k/2<(n+1)/2) m t,Bool.false_and]
    rw [stride1 e d,← Nat.add_assoc] at m
    rw [stride1 e p,← Nat.add_assoc] at t
    rw [branch_complete h pos (by omega : k/2<n/2) m t,Bool.and_false]

theorem first_odd (m : Hit A x) :
    branch (trace A 32) (H+1) (H+1) 2 1 ((L-H)/2)=false := by
  have l := m.2.1.start
  have p := m.1
  obtain ⟨k,b,e⟩ : ∃ k, k<(L-H)/2 ∧ x=H+1+2*k := by
    unfold High H L at l
    unfold L H
    exact ⟨(x-H)/2,by unfold H;omega,by unfold H;omega⟩
  apply branch_complete (trace_complete (by decide : 2^32*2=D)) (by decide) b
  · rwa [← e]
  rw [Nat.mul_one,← e]
  exact m.2.1

theorem verified (scan : run 25=true) (a : High x) : both x=true := by
  cases h : both x with
  | true => rfl
  | false =>
    obtain ⟨z,p⟩ := key_at_middle a h
    have no := first_odd p
    rw [run,no] at scan
    contradiction

end Collatz.Band
