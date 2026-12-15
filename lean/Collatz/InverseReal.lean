import Collatz.InverseTable

/-!
# The maximum is attained

There are two directions to prove. Any exact path
ending at $y$ with at most $j$ odd inputs scores at most
$R_j(y)$ (`Competitor.dominates`). For an even last
step the bound follows by adding one to the number of
terminal halvings (`Competitor.even`). For an odd last
step take $e=0$ (`Competitor.odd`).

Conversely, a maximizing choice in the recurrence can
be realized by an actual starting number (`Competitor.realizes`).
When the score is zero, just use $y$ itself. Otherwise
take a witness for the smaller table and append the
odd step and the $e$ halvings (`Competitor.append`).
This also gives an algorithm for recovering a path
when the stored score beats the reference path.
-/

namespace Collatz.Competitor

open FirstRows InverseTime

theorem even (j y : Nat) : reward j (2*y) ≤ reward j y+47468 := by
  cases j with
  | zero => simp [reward]
  | succ j =>
    rw [reward,top_le]
    intro e _
    have h := choice j y (e+1)
    unfold branch at h ⊢
    dsimp only at h ⊢
    rw [Nat.pow_succ, Nat.mul_assoc] at h
    split <;> split at h <;> omega

theorem odd {y : Nat} (a : y%3=2) (j : Nat) :
    reward j (prior y)+27767 ≤ reward (j+1) y := by
  simpa [branch,a] using choice j y 0

theorem dominates {t v j : Nat} (size : oddCount t v ≤ j) :
    75235*oddCount t v ≤ reward j (walk t v)+47468*t := by
  induction t generalizing j with
  | zero => simp [oddCount]
  | succ t ih =>
    rw [last_count] at size ⊢
    rw [show walk (t+1) v=T (walk t v) from orbit_succ ..]
    rcases (preimages _ _).mp (show T (walk t v)=T (walk t v) from rfl) with p|⟨p,q⟩
    · have a := even j (T (walk t v))
      rw [← p] at a
      have z : walk t v%2=0 := by omega
      have := ih (j:=j) (by omega)
      omega
    have z : walk t v%2=1 := by rw [q,prior]; omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [Nat.succ_eq_add_one]
    have a := odd p k
    rw [← q] at a
    have := ih (j:=k) (by omega)
    omega

theorem append {v y t e : Nat} (p : (2^e*y)%3=2)
    (a : walk t v=prior (2^e*y)) :
    walk (t+1+e) v=y ∧ oddCount (t+1+e) v=oddCount t v+1 := by
  have q : walk (t+1) v=2^e*y := (orbit_succ ..).trans ((preimages _ _).mpr (.inr ⟨p,a⟩))
  have r := skip_halves e y
  have u : walk t v%2=1 := by rw [a,prior];omega
  rw [oddCount_add,q,last_count,u,r.2,Nat.add_zero,walk,orbit_add]
  exact ⟨(congrArg (walk e) q).trans r.1,rfl⟩

theorem realizes (j y : Nat) : ∃ v t, walk t v=y ∧ oddCount t v ≤ j ∧
    reward j y+47468*t=75235*oddCount t v := by
  induction j generalizing y with
  | zero => exact ⟨y,0,rfl,Nat.le_refl _,rfl⟩
  | succ j ih =>
    by_cases z : reward (j+1) y=0
    · exact ⟨y,0,rfl,Nat.zero_le _,by rw [z];rfl⟩
    obtain ⟨e,_,a⟩ := attains (branch (reward j) y) j
    obtain ⟨v,t,h,l,w⟩ := ih (prior (2^e*y))
    change branch (reward j) y e=reward (j+1) y at a
    unfold branch at a
    dsimp only at a
    split at a
    next p =>
      have d := append p h
      exact ⟨v,_,d.1,by omega,by omega⟩
    next => omega

end Collatz.Competitor
