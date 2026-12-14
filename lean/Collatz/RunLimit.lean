import Collatz.Anchor

/-!
# How large can a later climb be?

A **loop step** goes from residue 26 to 26 modulo 27. Count these
steps with `VisitPieces.selfSteps` and new visits to $20\bmod27$
with `VisitPieces.arrivals`. A visit counts the step **entering**
the section, so an initial point already in it costs nothing.

Suppose that at our starting position $x$ we know $1000 G(x)\le B$
(`Bound`). Wait an arbitrary number of steps, seeing $j$ visits,
then count the loop steps $r$ in a further stretch without visits.
We will prove
$$
                  1000r+2000\le(B+2000)(317/200)^j .
$$
There is no condition on how long the wait takes. In particular
we can apply this after a binary window ends halfway through a
section. This lets us bound each climb individually and add the
bounds according to the order of the visits.
-/

namespace Collatz.Windows

open VisitPieces

/-!
## Before the first visit

On reaching residue 26 write $x+1=27\cdot2^r u$ with $u$ odd.
There can be at most $r$ loop steps before a new visit. Each
rise uses one factor of two. A fall to 13 forces a visit on
the very next step.
-/

theorem run_length {x r u t : Nat} (e : x+1=27*2^r*u) (odd : u%2=1)
    (none : arrivals t x=0) : selfSteps t x≤r := by
  induction t generalizing x r u with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have v : x%27=26 := by rw [Nat.mul_assoc] at e; omega
    cases r with
    | zero =>
      rw [Nat.pow_zero,Nat.mul_one] at e
      have b : x%2=0 := by omega
      have w : T x%27=13 := by rw [← residue_eq,v,b]; decide
      cases t with
      | zero => simp [selfSteps,kind,code,v,w]
      | succ t =>
        have a := (after_fall v b).1
        have c := arrivals_add 2 t x
        rw [show 2+t=t+1+1 by omega,none,a] at c
        omega
    | succ r =>
      rw [Nat.pow_succ',Nat.mul_assoc 27,Nat.mul_assoc 2] at e
      have b : x%2=1 := by omega
      have nx : T x+1=27*2^r*(3*u) := by
        rw [T,ite_eq_right (by omega : x%2≠0),Nat.mul_left_comm _ 3,Nat.mul_assoc 27]
        omega
      rw [arrivals] at none
      have h := ih nx (by omega) (by omega)
      rw [selfSteps]
      split <;> omega

theorem before_visit {x t B : Nat} (l : Large x) (b : Bound x B)
    (none : arrivals t x=0) : 1000*selfSteps t x≤B := by
  induction t generalizing x with
  | zero => simp [selfSteps]
  | succ t ih =>
    by_cases v : x%27=26
    · obtain ⟨r,u,e,odd⟩ := factor v
      have a := (root_width e odd b).1
      have h := run_length e odd none
      omega
    rw [arrivals] at none
    have q : ¬ Event x := by unfold Event; omega
    have h := nonpositive (x:=x) (l 0).2 q
    have d : Bound (T x) B := (b.after l 1).weaken (by rw [score,score]; omega)
    have a := ih (x:=T x) (l.after 1) d (by omega)
    have c : kind x≠3 := by unfold kind code; rw [ite_eq_right v]; split <;> decide
    simpa [selfSteps,c] using a

/-!
## Passing a visit

Write $r$ for the loop count up to the step which lands.
That final step cannot be a loop step. By `score_le` we
can start again with $B'=B+1170+585r$. Since $1000r\le B$,
we have $200(B'+2000)\le317(B+2000)$. This calculation
explains the shift by 2000 in the statement.
-/

theorem self_on_visit {x t : Nat} (hit : arriving (walk t x)=1) :
    selfSteps (t+1) x=selfSteps t x := by
  have a : T (walk t x)%27=20 := by unfold arriving at hit; split at hit <;> simp_all
  have k : kind (walk t x)≠3 := by simp [kind,code,a]
  rw [Anchor.self_add]
  simp [selfSteps,k]

theorem split_visit {x t : Nat} (pos : 0<arrivals t x) :
    ∃ i, i<t ∧ arrivals i x=0 ∧ arriving (walk i x)=1 := by
  induction t generalizing x with
  | zero => rw [arrivals] at pos; omega
  | succ t ih =>
    by_cases a : arriving x=1
    · exact ⟨0,by omega,rfl,a⟩
    have e : arriving x=0 := by unfold arriving at *; split at a <;> simp_all
    rw [arrivals,e,Nat.zero_add] at pos
    obtain ⟨i,lt,h,q⟩ := ih pos
    exact ⟨i+1,by omega,by rw [arrivals,e,h],q⟩

theorem new_budget {x t B : Nat} (l : Large x) (b : Bound x B)
    (none : arrivals t x=0) (hit : arriving (walk t x)=1) :
    ∃ C : Nat, Bound (walk (t+1) x) C ∧
      200*(C+2000) ≤ 317*(B+2000) := by
  have e := before_visit l b none
  have f := score_le (t+1) x (fun i _ => (l i).2)
  rw [Anchor.count_one,none,hit,self_on_visit hit] at f
  refine ⟨B+1170+585*selfSteps t x,(b.after l _).weaken ?_,by omega⟩
  omega

/-!
## Passing any number of visits

The later stretch can start a long way after the last arrival.
With no arrivals at all we can bound the count on the entire
path from the start through the end of this stretch. Otherwise
split off the first visit, use `new_budget` and induct.
-/

theorem run_limit {x t u B : Nat} (l : Large x) (b : Bound x B)
    (none : arrivals u (walk t x)=0) :
    (1000*selfSteps u (walk t x)+2000)*200^arrivals t x ≤
      (B+2000)*317^arrivals t x := by
  generalize eq : arrivals t x=j
  induction j generalizing x t B with
  | zero =>
    have n : arrivals (t+u) x=0 := by rw [arrivals_add,eq,none]
    have h := before_visit l b n
    rw [Anchor.self_add] at h
    simp only [Nat.pow_zero,Nat.mul_one]
    omega
  | succ j ih =>
    obtain ⟨i,lt,clear,hit⟩ := split_visit (x:=x) (t:=t) (by omega)
    obtain ⟨C,a,d⟩ := new_budget l b clear hit
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show i+1≤t by omega)
    rw [arrivals_add,Anchor.count_one,clear,hit] at eq
    have w : walk (i+1+v) x=walk v (walk (i+1) x) := orbit_add T _ _ _
    rw [w] at none ⊢
    have h := ih (l.after (i+1)) a none (by omega)
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_right 200 h) ?_
    rw [Nat.mul_right_comm (C+2000),Nat.mul_right_comm (B+2000),
      Nat.mul_comm (C+2000),Nat.mul_comm (B+2000)]
    exact Nat.mul_le_mul_right _ d

end Collatz.Windows
