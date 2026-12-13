import Collatz.Competition
import Collatz.RecordPeriod

/-!
# Least sources stay at or above balance minus one

Fix a positive target and a number $k$ of record steps. Among sources reaching
that target in $k$ records, choose the least one. Along its shortcut walk up
to the target, balance never falls below $-1$ (`Record.K.strip_one`).

A dip to $-2$ would force a later return to balance zero at a smaller section
point. Discarding that entire beginning gives a smaller source for the same
target at the same record depth. This argument works even when the segment
includes earlier records.
-/

namespace Collatz.Record

/-- The finite clock stops upon reaching 1 or first attaining the given
balance. This version needs no nontermination hypothesis. -/
theorem finite_clock {x : Nat} (hx : x = 1 ∨ x%9 = 8) (k : Nat) :
    (walk (clock x k) x = 1 ∨ excess (clock x k) x = (k : Int)) ∧
      ∀ i, i < clock x k → walk i x ≠ 1 ∧ excess i x < (k : Int) := by
  induction k generalizing x with
  | zero => exact ⟨.inr rfl, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ k ih =>
    have stop (j : Nat) : clock 1 j = 0 := by
      induction j with
      | zero => rfl
      | succ j hj =>
        rw [clock,show gap 1 = 0 by decide,show landing 1 = 1 by decide,hj]
    rcases hx with rfl | hx
    · rw [stop]
      exact ⟨.inl rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
    obtain ⟨_,res,one,_⟩ := spec hx
    obtain ⟨hit,before⟩ := ih res
    have travel (i : Nat) : walk (gap x+i) x = walk i (landing x) := orbit_add T _ _ _
    rw [clock,travel]
    constructor
    · by_cases endpt : landing x = 1
      · left
        rw [endpt,stop]
        rfl
      rw [excess_add,one endpt]
      change _ ∨ 1 + excess (clock (landing x) k) (landing x) = _
      omega
    · intro i hi
      by_cases lt : i < gap x
      · obtain ⟨a,b⟩ := initial hx lt
        exact ⟨a,by omega⟩
      have alive : landing x ≠ 1 := by
        intro e
        rw [e,stop] at hi
        omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
      obtain ⟨a,b⟩ := before j (by omega)
      rw [travel,excess_add,one alive]
      change _ ∧ 1 + excess j (landing x) < _
      exact ⟨a,by omega⟩

theorem finite_clock_eq {x k t : Nat} (hx : x%9 = 8)
    (hit : excess t x = (k : Int))
    (first : ∀ i, i < t → walk i x ≠ 1 ∧ excess i x < (k : Int)) :
    clock x k = t := by
  obtain ⟨stop,early⟩ := finite_clock (.inr hx) k
  rcases Nat.lt_trichotomy (clock x k) t with lt | eq | gt
  · have := first _ lt; omega
  · exact eq
  · have := early _ gt; omega

theorem positive_clock {n k : Nat} (hn : 0 < n) (p : 0 < orbit step k n) :
    excess (clock (Nine.point n) k) (Nine.point n) = (k : Int) ∧
    ∀ i, i < clock (Nine.point n) k →
      walk i (Nine.point n) ≠ 1 ∧ excess i (Nine.point n) < (k : Int) := by
  have start := Nine.point_eq hn
  have finish := Nine.point_eq p
  obtain ⟨endpt,early⟩ := finite_clock (x := Nine.point n) (by omega) k
  rw [clock_walk,← point_orbit] at endpt
  exact ⟨endpt.resolve_left (by omega),early⟩

/-- Restarting from any balanced section visit before the last record
preserves the entire k-th output. -/
theorem balanced_meeting {k n m t : Nat} (hn : 0 < n) (p : 0 < orbit step k n)
    (hm : 0 < m) (le : t ≤ clock (Nine.point n) k)
    (bal : excess t (Nine.point n) = 0)
    (at_m : walk t (Nine.point n) = Nine.point m) :
    orbit step k m = orbit step k n := by
  obtain ⟨finish,before⟩ := positive_clock hn p
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le le
  rw [eq,excess_add,at_m,bal,Int.zero_add] at finish
  have base := Nine.point_eq hm
  have clk : clock (Nine.point m) k = d := by
    apply finite_clock_eq (by omega) finish
    intro j hj
    have h := before (t+j) (by omega)
    rw [excess_add,show walk (t+j) (Nine.point n) = walk j (walk t (Nine.point n))
      from orbit_add T _ _ _,at_m,bal,Int.zero_add] at h
    exact h
  have meet : Nine.point (orbit step k n) = Nine.point (orbit step k m) := by
    rw [point_orbit,point_orbit,← clock_walk,← clock_walk,eq,clk,
      show walk (t+d) (Nine.point n) = walk d (walk t (Nine.point n))
        from orbit_add T _ _ _,at_m]
  rw [← Nine.index_point (orbit step k m),← meet,Nine.index_point]

/-- A least positive source has no nonempty balanced return to the
section until its target record. -/
theorem K.no_balanced {n k t : Nat} (h : K k n)
    (pos : 0 < t) (le : t ≤ clock (Nine.point n) k)
    (bal : excess t (Nine.point n) = 0) :
    walk t (Nine.point n)%9 ≠ 8 := by
  intro r
  let m := Nine.index (walk t (Nine.point n))
  have at_m : walk t (Nine.point n) = Nine.point m :=
    (Nine.point_index (.inr r)).symm
  have hm : 0 < m := by unfold m Nine.index; omega
  have meet := balanced_meeting h.pos h.1 hm le bal at_m
  have bound := h.least meet
  have small := balanced_bound (Nine.point_eq h.pos)
    (show walk t (Nine.point n)+1 = 9*m by rw [at_m,Nine.point_eq hm]) pos bal
  omega

private theorem recover_section {x a b : Nat} (low : excess a x ≤ -2) (le : a ≤ b) :
    (excess b x < 0 ∧ (excess b x = -1 → walk b x%3 = 2)) ∨
    ∃ t, a < t ∧ t ≤ b ∧ excess t x = 0 ∧ walk t x%9 = 8 := by
  induction le with
  | refl => exact .inl ⟨by omega,by omega⟩
  | @step b le ih =>
    rcases ih with ⟨neg,r⟩ | ⟨t,lt,ub,bal,mod9⟩
    · have e := excess_succ b x
      have step_at : walk (b+1) x = T (walk b x) := orbit_succ T _ _
      by_cases hit : excess (b+1) x = 0
      · right
        refine ⟨b+1,Nat.lt_succ_of_le le,Nat.le_refl _,hit,?_⟩
        rw [step_at,T]; split <;> omega
      · left
        change excess (b+1) x < 0 ∧ (excess (b+1) x = -1 → walk (b+1) x%3 = 2)
        refine ⟨by omega,?_⟩
        intro h
        rw [step_at,T]; split <;> omega
    · exact .inr ⟨t,lt,by omega,bal,mod9⟩

/-- Sharp, depth-independent lower bound on the balance. -/
theorem K.strip_one {k n t : Nat} (h : K k n) (le : t ≤ clock (Nine.point n) k) :
    -1 ≤ excess t (Nine.point n) := by
  have finish := (positive_clock h.pos h.1).1
  by_cases low : excess t (Nine.point n) ≤ -2
  · rcases recover_section low le with neg | ⟨j,lt,ub,bal,mod9⟩
    · omega
    exact (h.no_balanced (by omega) ub bal mod9).elim
  omega

theorem survives_strip_one {n : Nat} (h : ∀ k, K k n) (t : Nat) :
    -1 ≤ excess t (Nine.point n) := by
  have hit := (positive_clock (h t).pos (h t).1).1
  apply (h t).strip_one
  have upper (i x : Nat) : excess i x ≤ (i : Int) := by
    induction i with
    | zero => exact Int.le_refl _
    | succ i ih => rw [excess_succ]; omega
  have := upper (clock (Nine.point n) t) (Nine.point n)
  omega

end Collatz.Record
