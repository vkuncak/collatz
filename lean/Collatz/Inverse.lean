import Collatz.Record

/-!
# Arithmetic inverse for record paths

## Solving backwards without enumerating every word

For a positive output $m$, write $2m-1=3^s u$ with $3\nmid u$.
If $u\equiv2\pmod3$ the least positive record source is
$(4^s u+1)/3$. Otherwise the inverse function reports zero.
The exchange of threes for fours comes from pairs of steps containing
one odd and one even input.

## Exercise 8.1

**Statement.** The record step takes 7 to 8. Does the formula give a
smaller source? What does it report for output 16?

<details class="proof" markdown="1">
<summary>Solution</summary>

For 8 we factor $15=3\cdot5$, giving $(4\cdot5+1)/3=7$.
For 16 the input to the test is $31\equiv1\pmod3$ and no positive
predecessor exists. This last fact will matter when composing inverses.

</details>

In 2m−1 replace each factor 3 by 4. A residue check on what
remains decides the range. Zero denotes no positive predecessor.
-/

namespace Collatz.Record

/-- Replace each factor of 3 in the argument by a factor of 4, leaving the
remaining part unchanged. -/
def swap (t : Nat) : Nat :=
  if 0 < t ∧ t%3 = 0 then 4*swap (t/3) else t
termination_by t
decreasing_by omega

/-- The least positive source of target index $m$ on the record clock. Zero
signals that the positive target has no such source. -/
def first (m : Nat) : Nat := if swap (2*m-1)%3 = 2 then (swap (2*m-1)+1)/3 else 0

/-- A candidate source $n$ and image $m$ are related by exchanging $s$ fours for
threes in the displayed equations. -/
def Edge (n m : Nat) : Prop :=
  ∃ s u : Nat, 3*n = 4^s*u+1 ∧ u%2 = 1 ∧ 2*m = 3^s*u+1

theorem swap_eq {u : Nat} (h : u%3 ≠ 0) (s : Nat) : swap (3^s*u) = 4^s*u := by
  induction s with
  | zero => simp only [Nat.pow_zero,Nat.one_mul]; rw [swap,ite_eq_right (by omega)]
  | succ s ih =>
    have hp : 0 < 3^s*u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [show 3^(s+1) = 3*3^s from Nat.pow_succ', Nat.mul_assoc, swap,
      ite_eq_left (by omega),show 3*(3^s*u)/3 = 3^s*u by omega, ih,
      Nat.pow_succ',Nat.mul_assoc]

private theorem units (t : Nat) (odd : t%2 = 1) :
    ∃ s u : Nat, t = 3^s*u ∧ u%3 ≠ 0 ∧ u%2 = 1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t%3 = 0
    · obtain ⟨s,u,e,h₃,h₂⟩ := ih (t/3) (by omega) (by omega)
      exact ⟨s+1,u,by rw [Nat.pow_succ',Nat.mul_assoc,← e]; omega,h₃,h₂⟩
    · exact ⟨0,t,by simp,h,odd⟩

theorem unit_four (s u : Nat) : (4^s*u)%3 = u%3 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.pow_succ', Nat.mul_assoc]; omega

theorem Edge.recover {n m : Nat} (h : Edge n m) : first m = n := by
  obtain ⟨s,u,e,_,f⟩ := h
  have := unit_four s u
  unfold first
  rw [show 2*m-1=3^s*u by omega,swap_eq (by omega),ite_eq_left (by omega)]
  omega

theorem Edge.pos {n m : Nat} (h : Edge n m) : 0 < n ∧ 0 < m := by
  obtain ⟨s,u,e,_,f⟩ := h
  omega

theorem first_zero : first 0 = 0 := by unfold first; rw [swap]; decide

theorem first_spec {m : Nat} (h : 0 < first m) : Edge (first m) m := by
  have hm : 0 < m := by
    by_cases he : m = 0
    · rw [he,first_zero] at h; omega
    omega
  obtain ⟨s,u,e,h₃,h₂⟩ := units (2*m-1) (by omega)
  refine ⟨s,u,?_,h₂,by omega⟩
  unfold first at h ⊢
  rw [e, swap_eq h₃] at h ⊢
  split at h <;> split <;> omega

theorem edge_iff {n m : Nat} : Edge n m ↔ 0 < n ∧ first m = n := by
  constructor
  · exact fun h => ⟨h.pos.1,h.recover⟩
  · rintro ⟨p,rfl⟩
    exact first_spec p

theorem range_test {m s u : Nat} (he : 2*m = 3^s*u + 1) (hu : u%3 ≠ 0) :
    0 < first m ↔ u%3 = 2 := by
  unfold first
  rw [show 2*m-1=3^s*u by omega,swap_eq hu,unit_four]
  have := unit_four s u
  split <;> omega

end Collatz.Record
