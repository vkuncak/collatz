import Collatz.Basic

/-!
# Meetings across a gap in finite stopping times

Missing 1 through a specified time (`Gap.Late`) is a finite observation.
Suppose the path from $n$ misses 1 through time $b+d+2$ and meets the path
from $m$ by time $d$ on the first clock. Then $m$ misses 1 through time $b$
(`Gap.inherited`), even if it took many more steps to meet. A visit to 1
before the meeting would leave that path in the loop through 1 and 2.

If both paths reach the meeting by time $d$, the rival satisfies
$m\le n 2^{2d}$ (`Gap.competitor_size`). Each step at most doubles and at
least halves the input. Bounding both clocks therefore turns the search for a
rival into a finite one.
-/

namespace Collatz.Gap

/-- No visit to 1 from $x$ through time $t$, counting the starting position. -/
def Late (x t : Nat) := ∀ i, i ≤ t → walk i x ≠ 1

/-- At least one visit to 1 from $x$ by time $t$, possibly at time zero. -/
def Done (x t : Nat) := ∃ i, i ≤ t ∧ walk i x = 1

theorem late_iff (x t : Nat) : Late x t ↔ ¬ Done x t := by
  constructor
  · rintro late ⟨i,le,e⟩
    exact late i le e
  · exact fun miss i le e => miss ⟨i,le,e⟩

private theorem cycle (j : Nat) : walk j 1 = 1 ∨ walk j 1 = 2 := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih =>
    rw [show walk (j+1) 1 = T (walk j 1) from orbit_succ T j 1]
    rcases ih with e | e
    · rw [e]
      exact .inr rfl
    · rw [e]
      exact .inl rfl

/-- Only the time on the first arm is bounded. If the competing arm
has already hit one, the first arm hits one at or just after the meeting. -/
theorem inherited {n b d m i u : Nat} (late : Late n (b+d+2)) (hi : i ≤ d)
    (meet : walk i n = walk u m) : Late m b := by
  intro j hj e
  rcases Nat.le_total u j with before | after
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le before
    apply late (i+s) (by omega)
    rw [show walk (i+s) n = walk s (walk i n) from orbit_add T _ _ _,meet]
    exact (orbit_add T u s m).symm.trans e
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le after
    rw [show walk (j+s) m = walk s (walk j m) from orbit_add T _ _ _,e] at meet
    rcases cycle s with one | two
    · exact late i (by omega) (meet.trans one)
    · apply late (i+1) (by omega)
      rw [show walk (i+1) n = T (walk i n) from orbit_succ T _ _,meet,two]
      rfl

/-- A source with a sufficiently large stopping-time gap has no smaller
positive competitor, even at an arbitrarily late time on the other arm. -/
theorem no_smaller {n b d : Nat} (pos : 0 < n) (late : Late n (b+d+2))
    (small : ∀ m, 0 < m → m < n → Done m b) {m i u : Nat} (hm : 0 < m)
    (hi : i ≤ d) (meet : walk i n = walk u m) : n ≤ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  apply Nat.lt_of_not_ge
  intro le
  exact (late_iff m b).mp (inherited late hi meet) (small m hm (Nat.lt_succ_of_le le))

private theorem size (x i : Nat) : walk i x ≤ 2^i*x ∧ x ≤ 2^i*walk i x := by
  induction i generalizing x with
  | zero => simp [walk,orbit]
  | succ i ih =>
    have step : T x ≤ 2*x ∧ x ≤ 2*T x := by unfold T; split <;> omega
    obtain ⟨a,b⟩ := ih (T x)
    constructor
    · rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans a (Nat.mul_le_mul_left _ step.1)
    · rw [Nat.pow_succ',Nat.mul_assoc]
      exact Nat.le_trans step.2 (Nat.mul_le_mul_left _ b)

/-- Size bound retaining both actual meeting times. -/
theorem competitor_size {n m i u : Nat} (meet : walk i n = walk u m) :
    m ≤ n * 2^(i+u) := by
  have b := (size m u).2
  rw [← meet] at b
  rw [Nat.mul_comm n,Nat.add_comm i,Nat.pow_add,Nat.mul_assoc]
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (size n i).1)

theorem bounded {n m d i u : Nat} (hi : i ≤ d) (hu : u ≤ d)
    (meet : walk i n = walk u m) : m ≤ n * 2^(d+d) :=
  Nat.le_trans (competitor_size meet)
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) (Nat.add_le_add hi hu)))

end Collatz.Gap
