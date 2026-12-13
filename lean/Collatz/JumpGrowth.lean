import Collatz.ExcursionReturn

/-!
# Growth over a sequence of marked returns

For a segment staying above 32 before its endpoint, finishing at least
as high as it started requires $5t<8h$, where $h$ counts odd inputs.
If it ends at a mark then `jump_growth` bounds its duration by
$16v-5$, where $v$ counts marked inputs before the endpoint. For two
successive marks $v=1$, so a nondecreasing jump takes at most 11
shortcut steps.

Up to a marked endpoint, each unmarked input above the base starts
a block of nonpositive score. A witness extending past the endpoint
already gives nonpositive score at the endpoint. This bounds the
total score by two per marked input. The stronger threshold of five
odd inputs out of eight then gives a bound on nondecreasing segments.
-/

namespace Collatz.Excursion

private theorem log_after {x t j : Nat} (hx : 0 < x)
    (le : j ≤ x.log2) (fit : t ≤ j) : j-t ≤ (walk t x).log2 := by
  have scale (a n : Nat) : a ≤ 2^n * walk n a := by
    induction n generalizing a with
    | zero => simp [walk,orbit]
    | succ n ih =>
      rw [Nat.pow_succ', Nat.mul_assoc, show walk (n+1) a = walk n (T a) from rfl]
      have b := Nat.mul_le_mul_left 2 (ih (T a))
      have : a ≤ 2 * T a := by unfold T; split <;> omega
      exact Nat.le_trans this b
  apply (Nat.le_log2 (Nat.ne_of_gt (walk_pos hx t))).mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := t))
  rw [← Nat.pow_add,Nat.add_sub_of_le fit]
  exact Nat.le_trans ((Nat.le_log2 (Nat.ne_of_gt hx)).mp le) (scale x t)

/-- The endpoint is excluded from both counts. The segment need not
start at a mark and may include intermediate marks. -/
theorem score_bound {x t : Nat} (endpt : Exceptional (walk t x))
    (above : ∀ i, i < t → 32 < walk i x) :
    5 * oddCount t x ≤ 3 * t + 2 * visits t x := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    cases t with
    | zero => simp [oddCount]
    | succ s =>
      have big : 32 < x := above 0 (Nat.succ_pos _)
      by_cases mark : Exceptional x
      · have tail := ih s (Nat.lt_succ_self _) (x := T x) endpt
          (fun i hi => above (i+1) (Nat.succ_lt_succ hi))
        rw [visits,ite_eq_left mark,oddCount]
        omega
      obtain ⟨j,le,pos,few⟩ := Classical.byContradiction fun h => mark ⟨big,h⟩
      by_cases fit : j ≤ s+1
      · obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le fit
        have split_at (i : Nat) : walk (j+i) x = walk i (walk j x) := orbit_add T _ _ _
        rw [eq,split_at] at endpt
        have tail := ih u (by omega) endpt (fun i hi => by
          rw [← split_at]; exact above _ (by omega))
        rw [eq,oddCount_add,visits_add]
        omega
      · have rem := log_after (x := x) (t := s+1) (j := j) (by omega) (by omega) (by omega)
        have more : 3*(j-(s+1)) < 5*oddCount (j-(s+1)) (walk (s+1) x) := by
          apply Nat.lt_of_not_ge
          exact fun low => endpt.2 ⟨_,by omega,by omega,low⟩
        have add := oddCount_add (s+1) (j-(s+1)) x
        rw [Nat.add_sub_of_le (by omega)] at add
        omega

theorem factor_bound {x t : Nat} (above : ∀ i, i < t → 32 < walk i x) :
    2^t * 33^(oddCount t x) * walk t x ≤ 100^(oddCount t x) * x := by
  induction t generalizing x with
  | zero => simp [walk,orbit,oddCount]
  | succ t ih =>
    have tail := ih (x := T x) (fun i hi => above (i+1) (Nat.succ_lt_succ hi))
    have big : 32 < x := above 0 (Nat.succ_pos _)
    have step : 2 * 33^(x%2) * T x ≤ 100^(x%2) * x := by
      rw [T]
      split
      · rename_i even
        rw [even,Nat.pow_zero]; omega
      · rw [show x%2 = 1 by omega,Nat.pow_one]; omega
    rw [oddCount,Nat.pow_succ,Nat.pow_add,Nat.pow_add,
        show walk (t+1) x = walk t (T x) from rfl]
    calc
      _ = 2*33^(x%2) * (2^t * 33^(oddCount t (T x)) * walk t (T x)) := by ac_rfl
      _ ≤ 2*33^(x%2) * (100^(oddCount t (T x)) * T x) := Nat.mul_le_mul_left _ tail
      _ = 100^(oddCount t (T x)) * (2*33^(x%2)*T x) := by ac_rfl
      _ ≤ 100^(oddCount t (T x)) * (100^(x%2) * x) := Nat.mul_le_mul_left _ step
      _ = _ := by ac_rfl

/-- Nondecrease above the base forces strictly more than five eighths
of the inputs to be odd, irrespective of marks. -/
theorem growth_score {x t : Nat} (pos : 0 < t) (above : ∀ i, i < t → 32 < walk i x)
    (grow : x ≤ walk t x) : 5 * t < 8 * oddCount t x := by
  have big : 32 < x := above 0 pos
  let h := oddCount t x
  have b : 2^t * 33^h ≤ 100^h := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left _ grow) (factor_bound above)) (by omega)
  have hn : h ≠ 0 := by
    intro z
    rw [z,Nat.pow_zero,Nat.mul_one] at b
    exact Nat.not_le_of_gt (Nat.one_lt_pow (Nat.ne_of_gt pos) (by decide)) b
  have a := Nat.pow_le_pow_left b 5
  have c := Nat.pow_lt_pow_left (by decide : 100^5 < 2^8 * 33^5) hn
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_comm t 5,Nat.mul_comm h 5] at a
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at c
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt a c))

/-- A segment with no marked input and with a marked endpoint contracts. -/
theorem suffix_drop {x t : Nat} (pos : 0 < t) (endpt : Exceptional (walk t x))
    (before : ∀ i, i < t → 32 < walk i x ∧ ¬ Exceptional (walk i x)) :
    walk t x < x := by
  have above := fun i h => (before i h).1
  have score := score_bound endpt above
  rw [visits_zero (fun i h => (before i h).2)] at score
  apply Nat.lt_of_not_ge
  intro grow
  have := growth_score pos above grow
  omega

/-- From a mark to a mark, the number of visits is the number of
successive jumps. A nondecrease costs at most 16 steps per jump
with five steps to spare over the whole segment. -/
theorem jump_growth {x t : Nat} (pos : 0 < t) (endpt : Exceptional (walk t x))
    (above : ∀ i, i < t → 32 < walk i x) (grow : x ≤ walk t x) :
    t ≤ 16 * visits t x - 5 := by
  have := growth_score pos above grow
  have := score_bound endpt above
  omega

/-- On a first return, the terminal score is at most the score of
every nonempty prefix. This part holds even on decreasing returns. -/
theorem jump_prefix_score {x t : Nat} (endpt : Exceptional (walk t x))
    (before : ∀ i, 0 < i → i < t → 32 < walk i x ∧ ¬ Exceptional (walk i x))
    (i : Nat) (pos : 0 < i) (le : i ≤ t) :
    5 * oddCount t x + 3 * i ≤ 5 * oddCount i x + 3 * t := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  have split_at (j : Nat) : walk (i+j) x = walk j (walk i x) := orbit_add T _ _ _
  have prior (j : Nat) (lt : j < u) :
      32 < walk j (walk i x) ∧ ¬ Exceptional (walk j (walk i x)) := by
    rw [← split_at]
    exact before _ (by omega) (by omega)
  rw [split_at] at endpt
  have b := score_bound endpt (fun j lt => (prior j lt).1)
  rw [visits_zero (fun j lt => (prior j lt).2)] at b
  rw [oddCount_add]
  omega

/-- The only possible pairs of length and odd count for a
nondecreasing mark-to-mark jump, together with the order test. -/
theorem jump_growth_cases {x t : Nat} (pos : 0 < t) (start : Exceptional x)
    (endpt : Exceptional (walk t x))
    (before : ∀ i, 0 < i → i < t → 32 < walk i x ∧ ¬ Exceptional (walk i x))
    (grow : x ≤ walk t x) :
    ((t = 1 ∧ oddCount t x = 1) ∨ (t = 3 ∧ oddCount t x = 2) ∨
     (t = 6 ∧ oddCount t x = 4) ∨ (t = 11 ∧ oddCount t x = 7)) ∧
    ∀ i, 0 < i → i ≤ t → 5 * oddCount t x + 3 * i ≤ 5 * oddCount i x + 3 * t := by
  refine ⟨?_,jump_prefix_score endpt before⟩
  have above (i : Nat) (lt : i < t) : 32 < walk i x := by
    cases i with
    | zero => exact start.1
    | succ i => exact (before _ (Nat.succ_pos _) lt).1
  have once : visits t x = 1 := by
    cases t with
    | zero => omega
    | succ s =>
      rw [visits,ite_eq_left start,visits_zero (x := T x) (t := s)
        (fun i hi => (before (i+1) (Nat.succ_pos _) (Nat.succ_lt_succ hi)).2)]
  have low := growth_score pos above grow
  have high := score_bound endpt above
  have limit := jump_growth pos endpt above grow
  have score : 5 * oddCount t x = 3 * t + 1 ∨ 5 * oddCount t x = 3 * t + 2 := by omega
  rcases score with h | h <;> omega

end Collatz.Excursion
