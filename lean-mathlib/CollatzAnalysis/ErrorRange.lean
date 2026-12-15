import CollatzAnalysis.ScoreRanges
import Collatz.RowReturn

/-!
Transfer the coefficient-stopping-time range to inverse error.
The external input is exactly `Comparison.SmallStartCST`. No such input
is used in the core result `Collatz.Multiplier.maximum51`.
-/

namespace CollatzAnalysis.Survival

open Collatz Collatz.Lesson Collatz.WordComparison Collatz.Multiplier
open CollatzAnalysis.Comparison

theorem return_search {x b : ℕ} (a : dropTime? x b = coefficientDrop? x b)
    (h : 3^oddCount b x < 2^b) : ∃ i, 0 < i ∧ i ≤ b ∧ walk i x≤x := by
  cases e : dropTime? x b with
  | some i =>
    obtain ⟨l,p,_⟩ := first_drop e
    have u : i≠0 := by rintro rfl; simp [walk,orbit] at p
    exact ⟨i,by omega,l,p.le⟩
  | none =>
    rw [a,coefficientDrop?] at e
    have q := first_spec (fun i => decide (3^oddCount i x < 2^i)) b
    rw [e] at q
    have z := q b (Nat.le_refl _)
    simp [h] at z

theorem return_range (rt : SmallStartCST) {n : ℕ} (h : n < 10439860591) :
    ReturnByContraction n := by
  intro x i l c
  by_cases k : 2 ≤ x
  · exact return_search (all_starts rt k (by omega)) c
  have b : 0 < i := by
    cases i with
    | zero => simp [oddCount] at c
    | succ => omega
  rcases Nat.eq_zero_or_pos x with rfl|p
  · exact ⟨1,by decide,b,by decide⟩
  have e : x=1 := by omega
  subst x
  have u : i≠1 := by rintro rfl; norm_num [oddCount] at c
  exact ⟨2,by decide,by omega,by decide⟩

theorem error_range (rt : SmallStartCST) {n : ℕ} (h : n < 10439860591) (y : ℕ) :
    excess n y ≤ tag (errorWord n) :=
  error_bound_of_return (return_range rt h) y

end CollatzAnalysis.Survival
