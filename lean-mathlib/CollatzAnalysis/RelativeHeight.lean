import CollatzAnalysis.EqualHeights

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# When the row is sampled in proportion to its squared height

A test must accept equality and can only accept pairs when
the second height is at least some fixed positive fraction
of the first. All such tests have the same limiting success
probability. This includes the test for equality itself.
-/

theorem probe_bounds (P : ℕ → ℕ → Prop) {c : ℝ} (p : 0≤c)
    (same : ∀ x, P x x) (small : ∀ x y, P x y → (x:ℝ) ≤ c*y) (i j n : ℕ) :
    probe Eq i j n ≤ probe P i j n ∧
    probe P i j n ≤ probe Eq i j n + c * (entry i j n - probe Eq i j n) := by
  constructor
  · apply sum_le_sum
    intro x _
    split
    · next h => simp [h,same]
    split
    · unfold columnSquare; positivity
    exact le_rfl
  rw [probe,probe,entry,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : Collatz.walk n (x+i) = Collatz.walk n (x+j)
  · simp [h,same,columnSquare,sq]
  simp only [ite_eq_right h,sub_zero,zero_add]
  split
  · next t =>
    rw [columnSquare,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sq,mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (small _ _ t) (by positivity)
  positivity

theorem probe_limit (P : ℕ → ℕ → Prop) {c : ℝ} (p : 0≤c)
    (same : ∀ x, P x x) (small : ∀ x y, P x y → (x:ℝ) ≤ c*y) (i j : ℕ) :
    Tendsto (probe P i j) atTop (𝓝 (rho (gap i j) * (1/3:ℝ))) := by
  have s := equality_limit i j
  have t := s.add (((entry_limit i j).sub s).const_mul c)
  rw [sub_self,mul_zero,add_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le s t
    (fun n => (probe_bounds P p same small i j n).1)
    (fun n => (probe_bounds P p same small i j n).2)

def share (P : ℕ → ℕ → Prop) (i j n : ℕ) := probe P i j n / entry i i n

theorem same_limit (i : ℕ) : Tendsto (entry i i) atTop (𝓝 (1/3:ℝ)) := by
  simpa only [show gap i i=0 by simp [gap],rho_zero,one_mul] using entry_limit i i

theorem share_limit (P : ℕ → ℕ → Prop) {c : ℝ} (p : 0≤c)
    (same : ∀ x, P x x) (small : ∀ x y, P x y → (x:ℝ) ≤ c*y) (i j : ℕ) :
    Tendsto (share P i j) atTop (𝓝 (rho (gap i j))) := by
  have t := (probe_limit P p same small i j).div (same_limit i) (by norm_num)
  rw [mul_div_cancel_right₀ _ (by norm_num : (1/3:ℝ) ≠ 0)] at t
  exact t

def above (e : ℝ) (x y : ℕ) : Prop := e*x ≤ y

theorem equal_share (i j : ℕ) :
    Tendsto (share Eq i j) atTop (𝓝 (rho (gap i j))) :=
  share_limit Eq (by norm_num : (0:ℝ)≤1) (fun _ => rfl) (by rintro x _ rfl; simp) i j

theorem above_share {e : ℝ} (p : 0 < e) (q : e ≤ 1) (i j : ℕ) :
    Tendsto (share (above e) i j) atTop (𝓝 (rho (gap i j))) := by
  apply share_limit (above e) (show 0≤1/e by positivity) _ _ i j
  · intro x
    exact mul_le_of_le_one_left (by positivity) q
  intro x y h
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ p,mul_comm]
  exact h

end

end CollatzAnalysis.Pairs
