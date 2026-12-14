import CollatzAnalysis.RiseWindow

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# Discard the windows crossing the right edge

For a fixed radius R at most 2R windows cross the far end
of the starting interval. Even the largest single normalized
square there is at most (R+1)² times (9/10)^n. Move the
index of the remaining windows from the left edge to the
central row.
-/

theorem inject_sum {α β : Type} [DecidableEq β] {S : Finset α} {B : Finset β}
    (g : α → β) (h : Set.InjOn g S) (p : ∀ x ∈ S, g x ∈ B)
    (f : β → ℝ) (l : ∀ x ∈ B, 0 ≤ f x) :
    ∑ x ∈ S, f (g x) ≤ ∑ y ∈ B, f y := by
  rw [← sum_image h]
  apply sum_le_sum_of_subset_of_nonneg _ (fun y hy _ => l y hy)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact p x hx

def window (R : ℕ) := range (2*R+1)

def inside (e : ℝ) (R n x : ℕ) : Prop :=
  R≤x ∧ x+R < 2^n ∧ apart e (window R) R n (x-R)

def innerMass (e : ℝ) (R n : ℕ) := ∑ x ∈ range (2^n),
  if inside e R n x then columnSquare n x else 0

def boundary (R n : ℕ) := (2*R:ℝ) * ((R+1:ℝ)^2 * (9/10:ℝ)^n)

theorem boundary_small (R : ℕ) : Tendsto (boundary R) atTop (𝓝 0) := by
  have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤9/10) (by norm_num)).const_mul ((R+1:ℝ)^2)).const_mul (2*R:ℝ)
  rw [mul_zero,mul_zero] at t
  exact t

theorem one_square {x n : ℕ} (h : x<2^n) (R : ℕ) :
    columnSquare n (x+R) ≤ (R+1:ℝ)^2*(9/10:ℝ)^n := by
  have t := (height_later h R).trans (Nat.mul_le_mul_right _ (power_bound n (x+R)))
  rw [columnSquare,div_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.pow_le_pow_left t 2).trans_eq
    (show (3^n*(R+1))^2 = (R+1)^2*9^n by
      rw [mul_pow,mul_comm,← pow_mul,Nat.mul_comm n, pow_mul]
      rfl)

theorem boundary_count (n R : ℕ) :
    ((range (2^n)).filter (fun x => ¬ x+2*R < 2^n)).card ≤ 2*R := by
  let f := fun x => 2^n-1-x
  apply le_of_le_of_eq _ (card_range (2*R))
  apply card_le_card_of_injOn f
  · intro x h
    obtain ⟨l,m⟩ := mem_filter.mp h
    have := mem_range.mp l
    exact mem_range.mpr (by unfold f; omega)
  intro x hx y hy p
  have := mem_range.mp (mem_filter.mp hx).1
  have := mem_range.mp (mem_filter.mp hy).1
  unfold f at p
  omega

theorem move_center (e : ℝ) (R n : ℕ) :
    isolated e (window R) R n ≤ innerMass e R n + boundary R n := by
  rw [isolated,← sum_filter_add_sum_filter_not _ (fun x => x+2*R < 2^n)]
  apply add_le_add
  · let g := fun y => if inside e R n y then columnSquare n y else 0
    let S := (range (2^n)).filter (fun x => x+2*R < 2^n)
    have v (x : ℕ) (h : x ∈ S) : x+R ∈ range (2^n) :=
      mem_range.mpr (by have := (mem_filter.mp h).2; omega)
    have m (y : ℕ) (_ : y ∈ range (2^n)) : 0 ≤ g y := by
      unfold g columnSquare
      split <;> positivity
    apply le_of_eq_of_le _ (inject_sum (fun x => x+R)
      (fun _ _ _ _ p => Nat.add_right_cancel p) v g m)
    apply sum_congr rfl
    intro x hx
    have t : x+R+R < 2^n := by have := (mem_filter.mp hx).2; omega
    simp [g,inside,t]
  apply le_trans (sum_le_card_nsmul _ _ ((R+1:ℝ)^2*(9/10:ℝ)^n) ?_)
  · rw [nsmul_eq_mul,boundary]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast boundary_count n R) (by positivity)
  intro x hx
  split
  · exact one_square (mem_range.mp (mem_filter.mp hx).1) R
  positivity

theorem inside_lower (R : ℕ) {e : ℝ} (p : 0<e) (q : e≤1) :
    ∀ᶠ n in atTop, 2/125 < innerMass e R n := by
  have v := isolated_lower (window R) (i := R) (mem_range.mpr (by omega))
    p q (by norm_num : (1:ℝ)/20 < 33/625)
  filter_upwards [v,(same_limit R).eventually (lt_mem_nhds (by norm_num : (33:ℝ)/100<1/3)),
    (boundary_small R).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2000))] with n h a b
  rw [isolatedShare,lt_div_iff₀ (by linarith : 0 < entry R R n)] at h
  linarith [move_center e R n]

end

end CollatzAnalysis.Pairs
