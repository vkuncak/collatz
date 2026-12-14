import CollatzAnalysis.RoundedRoom
import Collatz.ReachRight

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# Summing the limits over the gap

Fix a finite set of positive gaps. A balanced meeting at gap
j+1 requires at least j+1 whole units of correction. Sum a
nonnegative test function over all such units before taking
the average over words. The tests 1 and 2j+1 give the first
and second moment estimates respectively.
-/

theorem mark_room {w : Word} {d n : ℕ} (h : w.length=n)
    (p : Met d n (firstSource w)) : d ≤ ⌊room w⌋₊ := by
  subst n
  apply Nat.le_floor
  rw [room,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast right_bound (source_path w) p

theorem sum_marks {w : Word} {n : ℕ} (h : w.length=n)
    (S : Finset ℕ) (f : ℕ → ℝ) (p : ∀ j, 0≤f j) :
    ∑ j ∈ S, f j * mark (j+1) n w ≤ ∑ j ∈ range ⌊room w⌋₊, f j := by
  simp only [mark,mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => p i)
  intro j hj
  exact mem_range.mpr (mark_room h (mem_filter.mp hj).2)

theorem sum_lower (S : Finset ℕ) (f : ℕ → ℝ) (p : ∀ j, 0≤f j) (n : ℕ) :
    ∑ j ∈ S, f j * lower (j+1) n ≤
      (draw nine n).mean (fun w => ∑ j ∈ range ⌊room w⌋₊, f j) := by
  simp only [lower_mean,← Law.lmul,← Law.sum]
  apply Law.mono
  exact fun w hw => sum_marks (mem_words.mp hw) S f p

theorem rho_nonneg (d : ℕ) : 0≤rho d :=
  le_trans (lower_nonneg d 0) (bracket d 0).1

theorem sum_rho_le (S : Finset ℕ) (f : ℕ → ℝ) (p : ∀ j, 0≤f j)
    {b : ℝ} (h : ∀ n, (draw nine n).mean (fun w => ∑ j ∈ range ⌊room w⌋₊, f j) ≤ b) :
    ∑ j ∈ S, f j * rho (j+1) ≤ b := by
  apply le_of_tendsto (tendsto_finsetSum S (fun j _ =>
    (lower_limit (j+1)).const_mul (f j)))
  exact Eventually.of_forall fun n => (sum_lower S f p n).trans (h n)

theorem sum_rho (S : Finset ℕ) : ∑ j ∈ S, rho (j+1) ≤ 296/625 := by
  have q := sum_rho_le S (fun _ => 1) (fun _ => by norm_num) (b := 296/625)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,one_mul] at q
  exact q whole_mean

theorem sum_odd_rho (S : Finset ℕ) :
    ∑ j ∈ S, (2*(j:ℝ)+1) * rho (j+1) ≤ 3/2 := by
  apply sum_rho_le S _ (fun j => by positivity)
  intro n
  simp only [odd_sum]
  apply le_trans _ (second_bound n)
  apply Law.mono
  exact fun w _ => pow_le_pow_left₀ (by positivity) (Nat.floor_le (room_nonneg w)) _

theorem rho_series : Summable (fun j : ℕ => rho (j+1)) ∧
    ∑' j : ℕ, rho (j+1) ≤ 296/625 :=
  ⟨summable_of_sum_le (fun _ => rho_nonneg _) sum_rho,
    Real.tsum_le_of_sum_le (fun _ => rho_nonneg _) sum_rho⟩

theorem odd_series : Summable (fun j : ℕ => (2*(j:ℝ)+1) * rho (j+1)) ∧
    ∑' j : ℕ, (2*(j:ℝ)+1) * rho (j+1) ≤ 3/2 := by
  have p (j : ℕ) := mul_nonneg (show 0≤2*(j:ℝ)+1 by positivity) (rho_nonneg (j+1))
  exact ⟨summable_of_sum_le p sum_odd_rho,Real.tsum_le_of_sum_le p sum_odd_rho⟩

theorem rho_quadratic (d : ℕ) : (d:ℝ)^2 * rho d ≤ 3/2 := by
  apply le_of_tendsto ((lower_limit d).const_mul ((d:ℝ)^2))
  apply Eventually.of_forall
  intro n
  rw [lower_mean,← Law.lmul]
  apply le_trans _ (second_bound n)
  apply Law.mono
  intro w hw
  rw [mark]
  split
  · next h =>
    rw [mul_one]
    apply pow_le_pow_left₀ (by positivity)
    exact (Nat.cast_le.mpr (mark_room (mem_words.mp hw) h)).trans
      (Nat.floor_le (room_nonneg w))
  · rw [mul_zero]
    exact sq_nonneg _

theorem tail_bound (m : ℕ) : (2*(m:ℝ)+1) * (∑' j : ℕ, rho (j+m+1)) ≤ 3/2 := by
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le (fun _ => mul_nonneg (by positivity) (rho_nonneg _))
  intro S
  apply le_trans _ (sum_odd_rho (S.image (fun i => i+m)))
  rw [sum_image (by exact fun _ _ _ _ e => Nat.add_right_cancel e)]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (rho_nonneg _)
  push_cast
  linarith [show (0:ℝ)≤j by positivity]

end

end CollatzAnalysis.Pairs
