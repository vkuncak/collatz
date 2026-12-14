import CollatzAnalysis.SquareTail
import Collatz.WinningMass

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier Pairs

/-!
# Certified integer approximation of the limit

The numerator in core Lean runs the finite test directly,
starting at all binary representatives. For $k$ bits of
absolute accuracy we give an explicit sufficient depth.
The code specifying that depth is intentionally kept
separate from the computations at small lengths.
-/

theorem mass_fraction (n : ℕ) : wins 9 n=(winningMass n:ℝ)/10^n := by
  rw [wins,mass,pool,sum_filter,winningMass,← tally_cast,← period_total]
  apply sum_congr rfl
  intro w hw
  have l := mem_words.mp hw
  have e : rejected (firstSource w) n ↔ ¬Live w := by
    rw [rejected_iff_loss,Live,l,not_not]
  by_cases c : Live w
  · rw [ite_eq_left c,ite_eq_right (mt e.mp (not_not.mpr c))]
    rw [wt,Neighbors.square,(row_data l).1,l]
    norm_num
  rw [ite_eq_right c,ite_eq_left (e.mpr c)]
  simp

theorem block_formula : tailBase span=1-1/(errorBlock:ℝ) := by
  simp only [tailBase,errorBlock,span,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,
    Nat.cast_ofNat]

theorem block_half {B : ℕ} (b : 1<B) :
    (1-1/(B:ℝ))^B ≤ 1/2 := by
  have g : (1:ℝ)<B := by exact_mod_cast b
  have z : 0<(B:ℝ) := by linarith
  have u := one_add_mul_le_pow (show (-2:ℝ)≤1/(B:ℝ) by
    linarith [one_div_pos.mpr z]) B
  have a : 0<1-1/(B:ℝ) :=
    sub_pos.mpr (by rw [div_lt_iff₀ z];linarith)
  have h := pow_le_one₀ (n:=B)
    (mul_nonneg (show 0≤1+1/(B:ℝ) by positivity) a.le)
    (show (1+1/(B:ℝ))*(1-1/(B:ℝ))≤1 by nlinarith [sq_nonneg (1/(B:ℝ))])
  rw [mul_pow] at h
  rw [mul_one_div,div_self z.ne'] at u
  linarith [mul_le_mul_of_nonneg_right u (pow_pos a B).le]

-- The elementary comparison with 2^480 uses a 481-bit integer.
set_option exponentiation.threshold 480 in
theorem block_error (k : ℕ) : squareError (wordDepth k)≤1/(2:ℝ)^k := by
  have c := (base_bounds span).1
  have t := (base_bounds span).2.1
  have b : (tailBase span)^errorBlock ≤ 1/2 := by
    rw [block_formula]
    exact block_half block_size.1
  have u : (tailBase span)^(wordDepth k+1) ≤ (1/2:ℝ)^(k+480) := by
    rw [pow_succ,wordDepth,pow_mul]
    exact (mul_le_of_le_one_right (by positivity) t.le).trans
      (pow_le_pow_left₀ (by positivity) b _)
  have h : 5/(1-tailBase span)^5 ≤ (2:ℝ)^480 := by
    rw [block_formula,sub_sub_cancel,div_pow,one_pow,div_div_eq_mul_div,div_one]
    exact_mod_cast block_size.2.le
  refine (mul_le_mul h u (by positivity) (by positivity)).trans_eq ?_
  rw [one_div,inv_pow,← div_eq_mul_inv,pow_add]
  field_simp

theorem rounded_wins (k : ℕ) :
    (winningBits k:ℝ)/2^k≤wins 9 (wordDepth k) ∧
    wins 9 (wordDepth k)≤(winningBits k:ℝ)/2^k+1/2^k := by
  rw [mass_fraction,← add_div,div_le_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h := bits_bracket k
  rw [mul_comm (winningMass (wordDepth k):ℝ)]
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.le⟩

theorem winning_bits (k : ℕ) :
    |(winningBits k:ℝ)/2^k-share 9 Live| ≤ 1/(2:ℝ)^k := by
  obtain ⟨p,q⟩ := rounded_wins k
  obtain ⟨a,b⟩ := square_interval (wordDepth k)
  rw [abs_le]
  constructor <;> linarith [block_error k]

theorem limit_with_bits :
    ∃ c : ℝ, Tendsto (fun n => (winningSquares n:ℝ)/allSquares n) atTop (𝓝 c) ∧
      ∀ k : ℕ, |(winningBits k:ℝ)/2^k-c|≤1/(2:ℝ)^k :=
  ⟨_,squared_share,winning_bits⟩

end

end CollatzAnalysis.Survival
