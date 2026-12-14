import CollatzAnalysis.Ballot
import CollatzAnalysis.PowerFactor

/-!
# Weighting words by a power of the endpoint

Set the fall weight to 1 and the rise weight to z. At z = 3^p
this describes the dependence on the number of rises in a p-th
power of the multiplier. We need a fixed share of the total
weight on words whose score never becomes negative.
-/

namespace CollatzAnalysis.Powers

open Collatz Collatz.FirstRows Collatz.ResidueProduct Table Finset
open scoped Classical

theorem all_words (z : ℝ) (n : ℕ) :
    ∑ w ∈ words n, z ^ ones w = (1+z)^n := by
  induction n with
  | zero => simp [words,ones]
  | succ n ih =>
    rw [split_words]
    simp only [ones_fall,ones_rise,pow_succ,sum_add_distrib,← sum_mul,ih]
    ring

noncomputable def safe (s n : ℕ) := (words n).filter (Credit s)

noncomputable def kept (z : ℝ) (s n : ℕ) := ∑ w ∈ safe s n, z ^ ones w

theorem keep_step (z : ℝ) (s n : ℕ) :
    kept z s (n+1) = (if 2≤s then kept z (s-2) n else 0) + z*kept z (s+1) n := by
  unfold kept safe
  simp only [sum_filter]
  rw [split_words,sum_add_distrib,mul_sum]
  congr 1
  · split
    · rename_i h
      simp [Credit,h,ones_fall]
    · rename_i h
      simp [Credit,h]
  · simp only [Credit,ones_rise,pow_succ',mul_ite,mul_zero]

noncomputable def chance (s : ℕ) := 1-(4/5:ℝ)^(s+1)

theorem keep_credit {z : ℝ} (u : 3≤z) (s : ℕ) :
    chance s*(1+z) ≤ (if 2≤s then chance (s-2) else 0) + z*chance (s+1) := by
  match s with
  | 0 | 1 => norm_num [chance]; linarith
  | s+2 =>
    simp only [show 2≤s+2 by omega,ite_true,Nat.add_sub_cancel,chance]
    rw [pow_succ _ (s+2+1),pow_succ _ (s+2),pow_succ _ (s+1)]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤4/5) (s+1),
      mul_nonneg (sub_nonneg.mpr u) (pow_nonneg (by norm_num : (0:ℝ)≤4/5) (s+1))]

theorem keep_lower {z : ℝ} (u : 3≤z) (s n : ℕ) :
    chance s * (1+z)^n ≤ kept z s n := by
  have z₀ : 0≤z := by linarith
  induction n generalizing s with
  | zero =>
    have h : 0 ≤ (4/5:ℝ)^(s+1) := by positivity
    simp [chance,kept,safe,words,sum_filter,ones,Credit,h]
  | succ n ih =>
    rw [keep_step,pow_succ',← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (keep_credit u s) (by positivity : 0≤(1+z)^n)).trans ?_
    rw [add_mul,mul_assoc]
    apply add_le_add _ (mul_le_mul_of_nonneg_left (ih _) z₀)
    split
    · exact ih _
    · simp

theorem safe_share {z : ℝ} (u : 3≤z) (n : ℕ) :
    (1+z)^n/5 ≤ ∑ w ∈ safe 0 n, z ^ ones w := by
  have e := keep_lower u 0 n
  norm_num [chance,kept] at e
  linarith

end CollatzAnalysis.Powers
