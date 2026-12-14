/-
Adapted from Justin Alick's logarithm series and Lee Marshall's 215-digit enclosure.
https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/LogTwoThreeBounds.lean
https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/LogTwoThreeBounds215.lean
Apache License 2.0. See LICENSE, NOTICE and README.md in this directory.
Local changes for Lean 4.37.0-rc1: combined selected parts, changed namespace
and imports, omitted lower precision specializations and unrelated material.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Bounding the ratio of the two logarithms

For the finite range of exponents use the Taylor series for `-log(1-x)`
at `x = 1/2` and `x = 1/3`. The two finite rational sums with 730 and
460 terms have explicit error bounds. The two indicated comparisons are
checked by the kernel to give the ratio with error below `10⁻²¹⁵`.
-/

@[expose] public section

set_option autoImplicit false
set_option exponentiation.threshold 800

namespace CollatzAnalysis.Enclosure

open Finset

/-- `logSum x n = ∑_{i<n} x^(i+1)/(i+1)`, as a computable rational so that the kernel can
evaluate it. -/
def logSum (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => logSum x n + x ^ (n + 1) / (n + 1)

theorem logSum_eq (x : ℚ) (n : ℕ) :
    logSum x n = ∑ i ∈ range n, x ^ (i + 1) / ((i : ℚ) + 1) := by
  induction n with
  | zero => simp [logSum]
  | succ n ih => simp only [logSum, sum_range_succ, ih]

theorem logSum_cast (x : ℚ) (n : ℕ) :
    ((logSum x n : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
  rw [logSum_eq]
  norm_cast

/-- `|log 2 − logSum (1/2) n| ≤ 2⁻ⁿ`, from Mathlib's tail bound with `x = 1/2`. -/
theorem abs_log_two_sub_logSum (n : ℕ) :
    |Real.log 2 - ((logSum (1 / 2) n : ℚ) : ℝ)| ≤ 1 / 2 ^ n := by
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hx : |(1 / 2 : ℝ)| < 1 := by rw [abs_of_pos hpos]; norm_num
  have z := Real.abs_log_sub_add_sum_range_le hx n
  have hS : ((logSum (1 / 2) n : ℚ) : ℝ) =
      ∑ i ∈ range n, (1 / 2 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
    rw [logSum_cast]
    norm_num
  have h1 : Real.log (1 - 1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have h2 : |(1 / 2 : ℝ)| ^ (n + 1) / (1 - |(1 / 2 : ℝ)|) = 1 / 2 ^ n := by
    rw [abs_of_pos hpos, one_div_pow, div_div]
    congr 1
    ring
  rw [h1, h2] at z
  rw [hS]
  set S : ℝ := ∑ i ∈ range n, (1 / 2 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) with hSdef
  have e : Real.log 2 - S = -(S + -Real.log 2) := by ring
  rw [e, abs_neg]
  exact z

/-- `|log 3 − log 2 − logSum (1/3) n| ≤ 1/(2 · 3ⁿ)`, from Mathlib's tail bound with `x = 1/3`. -/
theorem abs_log_three_sub_two_sub_logSum (n : ℕ) :
    |Real.log 3 - Real.log 2 - ((logSum (1 / 3) n : ℚ) : ℝ)| ≤ 1 / (2 * 3 ^ n) := by
  have hpos : (0 : ℝ) < 1 / 3 := by norm_num
  have hx : |(1 / 3 : ℝ)| < 1 := by rw [abs_of_pos hpos]; norm_num
  have z := Real.abs_log_sub_add_sum_range_le hx n
  have hS : ((logSum (1 / 3) n : ℚ) : ℝ) =
      ∑ i ∈ range n, (1 / 3 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
    rw [logSum_cast]
    norm_num
  have h1 : Real.log (1 - 1 / 3 : ℝ) = Real.log 2 - Real.log 3 := by
    rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have h2 : |(1 / 3 : ℝ)| ^ (n + 1) / (1 - |(1 / 3 : ℝ)|) = 1 / (2 * 3 ^ n) := by
    rw [abs_of_pos hpos, one_div_pow, div_div]
    congr 1
    ring
  rw [h1, h2] at z
  rw [hS]
  set S : ℝ := ∑ i ∈ range n, (1 / 3 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) with hSdef
  have e : Real.log 3 - Real.log 2 - S = -(S + (Real.log 2 - Real.log 3)) := by ring
  rw [e, abs_neg]
  exact z

def deltaLo215 : ℚ := 158496250072115618145373894394781650875981440769248106045575265454109822779435856252228047491808824209098066247505916734371755244106092482214208395062169829949365759223858523444158253630274768530697805168759955447372 / 10 ^ 215

def deltaHi215 : ℚ := 158496250072115618145373894394781650875981440769248106045575265454109822779435856252228047491808824209098066247505916734371755244106092482214208395062169829949365759223858523444158253630274768530697805168759955447373 / 10 ^ 215

theorem deltaLo215_nonneg : (0 : ℚ) ≤ deltaLo215 := by decide +kernel

theorem deltaHi215_nonneg : (0 : ℚ) ≤ deltaHi215 := by decide +kernel

theorem log_two_bounds215 :
    ((logSum (1 / 2) 730 : ℚ) : ℝ) - 1 / 2 ^ 730 ≤ Real.log 2 ∧
      Real.log 2 ≤ ((logSum (1 / 2) 730 : ℚ) : ℝ) + 1 / 2 ^ 730 := by
  have h := abs_log_two_sub_logSum 730
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem log_three_bounds215 :
    ((logSum (1 / 2) 730 : ℚ) : ℝ) + ((logSum (1 / 3) 460 : ℚ) : ℝ) - 1 / 2 ^ 730 -
        1 / (2 * 3 ^ 460) ≤ Real.log 3 ∧
      Real.log 3 ≤ ((logSum (1 / 2) 730 : ℚ) : ℝ) + ((logSum (1 / 3) 460 : ℚ) : ℝ) +
        1 / 2 ^ 730 + 1 / (2 * 3 ^ 460) := by
  have h2 := log_two_bounds215
  have h3 := abs_log_three_sub_two_sub_logSum 460
  rw [abs_le] at h3
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem deltaLo215_mul_lt :
    deltaLo215 * (logSum (1 / 2) 730 + 1 / 2 ^ 730) <
      logSum (1 / 2) 730 + logSum (1 / 3) 460 - 1 / 2 ^ 730 - 1 / (2 * 3 ^ 460) := by
  decide +kernel

theorem lt_deltaHi215_mul :
    logSum (1 / 2) 730 + logSum (1 / 3) 460 + 1 / 2 ^ 730 + 1 / (2 * 3 ^ 460) <
      deltaHi215 * (logSum (1 / 2) 730 - 1 / 2 ^ 730) := by
  decide +kernel

theorem deltaLo215_lt_logb : (deltaLo215 : ℝ) < Real.logb 2 3 := by
  rw [← Real.log_div_log]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog]
  have hu2 := log_two_bounds215.2
  have hl3 := log_three_bounds215.1
  have hkey : ((deltaLo215 * (logSum (1 / 2) 730 + 1 / 2 ^ 730) : ℚ) : ℝ) <
      ((logSum (1 / 2) 730 + logSum (1 / 3) 460 - 1 / 2 ^ 730 - 1 / (2 * 3 ^ 460) : ℚ) : ℝ) := by
    exact_mod_cast deltaLo215_mul_lt
  push_cast at hkey
  have hnn : (0 : ℝ) ≤ (deltaLo215 : ℝ) := by exact_mod_cast deltaLo215_nonneg
  have hm := mul_le_mul_of_nonneg_left hu2 hnn
  linarith

theorem logb_lt_deltaHi215 : Real.logb 2 3 < (deltaHi215 : ℝ) := by
  rw [← Real.log_div_log]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog]
  have hl2 := log_two_bounds215.1
  have hu3 := log_three_bounds215.2
  have hkey : ((logSum (1 / 2) 730 + logSum (1 / 3) 460 + 1 / 2 ^ 730 + 1 / (2 * 3 ^ 460) : ℚ) : ℝ) <
      ((deltaHi215 * (logSum (1 / 2) 730 - 1 / 2 ^ 730) : ℚ) : ℝ) := by
    exact_mod_cast lt_deltaHi215_mul
  push_cast at hkey
  have hnn : (0 : ℝ) ≤ (deltaHi215 : ℝ) := by exact_mod_cast deltaHi215_nonneg
  have hm := mul_le_mul_of_nonneg_left hl2 hnn
  linarith

/-- **The enclosure**: `deltaLo215 < log₂ 3 < deltaHi215`, width `10⁻215`. -/
theorem logb_two_three_bounds215 :
    (deltaLo215 : ℝ) < Real.logb 2 3 ∧ Real.logb 2 3 < (deltaHi215 : ℝ) :=
  ⟨deltaLo215_lt_logb, logb_lt_deltaHi215⟩

end CollatzAnalysis.Enclosure
