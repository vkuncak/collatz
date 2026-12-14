module

public import CollatzAnalysis.Gelfond.Main

/-!
# The large-period logarithm estimate for the landing count

Let `P` count shortcut steps and `O` the odd inputs in one lap.
The near equality of `2^P` and `3^O` is measured by the difference
of their natural logarithms (`Gelfond.Lam`).

For `P ≥ 2 · 10^100` and `P < 2O`, Lee Marshall's Gelfond estimate
applies with `K = O`. Its exponentially small lower bound suffices
because with few visits the minimum `m` would have to grow much
faster. The assumptions of `period_lt` are exactly the two coarse
estimates needed here. The derivation of those estimates from a
cycle with at most 95 visits is separate.
-/

@[expose] public section

namespace CollatzAnalysis.LandingLog

open Real Gelfond

/-- The precise lower bound used in the written calculation, in base two. -/
theorem large_gap {P O : ℕ} (huge : 2 * 10 ^ 100 ≤ P)
    (many : P < 2 * O) (subset : O ≤ P) :
    (2 : ℝ) ^ (-((P : ℝ) / 2 ^ 79)) < |Lam P O| := by
  have e := effMeasure100 P O (by omega)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply lt_of_le_of_lt _ e
  apply Real.exp_le_exp.mpr
  have op : (O : ℝ) ≤ P := by exact_mod_cast subset
  have k : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have low := mul_le_mul_of_nonneg_right k (Nat.cast_nonneg P)
  linarith

/-- An upper bound on the logarithm of the least section value
follows from the reciprocal-sum estimate and the logarithm gap. -/
theorem minimum_height {P O : ℕ} {m : ℝ} (huge : 2 * 10 ^ 100 ≤ P)
    (many : P < 2 * O) (subset : O ≤ P) (pos : 0 < m)
    (small : |Lam P O| ≤ 333 / m) :
    Real.log (m + 1) / Real.log 2 < 10 + (P : ℝ) / 2 ^ 79 := by
  have gap := large_gap huge many subset
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_neg, Real.exp_neg, inv_eq_one_div] at gap
  have lp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let u := Real.log 2 * ((P : ℝ) / 2 ^ 79)
  have le : m < 333 * Real.exp u := by
    have t := (div_lt_div_iff₀ (Real.exp_pos u) pos).mp (gap.trans_le small)
    simpa only [one_mul] using t
  have high : 1 ≤ Real.exp u := Real.one_le_exp (by unfold u; positivity)
  have upper : m+1 < 2^10 * Real.exp u := by linarith
  have logBound := Real.log_lt_log (by positivity) upper
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at logBound
  rw [div_lt_iff₀ lp]
  push_cast at logBound
  unfold u at logBound
  linarith

/-- Simultaneous slow growth of the period and small correction
per section suffice to reduce the remaining calculation to a finite
range. No hypothesis on logarithms remains. -/
theorem period_lt {P O : ℕ} {m : ℝ} (many : P < 2 * O)
    (subset : O ≤ P) (pos : 0 < m) (small : |Lam P O| ≤ 333 / m)
    (growth : (P : ℝ) ≤ 2 ^ 68 * (Real.log (m + 1) / Real.log 2 + 2)) :
    P < 2 * 10 ^ 100 := by
  by_contra! huge
  have h := minimum_height huge many subset pos small
  have big : (2 : ℝ) * 10 ^ 100 ≤ P := by exact_mod_cast huge
  linarith

end CollatzAnalysis.LandingLog
