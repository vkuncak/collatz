import CollatzAnalysis.DistinctPeaks

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# The exponential rate of the number of distinct isolated heights

Take logarithms of the finite bounds. The error after dividing
by n is bounded by a constant over the square root of n plus
a constant over n, for every fixed radius and fixed comparison
threshold.
-/

def exponent := Real.log 10 - (9/10)*Real.log 9

def logCount (e : ℝ) (r n : ℕ) := Real.log (peaks e r n).card

def countBounds (f : ℕ → ℕ) : Prop := ∀ᶠ (n : ℕ) in atTop,
  (10:ℝ)^n / (500*9^hi n) < f n ∧ (f n:ℝ) ≤ 729*10^n / 9^lo n

theorem log_bounds {f : ℕ → ℕ} (v : countBounds f) :
    ∀ᶠ (n : ℕ) in atTop,
      (n:ℝ)*exponent - 6*Real.sqrt n * Real.log 9 - Real.log 500 ≤ Real.log (f n) ∧
      Real.log (f n) ≤ (n:ℝ)*exponent + 6*Real.sqrt n * Real.log 9 + Real.log 729 := by
  filter_upwards [v] with n hn
  have u := Real.log_le_log (by positivity) hn.1.le
  have v := Real.log_le_log ((show 0 < (10:ℝ)^n / (500*9^hi n) by positivity).trans hn.1) hn.2
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_rpow (by norm_num)] at u v
  unfold exponent
  unfold hi at u
  unfold lo at v
  constructor <;> linarith

theorem root_rate (a b c : ℝ) :
    Tendsto (fun n : ℕ => (n*a + Real.sqrt n*b + c) / n) atTop (𝓝 a) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have m := Real.tendsto_sqrt_atTop.comp t
  have f := (tendsto_const_nhds (x := a) (f := (atTop : Filter ℕ))).add
    ((tendsto_const_nhds (x := b)).div_atTop m)
  have g := f.add ((tendsto_const_nhds (x := c)).div_atTop t)
  rw [add_zero,add_zero] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have v : 0 < (n:ℝ) := by positivity
  have h := Real.sqrt_pos_of_pos v
  change a + b/Real.sqrt n + c/n = ((n:ℝ)*a + Real.sqrt n*b + c)/n
  field_simp
  nlinarith [congrArg (fun x : ℝ => x*b) (Real.sq_sqrt v.le)]

theorem rate_from_counts {f : ℕ → ℕ} (v : countBounds f) :
    Tendsto (fun n : ℕ => Real.log (f n) / n) atTop (𝓝 exponent) := by
  have l := root_rate exponent (-6*Real.log 9) (-Real.log 500)
  have u := root_rate exponent (6*Real.log 9) (Real.log 729)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [log_bounds v] with n h
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [h.1]
  filter_upwards [log_bounds v] with n h
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [h.2]

theorem peak_rate (r : ℕ) {e : ℝ} (p : 0<e) (q : e≤1) :
    Tendsto (fun n : ℕ => logCount e r n / n) atTop (𝓝 exponent) :=
  rate_from_counts (f := fun n => (peaks e r n).card) (peak_count r p q)

theorem exponent_positive : 0 < exponent := by
  have m := Real.log_pos (by norm_num : (1:ℝ)<9)
  have l := Real.log_lt_log (by norm_num : (0:ℝ)<9) (by norm_num : (9:ℝ)<10)
  unfold exponent
  linarith

theorem count_grows (r : ℕ) {e : ℝ} (p : 0<e) (q : e≤1)
    {b : ℝ} (h : b < exponent) :
    ∀ᶠ (n : ℕ) in atTop, Real.exp (b*n) < (peaks e r n).card := by
  filter_upwards [(peak_rate r p q).eventually (lt_mem_nhds h),peak_count r p q,
    eventually_gt_atTop 0] with n hn a g
  have pos := lt_trans (by positivity) a.1
  rw [← Real.exp_log pos,Real.exp_lt_exp]
  exact (lt_div_iff₀ (by positivity : (0:ℝ)<n)).mp hn

end

end CollatzAnalysis.Pairs
