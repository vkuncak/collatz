module

public import CollatzAnalysis.Reals
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# One bit and a power

Strict concavity or strict convexity compares the mean of
the two powers with the power of their mean, which is one.
-/

@[expose] public section

namespace CollatzAnalysis.Powers

/-- The expected p-th power of the slope in a single unbiased bit. -/
noncomputable def factor (p : ℝ) := (1+(3:ℝ)^p)/(2*2^p)

theorem positive (p : ℝ) : 0 < factor p := by unfold factor; positivity

theorem below {p : ℝ} (a : 0<p) (b : p<1) : factor p < 1 := by
  have e := (Real.strictConcaveOn_rpow a b).2
    (show (1:ℝ)∈Set.Ici 0 by norm_num)
    (show (3:ℝ)∈Set.Ici 0 by norm_num) (by norm_num)
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,Real.one_rpow,show (1/2:ℝ)*1+1/2*3=2 by norm_num] at e
  rw [factor,div_lt_iff₀ (by positivity)]
  linarith

theorem above {p : ℝ} (a : 1<p) : 1 < factor p := by
  have e := (strictConvexOn_rpow a).2
    (show (1:ℝ)∈Set.Ici 0 by norm_num)
    (show (3:ℝ)∈Set.Ici 0 by norm_num) (by norm_num)
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,Real.one_rpow,show (1/2:ℝ)*1+1/2*3=2 by norm_num] at e
  rw [factor,lt_div_iff₀ (by positivity)]
  linarith

theorem square_factor : factor 2 = 5/4 := by norm_num [factor,Real.rpow_two]

end CollatzAnalysis.Powers
