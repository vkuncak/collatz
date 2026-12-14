import CollatzAnalysis.RootDensity

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# The exact survival law

The square root estimate now has an exact coefficient.
The limiting first moment depends on the rule for rejecting
a word. After conditioning on survival, that dependence
cancels out of the mean score on the square root scale.
-/

def rootConstant (z : ℝ) := reserve z / √(π*(kappa-1)/2)

def totalScore (z : ℝ) (n : ℕ) := ∑ w ∈ pool Live n, wt z w * score w

variable {z : ℝ}

theorem variance_factor : 0<√(π*(kappa-1)/2) :=
  sqrt_pos.mpr (div_pos (mul_pos pi_pos (by linarith [kappa_strict.1])) (by norm_num))

theorem rootConstant_pos (hz : 0<z) (d : drift z=0) : 0<rootConstant z :=
  div_pos (reserve_pos hz d) variance_factor

theorem amplitude_to_constant (z : ℝ) : amplitude z/√π=rootConstant z := by
  rw [amplitude,rootConstant,← div_mul_eq_div_div,show π*(kappa-1)/2=(kappa-1)/2*π by ring,
    sqrt_mul (by linarith [kappa_strict.1])]

theorem critical_exact (hz : 0<z) (d : drift z=0) :
    Tendsto (fun n => wins z n*√(n:ℝ)) atTop (𝓝 (rootConstant z)) := by
  rw [← amplitude_to_constant]
  exact root_tauberian (fun i => ⟨mass_nonneg hz Live i,mass_le_one hz Live i⟩)
    (wins_le hz) (critical_series hz d) (div_nonneg (reserve_pos hz d).le (sqrt_nonneg _))

theorem critical_cumulative (hz : 0<z) (d : drift z=0) :
    Tendsto (fun n => partialSum (wins z) n/√(n:ℝ)) atTop (𝓝 (rootConstant z*2)) := by
  rw [← amplitude_to_constant]
  exact root_partial (fun i => ⟨mass_nonneg hz Live i,mass_le_one hz Live i⟩)
    (critical_series hz d) (div_nonneg (reserve_pos hz d).le (sqrt_nonneg _))

theorem totalScore_eq (z : ℝ) (n : ℕ) : totalScore z n=capital z n-wins z n := by
  rw [totalScore,capital,assets,wins,mass,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  ring

theorem score_limit (hz : 0<z) (d : drift z=0) :
    Tendsto (totalScore z) atTop (𝓝 (reserve z)) := by
  have a := (capital_limit hz d).sub (critical_vanish hz d)
  rw [sub_zero] at a
  exact a.congr fun n => (totalScore_eq z n).symm

theorem mean_score (hz : 0<z) (d : drift z=0) :
    Tendsto (fun n => (totalScore z n / wins z n)/√(n:ℝ))
      atTop (𝓝 (√(π*(kappa-1)/2))) := by
  have h := (score_limit hz d).div (critical_exact hz d) (rootConstant_pos hz d).ne'
  rw [rootConstant,div_div_cancel₀ (reserve_pos hz d).ne'] at h
  simp_rw [← div_mul_eq_div_div]
  exact h

end

end CollatzAnalysis.Survival
