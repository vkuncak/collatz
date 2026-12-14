import CollatzAnalysis.CenterValues
import CollatzAnalysis.InteriorPrice
import CollatzAnalysis.FactorialRatio

/-!
# Evaluate the constant with Stirling's formula

The previous limits hold with the constant supplied by
the elementary recurrence for a central binomial mass.
Here we evaluate it. The only factorial estimate used is
Mathlib's proved Stirling limit. No central limit theorem
is needed for the mean or the optimal prediction cost.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Stirling

theorem peak_value : Tendsto Near.peak atTop (𝓝 (√(2/(3*π)))) := by
  obtain ⟨L,h,m⟩ := Near.peak_tends
  have r := (tendsto_stirlingSeq_sqrt_pi.comp four_top).pow 2
  have g : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by dsimp;omega) tendsto_id
  have s := ((tendsto_stirlingSeq_sqrt_pi.comp g).pow 2).mul
    (tendsto_stirlingSeq_sqrt_pi.pow 2)
  have p := pi_pos
  have d := r.div s (by positivity)
  have b := ((m.pow 2).mul time_fraction).const_mul (3/2)
  have j : π/(π*π)=3/2*(L^2*1) := by
    rw [sq_sqrt p.le] at d
    apply tendsto_nhds_unique_of_eventuallyEq d b
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n u
    simp only [Pi.div_apply,Function.comp_apply,stirling_identity u,Near.peak,Visits.mass]
    have := width_pos n
    field_simp
  have l : L=√(2/(3*π)) := by
    symm
    rw [sqrt_eq_iff_eq_sq (by positivity) h.le]
    field_simp at j ⊢
    linarith
  rwa [← l]

theorem scale_value : 2*scaleAt (√(2/(3*π))) = √(2*spread/π) := by
  have p := pi_pos
  have z := spread_pos
  have q := log_pos (by norm_num : (1:ℝ)<3)
  symm
  rw [scaleAt,sqrt_eq_iff_eq_sq (by positivity) (by positivity),mul_pow,mul_pow,
    sq_sqrt (by positivity),spread]
  ring

variable {N k : ℕ → ℕ} {a : ℝ}

theorem Fits.center_height (p : Fits N) :
    Tendsto (fun t => heightUnits (N t) t / width t)
      atTop (𝓝 (√(2*spread/π))) := by
  rw [← scale_value]
  exact p.center_mean peak_value

theorem early_height :
    Tendsto (fun n => groupMean n (over 1 n (4*n))/width n)
      atTop (𝓝 (2*√(2*spread/π))) := by
  rw [← scale_value,scaleAt,show 2*(2*(3*log 3/8*√(2/(3*π)))) =
    3*log 3/2*√(2/(3*π)) by ring]
  exact early_factor peak_value

theorem Fits.prediction (p : Fits N)
    (r : Tendsto (fun t : ℕ => (k t:ℝ)/t) atTop (𝓝 a)) (v : 0<a) (u : a<1) :
    Tendsto (fun t => width t * distance (N t) t (k t)/heightSum (N t) t) atTop
        (𝓝 (√(2*a*spread/π)/speed)) ∧
    Tendsto (fun t => width t * leastBill (N t) t (k t)/heightSum (N t) t) atTop
        (𝓝 (√(2*a*spread/π)/speed)) := by
  have s := spread_pos
  have w := pi_pos
  have h := p.interior peak_value r v u
  rw [scale_value,← sqrt_mul (by positivity),
    show 2*spread/π*a=2*a*spread/π by ring] at h
  exact h

end CollatzAnalysis.Table
