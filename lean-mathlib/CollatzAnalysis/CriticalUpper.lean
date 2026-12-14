import CollatzAnalysis.PositiveReserve

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# An elementary upper bound in the critical window

Keeping the quadratic term from just the fall in the
one-step exponential average suffices. At zero drift
take the exponential parameter to be $1/\sqrt{n}$.
The $n$-th power then stays a fixed distance above one.
The potential estimate from `CriticalDrift` finishes the proof.
-/

variable {z r : ℝ}

theorem tilt_quadratic (hz : 0<z) (hr : 0≤r) :
    r^2/4-r*(z*(kappa-1)-1) ≤ (tilt z r-1)*(1+z) := by
  have e : (r/2+1)^2 ≤ exp r := by
    calc
      _ ≤ exp (r/2)^2 := by gcongr; exact add_one_le_exp _
      _ = exp r := by rw [pow_two,← exp_add,add_halves]
  rw [tilt,sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-r*(kappa-1))) hz.le]

theorem tilted_bound (hz : 0<z) (hr : 0<r) {n : ℕ} {b : ℝ}
    (hb : 0<b) (a : 1≤tilt z r) (t : 1≤b*(n:ℝ)*(tilt z r-1)) :
    wins z n ≤ (1+b)*r := by
  have e : (n:ℝ)*(tilt z r-1)+1 ≤ tilt z r^n := by
    simpa [add_comm] using one_add_mul_le_pow (show -2≤tilt z r-1 by linarith) n
  have u : 1≤b*(tilt z r^n-1) := by nlinarith
  have f : 0<tilt z r^n-1 := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one u) hb.le
  apply le_of_mul_le_mul_left _ f
  apply (endpoint_upper hz hr a n).trans
  calc
    _ ≤ tilt z r^n*r := mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp (-r)]) (pow_nonneg (tilt_pos hz _).le _)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right u hr.le]

def ceilingFactor (z : ℝ) := 1+4*(1+z)

theorem critical_upper (hz : 0<z) (d : drift z=0) {n : ℕ} (hn : 0<n) :
    wins z n * √(n:ℝ) ≤ ceilingFactor z := by
  let r := 1/√(n:ℝ)
  have hr : 0<r := by unfold r;positivity
  have t : 1 ≤ 4*(1+z)*(n:ℝ)*(tilt z r-1) := by
    rw [drift_eq hz,div_eq_zero_iff] at d
    have e := tilt_quadratic hz hr.le
    rw [d.resolve_right (by positivity),mul_zero,sub_zero] at e
    have f : (n:ℝ)*r^2=1 := by
      rw [show r=1/√(n:ℝ) by rfl,div_pow,sq_sqrt (by positivity)]
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)]
  rw [← le_div_iff₀ (by positivity),div_eq_mul_one_div]
  exact tilted_bound hz hr (by positivity : 0<4*(1+z)) (tilt_critical hz d hr).le t

end

end CollatzAnalysis.Survival
