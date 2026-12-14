import CollatzAnalysis.CutError
import CollatzAnalysis.PowerThreshold

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# The error after rescaling by a layer of discoveries

Let $R=N/2^n$ be the number of binary periods, including
fractions. Measure the sum of powers in units
$R^{s+1}(1+3^s)^n$. The relative cost of the strip is
bounded by its number of visits times $p^n/R$, where
$p$ is the probability of a rise at odds $3^s$.
-/

def spanPeriods (N n : ℕ) : ℝ := (N:ℝ)/2^n

def layerScale (s : ℝ) (N n : ℕ) :=
  spanPeriods N n*(spanPeriods N n)^s*powerScale s n

variable {N n : ℕ} {s c : ℝ}

theorem periods_pos (a : 0<N) (n : ℕ) : 0<spanPeriods N n := by
  unfold spanPeriods;positivity

theorem periods_factor (N n : ℕ) : spanPeriods N n*2^n=N := by
  rw [spanPeriods,div_mul_cancel₀ _ (by positivity)]

theorem layerScale_pos (s : ℝ) (a : 0<N) (n : ℕ) : 0<layerScale s N n := by
  have := periods_pos a n
  have := powerScale_pos s n
  unfold layerScale;positivity

theorem layerScale_eq (s : ℝ) (N n : ℕ) :
    layerScale s N n=Powers.scale s N * Powers.factor s^n := by
  rw [layerScale,spanPeriods,Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity : (0:ℝ)≤2),mul_comm (n:ℝ),Real.rpow_mul_natCast (by positivity),
    powerScale,powerOdds,Powers.scale,Powers.factor,div_pow,mul_pow]
  ring

theorem relative_error (s : ℝ) (a : 0<N) (n : ℕ) :
    edgeBound s N n/layerScale s N n =
      (((n/3)*(n+1):ℕ):ℝ)*riseChance (powerOdds s)^n/spanPeriods N n := by
  have q := periods_pos a n
  have e : (N:ℝ)*(3/2:ℝ)^n=spanPeriods N n*3^n := by
    rw [spanPeriods,div_pow,div_mul_eq_mul_div,mul_div_assoc]
  have k := odds_positive s
  rw [edgeBound,e,Real.mul_rpow q.le (by positivity),
    ← Real.rpow_natCast_mul (by positivity : (0:ℝ)≤3),mul_comm (n:ℝ),Real.rpow_mul_natCast (by positivity),
    layerScale,powerScale,riseChance,div_pow]
  change _*((spanPeriods N n)^s*powerOdds s^n)/_ = _
  field_simp

theorem scaled_strip (s : ℝ) {A : ℕ → ℕ} (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) :
    Tendsto (fun n => edgeBound s (A n) n/layerScale s (A n) n) atTop (𝓝 0) := by
  let p := riseChance (powerOdds s)
  have a := odds_positive s
  have b : 0≤p := by unfold p riseChance;positivity
  have l : p<1 := by unfold p riseChance;rw [div_lt_one (by positivity)];linarith
  have u := tendsto_pow_const_mul_const_pow_of_lt_one 2 b l
  have v := tendsto_pow_const_mul_const_pow_of_lt_one 1 b l
  have r := (u.add v).div_const c
  simp only [zero_add,zero_div,pow_one] at r
  refine squeeze_zero' ?_ ?_ r
  · filter_upwards [h] with n m
    have q : 0<A n := Nat.pos_of_ne_zero (by intro e;simp [spanPeriods,e] at m;linarith)
    rw [relative_error s q]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg b _)) (hc.le.trans m)
  filter_upwards [h] with n m
  have q : 0<A n := Nat.pos_of_ne_zero (by intro e;simp [spanPeriods,e] at m;linarith)
  rw [relative_error s q]
  rw [← add_mul]
  apply div_le_div₀ (by positivity) _ hc m
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show n/3*(n+1)≤n^2+n by nlinarith [Nat.div_le_self n 3])) (pow_nonneg b _)

end

end CollatzAnalysis.Survival
