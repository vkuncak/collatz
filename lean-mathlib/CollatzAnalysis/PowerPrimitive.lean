import CollatzAnalysis.WholeComparison

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Visits

/-!
# Fixed-depth sums of powers from the inverse profile

The general finite table estimate needs only a primitive whose
increments lie between two rectangles. Integrate the positive
real power to get both bounds. At fixed depth the error after
normalization by the size of the initial interval is $O(1/N)$.
-/

variable {s : ℝ} {N : ℕ}

theorem power_test (hs : 0<s) :
    Table.Test (fun x : ℝ => x^s) (fun x => x^(s+1)/(1+s)) := by
  have p (x y : ℝ) (a : 0≤x) (l : x≤y) :
      (y-x)*x^s≤y^(s+1)/(1+s)-x^(s+1)/(1+s) ∧
      y^(s+1)/(1+s)-x^(s+1)/(1+s)≤(y-x)*y^s := by
    have c := continuous_rpow_const hs.le
    have h := c.intervalIntegrable (μ:=MeasureTheory.volume) x y
    have e : (∫ t : ℝ in x..y, t^s)=y^(s+1)/(1+s)-x^(s+1)/(1+s) := by
      rw [integral_rpow (Or.inl (by linarith)),sub_div,add_comm s (1:ℝ)]
    rw [← e]
    constructor
    · have r := intervalIntegral.integral_mono_on l
        (intervalIntegrable_const (c:=x^s)) h
        (fun t q => rpow_le_rpow a q.1 hs.le)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using r
    have r := intervalIntegral.integral_mono_on l h
      (intervalIntegrable_const (c:=y^s))
      (fun t q => rpow_le_rpow (a.trans q.1) q.2 hs.le)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using r
  exact ⟨by simp [Real.zero_rpow (by positivity : s+1≠0)],
    fun {_} h => rpow_nonneg h _,fun {_ _} a l => rpow_le_rpow a l hs.le,
    fun {_ _} a l => (p _ _ a l).1,fun {_ _} a l => (p _ _ a l).2⟩

def profileMoment (s : ℝ) (n : ℕ) := average n fun y => U n y^(s+1)/(1+s)

theorem scale_root (N n y : ℕ) (s : ℝ) (hs : 0<s) :
    ((N:ℝ)*U n y)^(s+1)/(1+s) = Powers.scale s N*(U n y^(s+1)/(1+s)) := by
  rw [Real.mul_rpow (by positivity) (zero_le_one.trans (one_le_U n y)),
    Real.rpow_add_one' (Nat.cast_nonneg _) (by positivity),Powers.scale]
  ring

theorem line_nonneg (N : ℕ) (w : Word) : 0≤lineEnd N w :=
  (lineEnd_data N w).1.trans (lineEnd_data N w).2.1

theorem line_scale (p : 0<N) (w : Word) :
    lineEnd N w≤N*lineEnd 1 w := by
  have q : (1:ℝ)≤N := by exact_mod_cast p
  simp only [lineEnd,Nat.cast_one,one_mul,mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left (shift_small w).1 q)

theorem profile_estimate (hs : 0<s) (p : 0<N) (n : ℕ) :
    |Powers.total s N n/Powers.scale s N-profileMoment s n| ≤
      (5 * ∑ w ∈ upto n, (lineEnd 1 w)^s)/(N:ℝ) := by
  have h := (power_test hs).table N n
  simp only [scale_root N n _ s hs,average_scale] at h
  have k : 0<Powers.scale s N := by unfold Powers.scale; positivity
  rw [div_sub' k.ne',abs_div,abs_of_pos k,div_le_iff₀ k]
  refine h.trans ?_
  rw [Powers.scale,← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_assoc,
    mul_comm _ ((N:ℝ)^s)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  rw [← Real.mul_rpow (by positivity) (line_nonneg _ _)]
  exact Real.rpow_le_rpow (line_nonneg ..) (line_scale p w) hs.le

theorem fixed_profile (hs : 0<s) (n : ℕ) :
    Tendsto (fun N => Powers.total s N n/Powers.scale s N) atTop (𝓝 (profileMoment s n)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop
      (5 * ∑ w ∈ upto n, (lineEnd 1 w)^s))
  filter_upwards [eventually_gt_atTop 0] with N p
  rw [Real.dist_eq]
  exact profile_estimate hs p n

end

end CollatzAnalysis.Survival
