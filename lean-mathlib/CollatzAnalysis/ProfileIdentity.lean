import CollatzAnalysis.PowerPrimitive
import CollatzAnalysis.GrowingTotal
import Collatz.PowerLimit

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Visits Collatz.FirstRows

/-!
# A finite identity from two limits at fixed depth

The same distinct heights can be counted along the time axis,
by first appearance, or along the height axis, by inverse residue.
Letting the number of starts go to infinity with the depth fixed
removes discretization in both counts. Their limits agree exactly
for every finite depth. Only after that do we let the depth grow.
-/

variable {s : ℝ}

theorem fixed_column (hs : 0<s) (i : ℕ) :
    Tendsto (fun N => normalizedLayer s N i) atTop (𝓝 (finiteMean s i)) := by
  obtain ⟨K,_,h⟩ := wide_constant hs
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (K*2^i))
  filter_upwards [eventually_gt_atTop 0] with N p
  rw [Real.dist_eq]
  simpa only [spanPeriods,div_div_eq_mul_div] using h N i p

theorem fixed_series (hs : 0<s) (n : ℕ) :
    Tendsto (fun N => Powers.total s N n/Powers.scale s N) atTop (𝓝 (seriesSum s n)) := by
  simp only [total_terms,seriesSum]
  exact tendsto_finsetSum _ fun i _ => (fixed_column hs i).const_mul _

theorem profile_series (hs : 0<s) (n : ℕ) : profileMoment s n=seriesSum s n :=
  tendsto_nhds_unique (fixed_profile hs n) (fixed_series hs n)

theorem profile_above (hs : 1<s) :
    Tendsto (fun n => profileMoment s n/Powers.factor s^n) atTop (𝓝 (wholeMean s)) := by
  simp only [profile_series (zero_lt_one.trans hs)]
  exact series_above hs

theorem scale_period (s : ℝ) (n : ℕ) :
    layerScale s (2^n) n=powerScale s n := by
  simp [layerScale,one_period_span]

theorem profile_period (hs : 0<s) (n : ℕ) :
    profileMoment s n/Powers.factor s^n =
      (∑ y ∈ range (3^n), (profile n y:ℝ)^(s+1))/((1+s)*3^n*powerScale s n) := by
  have u (y : ℕ) : (profile n y:ℝ)^(s+1)/(1+s) =
      Powers.scale s (2^n)*(U n y^(s+1)/(1+s)) := by
    convert scale_root (2^n) n y s hs using 1
    simp [U,mul_div_cancel₀ _ (show (2:ℝ)^n≠0 by positivity)]
  rw [div_mul_eq_div_div,div_mul_eq_div_div,sum_div]
  simp only [u,← mul_sum,profileMoment,average,← scale_period,layerScale_eq]
  have p : 0<Powers.scale s (2^n) := by unfold Powers.scale; positivity
  have q := Powers.positive s
  field_simp

theorem votes_power (k N n : ℕ) :
    Powers.total (k:ℝ) N n=(votes N n k:ℝ) := by
  rw [votes,← List.sum_toFinset _ (unique_seen ..)]
  simp only [Powers.total,Powers.mass,destinations,Real.rpow_natCast,Nat.cast_sum,Nat.cast_pow]

theorem square_total :
    Tendsto (fun n : ℕ => (votes (2^n) n 2:ℝ)/10^n) atTop (𝓝 (wholeMean 2)) := by
  have e := total_above (show (1:ℝ)<2 by norm_num) zero_lt_one
    (A:=fun n => 2^n) (Eventually.of_forall (fun n => (one_period_span n).ge))
  have h (n : ℕ) : Powers.total 2 (2^n) n=(votes (2^n) n 2:ℝ) := by
    simpa using votes_power 2 (2^n) n
  norm_num [scaledTotal,scale_period,powerScale,powerOdds,h] at e
  exact e

theorem cube_profile :
    Tendsto (fun n : ℕ => (profileCubes n:ℝ)/(3*3^n*10^n)) atTop (𝓝 (wholeMean 2)) := by
  have e := profile_above (show (1:ℝ)<2 by norm_num)
  apply e.congr
  intro n
  rw [profile_period (by norm_num),profileCubes,← List.sum_toFinset _ List.nodup_range]
  norm_num [powerScale,powerOdds,List.toFinset_range]

end

end CollatzAnalysis.Survival
