import CollatzAnalysis.ProfileIdentity
import CollatzAnalysis.ConcaveLaw
import CollatzAnalysis.PositiveTail

namespace CollatzAnalysis.Survival

open Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Visits

/-!
# The slope of the first power sum

At exponent one the factor is one, so the increments of the
squared inverse profile are exactly the decreasing finite means.
This identifies the discovery constant with the product of the
growth speed and the infinite-profile tail coefficient.
-/

theorem factor_one : Powers.factor 1=1 := by
  norm_num [Powers.factor]

theorem profile_one (n : ℕ) : profileMoment 1 n=weight n := by
  simp only [profileMoment,weight,square,average,← sum_div]
  norm_num
  ring

theorem weight_series (n : ℕ) : weight n=∑ i ∈ range (n+1), finiteMean 1 i := by
  rw [← profile_one,profile_series zero_lt_one]
  simp [seriesSum,factor_one]

theorem added_mean (n : ℕ) : added n=finiteMean 1 (n+1) := by
  rw [added,delta,weight_series,weight_series,sum_range_succ,add_sub_cancel_left]

theorem first_slope {K : ℝ} (l : Tendsto (fun u => u*E u) atTop (𝓝 K)) :
    firstMean 1=Visits.speed*K := by
  apply tendsto_nhds_unique _ (added_limit l)
  simp only [funext added_mean]
  exact (finite_tendsto zero_lt_one).comp (tendsto_add_atTop_nat 1)

theorem tail_by_discovery :
    Tendsto (fun u => u*E u) atTop (𝓝 (firstMean 1/Visits.speed)) := by
  obtain ⟨K,_,_,h,_⟩ := Tilt.positive_tails
  rwa [first_slope h,mul_div_cancel_left₀ _ Visits.speed_pos.ne']

theorem weight_start : weight 0=1/2 := by
  rw [weight_series]
  simp [finite_start _ zero_lt_one]
  norm_num

theorem weight_next : weight 1=17/24 := by
  rw [weight,square,average]
  norm_num [sum_range_succ,U,Collatz.FirstRows.profile]

theorem finite_one_one : finiteMean 1 1=5/24 := by
  rw [← added_mean 0,added,delta,zero_add,weight_start,weight_next]
  norm_num

end

end CollatzAnalysis.Survival
