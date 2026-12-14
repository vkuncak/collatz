import CollatzAnalysis.WholeComparison

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real

/-!
# Powers above one

The normalized sum of the finite means is a sum over distances
from the end. Each fixed-distance contribution tends to the
same positive constant before discounting. The geometric sum
gives the factor between a single layer and the whole table.
-/

def scaledTotal (s : ℝ) (N n : ℕ) := Powers.total s N n/layerScale s N n
def wholeMean (s : ℝ) := firstMean s/(1-(Powers.factor s)⁻¹)

variable {s c : ℝ} {A : ℕ → ℕ}

theorem criticalPower_lt_one : criticalPower<1 :=
  criticalPower_lt_half.trans (by norm_num)

theorem discount_unit (hs : 1<s) : (Powers.factor s)⁻¹ ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨inv_pos.mpr (Powers.positive _),inv_lt_one_of_one_lt₀ (Powers.above hs)⟩

theorem whole_positive (hs : 1<s) : 0<wholeMean s :=
  div_pos (first_positive (criticalPower_lt_one.trans hs)) (sub_pos.mpr (discount_unit hs).2)

theorem series_above (hs : 1<s) :
    Tendsto (fun n => seriesSum s n/Powers.factor s^n) atTop (𝓝 (wholeMean s)) := by
  have p := zero_lt_one.trans hs
  have f (j : ℕ) : Tendsto (fun n => finiteMean s (n-j)) atTop (𝓝 (firstMean s)) :=
    (finite_tendsto p).comp (tendsto_sub_atTop_nat j)
  have b : ∀ᶠ n : ℕ in atTop, ∀ j≤n, |finiteMean s (n-j)|≤1*(1:ℝ)^j := by
    filter_upwards with n j _
    obtain ⟨l,u⟩ := finite_mem p (n-j)
    simpa [abs_of_nonneg l] using u
  have e := weighted_backward (Powers.positive s) zero_le_one (Powers.above hs)
    (a:=fun _ i => finiteMean s i) (g:=fun _ => firstMean s) f b
  have q := discount_unit hs
  have t := (hasSum_geometric_of_lt_one q.1.le q.2).mul_left (firstMean s)
  simpa only [seriesSum,wholeMean,div_eq_mul_inv,← inv_pow,t.tsum_eq] using e

theorem total_above (hs : 1<s) (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) :
    Tendsto (fun n => scaledTotal s (A n) n) atTop (𝓝 (wholeMean s)) := by
  have e := (table_comparison (zero_lt_one.trans hs) hc h).add (series_above hs)
  simp only [sub_div,sub_add_cancel,zero_add] at e
  simpa only [scaledTotal,layerScale_eq,div_mul_eq_div_div] using e

theorem last_fraction (hs : 1<s) (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) :
    Tendsto (fun n => discovery s (A n) n/Powers.total s (A n) n)
      atTop (𝓝 (1-(Powers.factor s)⁻¹)) := by
  have e := (discovery_limit (zero_lt_one.trans hs) hc h).div
    (total_above hs hc h) (whole_positive hs).ne'
  have p := first_positive (criticalPower_lt_one.trans hs)
  rw [wholeMean,div_div_eq_mul_div,mul_div_cancel_left₀ _ p.ne'] at e
  apply e.congr'
  filter_upwards [h] with n l
  have t := layerScale_pos s (start_positive (hc.trans_le l)) n
  exact div_div_div_cancel_right₀ t.ne' _ _

theorem past_total (hs : 1<s) (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) (j : ℕ) :
    Tendsto (fun n => scaledTotal s (A n) (n-j)) atTop (𝓝 (wholeMean s)) := by
  have u : ∀ᶠ m in atTop, c≤spanPeriods (A (m+j)) m := by
    filter_upwards [tendsto_add_atTop_nat j h] with m f
    exact f.trans (by
      rw [spanPeriods,spanPeriods]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m j)))
  have d := total_above hs hc (A:=fun m => A (m+j)) u
  apply (d.comp (tendsto_sub_atTop_nat j)).congr'
  filter_upwards [eventually_ge_atTop j] with n q
  simp only [Function.comp_apply,Nat.sub_add_cancel q]

theorem through_fraction (hs : 1<s) (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) (j : ℕ) :
    Tendsto (fun n => Powers.total s (A n) (n-j)/Powers.total s (A n) n)
      atTop (𝓝 ((Powers.factor s)⁻¹^j)) := by
  have z := whole_positive hs
  have e := ((past_total hs hc h j).div (total_above hs hc h) z.ne').div_const
    (Powers.factor s^j)
  rw [div_self z.ne',one_div] at e
  rw [inv_pow]
  apply e.congr'
  filter_upwards [h,eventually_ge_atTop j] with n l a
  have p := Powers.positive s
  have u : 0<Powers.scale s (A n) := by
    have := start_positive (hc.trans_le l)
    unfold Powers.scale
    positivity
  simp only [Pi.div_apply,scaledTotal,layerScale_eq]
  rw [show Powers.factor s^n=Powers.factor s^(n-j)*Powers.factor s^j by
    rw [← pow_add,Nat.sub_add_cancel a]]
  by_cases b : Powers.total s (A n) n=0
  · simp [b]
  field_simp

theorem last_fifth (hc : 0<c) (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) :
    Tendsto (fun n => discovery 2 (A n) n/Powers.total 2 (A n) n)
      atTop (𝓝 (1/5)) := by
  convert last_fraction (show (1:ℝ)<2 by norm_num) hc h using 2
  norm_num [Powers.square_factor]

end

end CollatzAnalysis.Survival
