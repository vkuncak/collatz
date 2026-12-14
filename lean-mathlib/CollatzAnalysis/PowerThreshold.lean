import CollatzAnalysis.ColumnPowers

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# A threshold in the height exponent

As the exponent $s$ increases, the odds $3^s$ pass through
$1/(\kappa-1)$. Below that exponent, winning heights carry an
exponentially small fraction of the full sum. Exactly there,
the fraction decays like $c/\sqrt n$. Above it, the fraction
tends to a positive number.
-/

def criticalPower := log (1/(kappa-1))/log 3

variable {s : ℝ}

theorem criticalPower_pos : 0<criticalPower := by
  have a := kappa_strict
  exact div_pos (log_pos ((one_lt_div (by linarith : 0<kappa-1)).mpr (by linarith)))
    (log_pos (by norm_num))

theorem powerOdds_cut : powerOdds criticalPower=1/(kappa-1) := by
  have l : 0<log 3 := log_pos (by norm_num)
  rw [powerOdds,criticalPower,rpow_def_of_pos (by norm_num),mul_div_cancel₀ _ l.ne',exp_log]
  exact one_div_pos.mpr (by linarith [kappa_strict.1])

theorem power_drift (s : ℝ) :
    drift (powerOdds s) = (powerOdds s-powerOdds criticalPower)*(kappa-1)/(1+powerOdds s) := by
  have a : 0<kappa-1 := by linarith [kappa_strict.1]
  rw [drift_eq (odds_positive s),powerOdds_cut,sub_mul,div_mul_cancel₀ _ a.ne']

theorem zero_power_drift : drift (powerOdds criticalPower)=0 := by
  rw [power_drift,sub_self,zero_mul,zero_div]

theorem below_power_drift (h : s<criticalPower) : drift (powerOdds s)<0 := by
  have a := odds_positive s
  have b : powerOdds s<powerOdds criticalPower :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  rw [power_drift]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr b) (by linarith [kappa_strict.1])) (by positivity)

theorem above_power_drift (h : criticalPower<s) : 0<drift (powerOdds s) := by
  have a := odds_positive s
  have b : powerOdds criticalPower<powerOdds s :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  rw [power_drift]
  exact div_pos (mul_pos (sub_pos.mpr b) (by linarith [kappa_strict.1])) (by positivity)

theorem column_upper (hs : 0<s) (n : ℕ) :
    wonColumn s n / powerScale s n ≤ wins (powerOdds s) n := by
  rw [won_normalized,observed,wins,mass_mean (odds_positive s)]
  apply Law.mono
  intro w _
  exact mul_le_of_le_one_right (by rw [flag];split <;> norm_num)
    (rpow_le_one (endpoint_mem w).1 (endpoint_mem w).2.le hs.le)

theorem subcritical_column (hs : 0<s) (h : s<criticalPower) :
    ∃ b : ℝ, 0<b ∧ b<1 ∧
      ∀ᶠ n : ℕ in atTop, columnShare s n ≤ 2*(1+s)*b^n := by
  obtain ⟨b,p,t,g⟩ := negative_drift (odds_positive s) (below_power_drift h)
  refine ⟨b,p,t,?_⟩
  have a : (1:ℝ)/(2*(1+s)) < 1/(1+s) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  filter_upwards [(full_moment hs).eventually (lt_mem_nhds a)] with n hn
  have e := (column_upper hs n).trans (g n)
  rw [columnShare,← div_div_div_cancel_right₀ (powerScale_pos s n).ne',
    div_le_iff₀ (lt_trans (by positivity) hn)]
  have r := (div_lt_iff₀ (by positivity : 0<2*(1+s))).mp hn
  nlinarith [mul_le_mul_of_nonneg_right r.le (pow_nonneg p.le n)]

theorem threshold_column :
    Tendsto (fun n => columnShare criticalPower n*√(n:ℝ)) atTop
      (𝓝 (rootConstant (powerOdds criticalPower))) ∧
      0<rootConstant (powerOdds criticalPower) :=
  ⟨critical_column criticalPower_pos zero_power_drift,
    rootConstant_pos (odds_positive _) zero_power_drift⟩

theorem positive_column (h : criticalPower<s) :
    Tendsto (columnShare s) atTop (𝓝 (share (powerOdds s) Live)) ∧
      0<share (powerOdds s) Live :=
  ⟨column_limit (criticalPower_pos.trans h),share_pos (odds_positive s) (above_power_drift h)⟩

theorem criticalPower_lt_half : criticalPower < 1/2 := by
  have l : 19/12<kappa := by
    have u := lg_strict (x:=2^19) (y:=3^12) (by decide) (by decide)
    rw [lg_two_pow,lg_pow] at u
    push_cast at u
    unfold kappa;linarith
  have a : powerOdds criticalPower<12/7 := by
    rw [powerOdds_cut,div_lt_iff₀ (by linarith)]
    linarith
  have b : (12:ℝ)/7<powerOdds (1/2) := by
    rw [powerOdds,← Real.sqrt_eq_rpow]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  by_contra! h
  exact (a.trans b).not_ge (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) h)

theorem root_column :
    Tendsto (columnShare (1/2)) atTop (𝓝 (share (√3) Live)) ∧ 0<share (√3) Live := by
  rw [Real.sqrt_eq_rpow]
  exact positive_column criticalPower_lt_half

end

end CollatzAnalysis.Survival
