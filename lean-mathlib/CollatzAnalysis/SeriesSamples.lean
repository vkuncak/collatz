import CollatzAnalysis.CriticalTilt

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real

/-!
# Sampling a power series at exponentially spaced points

Assume $\sqrt{1-q}\sum u_i q^i$ tends to $A$ from below
in $q$. At $q=e^{-a/n}$, division of the series by
$\sqrt n$ gives the limit $A/\sqrt a$. We will only need
positive integral $a$ for the polynomial argument.
-/

def RootSeries (u : ℕ → ℝ) (A : ℝ) :=
  Tendsto (fun q => √(1-q)*powerTotal u q) (𝓝[<] 1) (𝓝 A)

def node (n i : ℕ) := exp (-(i:ℝ)/(n:ℝ))

variable {a A : ℝ} {u : ℕ → ℝ}

theorem unit_node (n i : ℕ) : node n i ∈ Set.Icc 0 1 := by
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))⟩

theorem inverse_scale : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_one_div_atTop_nhds_zero_nat,
    (eventually_gt_atTop 0).mono fun n hn => show 0<1/(n:ℝ) by positivity⟩

theorem sample_lt (ha : 0<a) {n : ℕ} (hn : 0<n) : exp (-a/(n:ℝ)) ∈ Set.Ioo 0 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))⟩

theorem sample_limit (ha : 0<a) :
    Tendsto (fun n : ℕ => exp (-a/(n:ℝ))) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,(eventually_gt_atTop 0).mono
    fun _ hn => (sample_lt ha hn).2⟩
  have g := (tendsto_one_div_atTop_nhds_zero_nat.const_mul (-a)).rexp
  simpa only [mul_one_div,mul_zero,exp_zero] using g

theorem sample_rate (a : ℝ) :
    Tendsto (fun n : ℕ => (1-exp (-a/(n:ℝ)))*n) atTop (𝓝 a) := by
  have t := (trunc_limit a).comp inverse_scale
  apply t.congr'
  filter_upwards with n
  simp only [Function.comp_def,truncExp,one_div,div_inv_eq_mul]
  rw [show -(n:ℝ)⁻¹*a= -a/(n:ℝ) by rw [div_eq_mul_inv,neg_mul,mul_comm,neg_mul]]

theorem root_sample (h : RootSeries u A) (ha : 0<a) :
    Tendsto (fun n : ℕ => powerTotal u (exp (-a/(n:ℝ))) / √(n:ℝ))
      atTop (𝓝 (A/√a)) := by
  have e := (h.comp (sample_limit ha)).div (sample_rate a).sqrt (sqrt_pos.mpr ha).ne'
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have t := sub_pos.mpr (sample_lt ha hn).2
  simp only [Pi.div_apply,Function.comp_def,Real.sqrt_mul t.le]
  exact mul_div_mul_left _ _ (sqrt_pos.mpr t).ne'

theorem node_power (n i j : ℕ) : node n i * node n i ^ j =
    exp ( -((j:ℝ)+1)/(n:ℝ) )^i := by
  rw [node,← pow_succ',← exp_natCast_mul,← exp_natCast_mul]
  congr 1
  push_cast
  ring_nf

end

end CollatzAnalysis.Survival
