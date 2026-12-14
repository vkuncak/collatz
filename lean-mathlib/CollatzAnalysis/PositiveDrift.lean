import CollatzAnalysis.FadingWeights
import CollatzAnalysis.Heights

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier Real

/-!
# A positive share survives exactly above the drift threshold

An odd input contributes $\log_2 3-1$ and an even one
contributes $-1$ to the score. If the rise probability
is $p$, the mean increment is $p\log_2 3-1$.

The tilt has derivative equal to the negative of this
mean at zero. On the side of positive drift there is a
small positive parameter at which both geometric factors
in the counting argument are strictly below one. This
gives a lower bound independent of the word length. On
the other side a small negative parameter gives an
exponential upper bound.
-/

def drift (z : ℝ) := riseChance z * kappa - 1

theorem drift_eq {z : ℝ} (hz : 0<z) :
    drift z = (z*(kappa-1)-1)/(1+z) := by
  rw [drift,riseChance]
  field_simp
  ring

theorem tilt_zero {z : ℝ} (hz : 0<z) : tilt z 0=1 := by
  simp only [tilt,neg_zero,zero_mul,exp_zero,mul_one]
  exact div_self (by positivity)

theorem tilt_deriv {z : ℝ} (hz : 0<z) : HasDerivAt (tilt z) (-drift z) 0 := by
  have d := (((hasDerivAt_exp 0).add
    (((((hasDerivAt_id' (0:ℝ)).neg).mul_const (kappa-1)).exp).const_mul z))).div_const (1+z)
  rw [drift_eq hz]
  convert d using 1
  · rfl
  simp only [Pi.neg_apply,neg_zero,zero_mul,exp_zero]
  ring

theorem two_costs {z : ℝ} (hz : 0<z) (d : 0<drift z) :
    ∃ r, 0<r ∧ r≤log 2 ∧ tilt z r<1 ∧ shrink z r<1 := by
  have h : 1<z := by
    rw [drift_eq hz] at d
    have a := (lt_div_iff₀ (by positivity : 0<(1:ℝ)+z)).mp d
    nlinarith [kappa_bounds.2]
  have s : shrink z 0<1 := by
    rw [shrink,exp_zero,mul_one,div_lt_iff₀ (by positivity)]
    linarith
  have r : ContinuousAt (shrink z) 0 := by unfold shrink;fun_prop
  have g : ∀ᶠ x : ℝ in 𝓝[>] 0, slope (tilt z) 0 x < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp (tilt_deriv hz)).mono_left (nhdsGT_le_nhdsNE 0)).eventually
      (gt_mem_nhds (neg_neg_of_pos d))
  have a : ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x := self_mem_nhdsWithin
  have b : ∀ᶠ x : ℝ in 𝓝[>] 0, x<log 2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (log_pos (by norm_num)))
  have c : ∀ᶠ x : ℝ in 𝓝[>] 0, shrink z x<1 :=
    eventually_nhdsWithin_of_eventually_nhds (r.eventually (gt_mem_nhds s))
  obtain ⟨x,hx,j,l,m⟩ := (a.and (b.and (c.and g))).exists
  rw [slope_def_field,tilt_zero hz,sub_zero,div_lt_iff₀ hx] at m
  exact ⟨x,hx,j.le,by linarith,l⟩

theorem positive_share {z : ℝ} (hz : 0<z) (d : 0<drift z) :
    ∃ c : ℝ, 0<c ∧ ∀ n, c≤wins z n := by
  obtain ⟨r,a,b,h,g⟩ := two_costs hz d
  have lt : exp (-r*(kappa-1)) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (by linarith [kappa_strict.1]))
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le lt).mul_const
    (1/(1-tilt z r))
  rw [zero_mul] at t
  obtain ⟨k,l⟩ := (t.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))).exists
  refine ⟨_,?_,positive_floor hz a b h g (le_of_lt l)⟩
  have := sub_pos.mpr h
  have := sub_pos.mpr g
  unfold riseChance
  positivity

theorem negative_drift {z : ℝ} (hz : 0<z) (d : drift z<0) :
    ∃ b : ℝ, 0<b ∧ b<1 ∧ ∀ n, wins z n ≤ b^n := by
  have g : ∀ᶠ x : ℝ in 𝓝[<] 0, 0<slope (tilt z) 0 x :=
    ((hasDerivAt_iff_tendsto_slope.mp (tilt_deriv hz)).mono_left (nhdsLT_le_nhdsNE 0)).eventually
      (lt_mem_nhds (neg_pos.mpr d))
  have a : ∀ᶠ x : ℝ in 𝓝[<] 0, x<0 := self_mem_nhdsWithin
  obtain ⟨r,l,m⟩ := (a.and g).exists
  rw [slope_def_field,tilt_zero hz,sub_zero,lt_div_iff_of_neg l] at m
  exact ⟨tilt z r,tilt_pos hz _,by linarith,subcritical_le hz l.le⟩

end

end CollatzAnalysis.Survival
