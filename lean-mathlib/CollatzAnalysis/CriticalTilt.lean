import CollatzAnalysis.DiscountSeries

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Asymptotics

/-!
# The quadratic term fixes the time scale

At zero drift the linear term of the exponential average
cancels. The variance $v=\kappa-1$ gives
$1-q(r)\sim v r^2/2$. This converts the previous discount
estimate into a statement about the ordinary power series.
-/

variable {z : ℝ}

theorem exp_remainder (a : ℝ) :
    Tendsto (fun r : ℝ => (exp (a*r)-1-a*r)/r^2) (𝓝[>] 0) (𝓝 (a^2/2)) := by
  have t := ((Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto
    (show Tendsto (fun r : ℝ => a*r) (𝓝[>] 0) (𝓝 0) by
      have c : ContinuousAt (fun r : ℝ => a*r) 0 := by fun_prop
      simpa using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))))
  have u : (fun r : ℝ => exp (a*r)-∑ i ∈ range (2+1), (a*r)^i/i.factorial) =o[𝓝[>] 0]
      (fun r => r^2) := by
    apply t.trans_isBigO
    simp only [Function.comp_def,mul_pow]
    exact (isBigO_refl _ _).const_mul_left _
  have e := u.tendsto_div_nhds_zero.add_const (a^2/2)
  rw [zero_add] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r)
  simp only [sum_range_succ,sum_range_zero]
  norm_num
  field_simp
  ring

theorem tilt_second (hz : 0<z) (d : drift z=0) :
    Tendsto (fun r => (tilt z r-1)/r^2) (𝓝[>] 0) (𝓝 ((kappa-1)/2)) := by
  rw [drift_eq hz,div_eq_zero_iff] at d
  have a := d.resolve_right (by positivity)
  have e := ((exp_remainder 1).add ((exp_remainder (-(kappa-1))).const_mul z)).div_const (1+z)
  have q : ((1:ℝ)^2/2+z*((-(kappa-1))^2/2))/(1+z)=(kappa-1)/2 := by
    rw [div_eq_iff (by positivity)]
    linarith [congrArg (kappa*·) a]
  rw [q] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r)
  simp only [tilt,one_mul,neg_mul,mul_comm (kappa-1) r]
  field_simp
  linarith [congrArg (r*·) a]

theorem discount_second (hz : 0<z) (d : drift z=0) :
    Tendsto (fun r => (1-discount z r)/r^2) (𝓝[>] 0) (𝓝 ((kappa-1)/2)) := by
  have e := (tilt_second hz d).mul (discount_at_zero hz d)
  rw [mul_one] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r)
  have t := tilt_pos hz r
  unfold discount
  field_simp

theorem remove_discount (hz : 0<z) (d : drift z=0) {f : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun r => f (discount z r)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto f (𝓝[<] 1) (𝓝 L) := by
  have ct : Continuous (tilt z) := by unfold tilt;fun_prop
  have c : Continuous (discount z) := ct.inv₀ (fun r => (tilt_pos hz r).ne')
  intro s hs
  obtain ⟨u,hu,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h hs)
  obtain ⟨b,hb,hj⟩ := exists_between (show 0<u from hu)
  refine mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨_,(discount_range hz d hb).2,?_⟩
  intro x hx
  obtain ⟨r,hr,rfl⟩ := intermediate_value_Icc' hb.le c.continuousOn
    (show x ∈ Set.Icc (discount z b) (discount z 0) from
      ⟨hx.1.le,by rw [discount_one hz];exact hx.2.le⟩)
  have hr0 : 0<r := hr.1.lt_of_ne (by
    intro t
    have j := hx.2
    rw [← t,discount_one hz] at j
    exact lt_irrefl _ j)
  exact k ⟨hr0,hr.2.trans_lt hj⟩

def amplitude (z : ℝ) := reserve z / √((kappa-1)/2)

theorem critical_series (hz : 0<z) (d : drift z=0) :
    Tendsto (fun q => √(1-q)*powerTotal (wins z) q) (𝓝[<] 1) (𝓝 (amplitude z)) := by
  apply remove_discount hz d
  have t : 0<(kappa-1)/2 := by linarith [kappa_strict.1]
  have a := (discounted_limit hz d).div (discount_second hz d).sqrt
    (Real.sqrt_pos.mpr t).ne'
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r)
  have u := sub_pos.mpr (discount_range hz d hr).2
  rw [Pi.div_apply,Real.sqrt_div u.le,Real.sqrt_sq hr.le]
  have b := Real.sqrt_pos.mpr u
  field_simp
  rw [sq_sqrt u.le,mul_comm]

end

end CollatzAnalysis.Survival
