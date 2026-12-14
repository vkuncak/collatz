import CollatzAnalysis.DiscountScore

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# Stopping the exponential average

At discount $q=1/\lambda(r)$, add together the discounted
credit of surviving words and the running contribution from
all earlier survival probabilities. The total can decrease
only through a first loss. Its decrease at each step is
bounded above by the decrease in the original first moment.
-/

def powerTotal (u : ℕ → ℝ) (q : ℝ) := ∑' n, q^n*u n

def discount (z r : ℝ) := (tilt z r)⁻¹
def running (z r : ℝ) (n : ℕ) :=
  discount z r ^ n * retained z r n +
    (1-discount z r)/r * partialSum (fun i => discount z r ^ i * wins z i) n

variable {z r : ℝ}

theorem discount_range (hz : 0<z) (d : drift z=0) (hr : 0<r) :
    discount z r ∈ Set.Ioo 0 1 :=
  ⟨inv_pos.mpr (tilt_pos hz r),inv_lt_one_of_one_lt₀ (tilt_critical hz d hr)⟩

theorem running_change (hz : 0<z) (r : ℝ) (n : ℕ) :
    running z r n - running z r (n+1) =
      discount z r^(n+1)*(tilt z r*retained z r n -
        ((tilt z r-1)/r)*wins z n - retained z r (n+1)) := by
  have e : discount z r*tilt z r=1 := inv_mul_cancel₀ (tilt_pos hz r).ne'
  rw [running,running,partial_step,pow_succ]
  linear_combination (discount z r^n*(wins z n/r - retained z r n))*e

theorem running_range (hz : 0<z) (hr : 0<r) (d : drift z=0) (n : ℕ) :
    0≤running z r n-running z r (n+1) ∧
      running z r n-running z r (n+1)≤capital z n-capital z (n+1) := by
  obtain ⟨a,b⟩ := discount_range hz d hr
  obtain ⟨i,j⟩ := retained_step hz hr d n
  rw [running_change hz]
  exact ⟨mul_nonneg (pow_nonneg a.le _) i,
    (mul_le_of_le_one_left i (pow_le_one₀ a.le b.le)).trans j⟩

theorem running_anti (hz : 0<z) (hr : 0<r) (d : drift z=0) :
    Antitone (running z r) := antitone_nat_of_succ_le
      (fun n => sub_nonneg.mp (running_range hz hr d n).1)

theorem running_floor (hz : 0<z) (hr : 0<r) (d : drift z=0) (n : ℕ) :
    running z r 0-capital z 0+capital z n ≤ running z r n := by
  induction n with
  | zero => linarith
  | succ n ih => linarith [(running_range hz hr d n).2]

theorem power_sum {u : ℕ → ℝ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hu : ∀ n, u n ∈ Set.Icc 0 1) :
    HasSum (fun n => q^n*u n) (powerTotal u q) := by
  exact (Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hq.1.le _) (hu n).1)
    (fun n => mul_le_of_le_one_right (pow_nonneg hq.1.le _) (hu n).2)
    (summable_geometric_of_lt_one hq.1.le hq.2)).hasSum

theorem running_limit (hz : 0<z) (hr : 0<r) (d : drift z=0) :
    Tendsto (running z r) atTop
      (𝓝 ((1-discount z r)/r * powerTotal (wins z) (discount z r))) := by
  have a := discount_range hz d hr
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one a.1.le a.2
  have g : Tendsto (fun n => discount z r ^ n * retained z r n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (pow_nonneg a.1.le _) (retained_bounds hz hr n).1)
      (fun n => mul_le_mul_of_nonneg_left (retained_bounds hz hr n).2 (pow_nonneg a.1.le _)) ?_
    simpa using t.mul_const (1/r)
  have p := (hasSum_iff_tendsto_nat_of_nonneg (fun i => mul_nonneg
    (pow_nonneg a.1.le i) (mass_nonneg hz Live i)) _).mp (power_sum (u:=wins z) a (fun n => ⟨mass_nonneg hz Live n,mass_le_one hz Live n⟩))
  simpa only [zero_add] using! g.add (p.const_mul ((1-discount z r)/r))

theorem discount_one (hz : 0<z) : discount z 0=1 := by
  rw [discount,tilt_zero hz,inv_one]

theorem discount_deriv (hz : 0<z) (d : drift z=0) : HasDerivAt (discount z) 0 0 := by
  unfold discount
  simpa only [d,neg_zero,zero_div,Pi.inv_def] using!
    (tilt_deriv hz).inv (tilt_pos hz _).ne'

theorem discount_at_zero (hz : 0<z) (d : drift z=0) :
    Tendsto (discount z) (𝓝[>] 0) (𝓝 1) := by
  simpa only [discount_one hz] using (discount_deriv hz d).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))

theorem rate_zero (hz : 0<z) (d : drift z=0) :
    Tendsto (fun r => (1-discount z r)/r) (𝓝[>] 0) (𝓝 0) := by
  have e := ((hasDerivAt_iff_tendsto_slope.mp (discount_deriv hz d)).mono_left
    (nhdsGT_le_nhdsNE 0)).neg
  simpa only [slope_def_field,discount_one hz,sub_zero,neg_zero,← neg_div,neg_sub] using e

theorem running_fixed (hz : 0<z) (d : drift z=0) (n : ℕ) :
    Tendsto (fun r => running z r n) (𝓝[>] 0) (𝓝 (capital z n)) := by
  have a := discount_at_zero hz d
  have h := (a.pow n).mul (retained_limit z n)
  have b := tendsto_finsetSum (range n) (fun i _ => (a.pow i).mul_const (wins z i))
  simpa only [running,partialSum,one_pow,one_mul,zero_mul,add_zero] using h.add ((rate_zero hz d).mul b)

theorem discounted_limit (hz : 0<z) (d : drift z=0) :
    Tendsto (fun r => (1-discount z r)/r * powerTotal (wins z) (discount z r))
      (𝓝[>] 0) (𝓝 (reserve z)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have u := ((running_fixed hz d 0).sub_const (capital z 0)).add_const (reserve z)
    rw [sub_self,zero_add] at u
    filter_upwards [u.eventually (lt_mem_nhds hb),self_mem_nhdsWithin] with r h hr
    exact lt_of_lt_of_le h (le_of_tendsto_of_tendsto'
      ((capital_limit hz d).const_add _) (running_limit hz hr d) (running_floor hz hr d))
  intro b hb
  obtain ⟨n,h⟩ := ((capital_limit hz d).eventually (gt_mem_nhds hb)).exists
  filter_upwards [(running_fixed hz d n).eventually (gt_mem_nhds h),self_mem_nhdsWithin] with r t hr
  exact lt_of_le_of_lt (le_of_tendsto (running_limit hz hr d)
    ((eventually_ge_atTop n).mono fun _ m => running_anti hz hr d m)) t

end

end CollatzAnalysis.Survival
