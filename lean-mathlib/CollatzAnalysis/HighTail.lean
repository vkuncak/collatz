import CollatzAnalysis.ProfileExcess
import CollatzAnalysis.ShiftIntegral

/-!
# The scaled height tail has a limit

Define $g(x)=e^x E(e^x)$. We know that $0\le g\le1$.
The predecessor inequality, multiplied by $4e^x$, says
$$
   4g(x)\le g(x+\log 2)+3g(x-\log(3/2))\quad (x\ge0).
$$
Higher thresholds can only decrease the count $E$. Thus
$g$ can grow by at most $e^d$ over a distance $d$ to the
right. The two shift lengths have irrational ratio because
a positive power of two cannot be a power of three. These
are the inputs needed by `Shifts.two_shifts`.

The conclusion is existence of a limit, allowing zero.
The earlier limit in time and starting size comes **first**.
We are now sending the fixed multiple of the cutoff to
infinity. No uniform statement about individual trajectories
is being made.
-/

namespace CollatzAnalysis.Visits

open Collatz Collatz.FirstRows Filter Topology Real Shifts

theorem E_anti {x y : ℝ} (p : 0≤x) (le : x≤y) : E y ≤ E x := by
  apply le_of_tendsto_of_tendsto' (excess_limit (p.trans le)) (excess_limit p)
  intro t
  exact average_le fun i => max_le_max (sub_le_sub_left le _) le_rfl

theorem E_change {x y : ℝ} (p : 0≤x) (q : 0≤y) :
    E x ≤ E y + |x-y| := by
  apply le_of_tendsto_of_tendsto' (excess_limit p)
    ((excess_limit q).add tendsto_const_nhds)
  intro t
  rw [excess,excess,← average_const t |x-y|,← average_add]
  apply average_le
  intro i
  apply max_le
  · linarith only [neg_le_abs (x-y),le_max_left (U t i-y) 0]
  exact add_nonneg (le_max_right _ _) (abs_nonneg _)

noncomputable def scaled (x : ℝ) := exp x*E (exp x)

theorem scaled_cont : Continuous scaled := by
  unfold scaled
  apply continuous_exp.mul
  apply Metric.continuous_iff.mpr
  intro x ε p
  obtain ⟨δ,d,h⟩ := Metric.continuous_iff.mp continuous_exp x ε p
  refine ⟨δ,d,?_⟩
  intro y hy
  apply lt_of_le_of_lt _ (h y hy)
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have a := E_change (exp_pos x).le (exp_pos y).le
  rw [abs_sub_comm] at a
  have b := E_change (exp_pos y).le (exp_pos x).le
  constructor <;> linarith

theorem scaled_bound : RangeOne scaled := by
  intro x
  have h := E_bounds (exp_pos x)
  exact ⟨mul_nonneg (exp_pos x).le h.1,(le_div_iff₀' (exp_pos x)).mp h.2⟩

theorem scaled_growth : Growth scaled := by
  intro x y le
  unfold scaled
  rw [← mul_assoc,← exp_add,sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (E_anti (exp_pos x).le (exp_le_exp.mpr le)) (exp_pos y).le

theorem scaled_step : BelowAverage scaled (log 2) (log (3/2)) 3 := by
  intro x p
  have h := E_step (one_le_exp_iff.mpr p)
  have j := mul_le_mul_of_nonneg_left h (exp_pos x).le
  unfold scaled
  rw [exp_add,exp_sub,exp_log (by norm_num : (0:ℝ)<2),exp_log (by norm_num : (0:ℝ)<3/2),
    mul_comm (exp x) 2,show exp x/(3/2)=2*exp x/3 by ring]
  linarith only [j]

theorem log_separate : Separate (log 2) (log (3/2)) := by
  intro m n p e
  have h := congrArg exp e
  rw [exp_natCast_mul,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2),
    exp_log (by norm_num : (0:ℝ)<3/2),div_pow,eq_div_iff (by positivity),← pow_add] at h
  have eq : 2^(m+n)=3^n := by exact_mod_cast h
  have d : 2 ∣ 3^n := eq ▸ dvd_pow_self _ (by omega : m+n≠0)
  exact (by simp [Nat.dvd_iff_mod_eq_zero,WordGrowth.odd_three_pow] at d)

theorem log_gap : log 2 - 3*log (3/2) < 0 := by
  have h := log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<(3/2)^3)
  rw [Real.log_pow] at h
  push_cast at h
  exact sub_neg.mpr h

theorem high_tail :
    ∃ K : ℝ, 0≤K ∧ K≤1 ∧ Tendsto (fun s => s*E s) atTop (𝓝 K) := by
  obtain ⟨K,p,q,l⟩ := two_shifts scaled_cont scaled_bound scaled_growth
    (log_pos (by norm_num : (1:ℝ)<2)) (log_pos (by norm_num : (1:ℝ)<3/2))
    (by norm_num : (0:ℝ)<3) log_separate (ne_of_lt log_gap) scaled_step
  refine ⟨K,p,q,(l.comp tendsto_log_atTop).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hp
  simp only [Function.comp_apply,scaled,exp_log hp]

end CollatzAnalysis.Visits
