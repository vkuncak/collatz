import CollatzAnalysis.CenterRamp

/-!
# The least possible prediction error at an interior time

At a cutoff many square-root widths from the last column,
the final positive part is close to the final mean. The
error is bounded by a variance divided by the distance.
The first endpoint supplies twice the mean positive deviation
at the earlier time.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

theorem roll_negative (t : ℕ) (x : ℝ) :
    roll t (fun y => -y) x = speed*t-x := by
  induction t generalizing x with
  | zero => simp [roll]
  | succ t ih =>
    rw [roll,transfer,ih,ih,speed]
    push_cast
    ring

theorem excess_bound {k t : ℕ} (h : k<t) :
    0 ≤ excessAt t k-speed*((t:ℝ)-k) ∧
    excessAt t k-speed*((t:ℝ)-k) ≤ spread*t/(4*speed*((t:ℝ)-k)) := by
  let d := speed*((t:ℝ)-k)
  have p : 0<d := mul_pos speed_pos (sub_pos.mpr (by exact_mod_cast h))
  have lo (y : ℝ) : -y ≤ ramp y := le_max_left ..
  have a := roll_le lo t (speed*k)
  rw [roll_negative] at a
  have hi (y : ℝ) : ramp y ≤ quadratic (1/(4*d)) (-d) 0 0 y := by
    simp only [ramp,quadratic,Nat.cast_zero,mul_zero,sub_zero,add_zero,one_div,inv_mul_eq_div]
    apply max_le
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (y+d)]
    positivity
  have b := roll_le hi t (speed*k)
  rw [roll_quadratic,quadratic,show speed*k-speed*t+ -d= -(2*d) by unfold d;ring,
    neg_sq,one_div,inv_mul_eq_div] at b
  rw [excessAt, mul_assoc 4]
  constructor
  · linarith
  change _-d ≤ spread*t/(4*d)
  apply sub_le_iff_le_add.mpr
  apply b.trans
  field_simp
  linarith

variable {N k : ℕ → ℕ} {a K L : ℝ}

theorem excess_small (r : Tendsto (fun t : ℕ => (k t:ℝ)/t) atTop (𝓝 a)) (u : a<1) :
    Tendsto (fun t => (excessAt t (k t)-speed*((t:ℝ)-k t))/width t)
      atTop (𝓝 0) := by
  have d := r.const_sub 1
  have pos := mul_pos (mul_pos (show (0:ℝ)<4 by norm_num) speed_pos) (sub_pos.mpr u)
  have b := ((d.const_mul (4*speed)).inv₀ pos.ne').const_mul spread
  apply squeeze_zero_norm' _ (b.div_atTop width_top)
  filter_upwards [d.eventually (lt_mem_nhds (sub_pos.mpr u)),eventually_gt_atTop (0:ℕ)] with t h g
  have le := (div_lt_one (by positivity : 0<(t:ℝ))).mp (sub_pos.mp h)
  have m := excess_bound (show k t<t by exact_mod_cast le)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (width_pos _),abs_of_nonneg m.1]
  apply div_le_div_of_nonneg_right _ (width_pos t).le
  apply m.2.trans
  rw [show 1-(k t:ℝ)/t=(t-k t)/(t:ℝ) by field_simp]
  have := sub_pos.mpr le
  have := speed_pos
  field_simp
  exact le_rfl

theorem interior_price (m : Tendsto Near.peak atTop (𝓝 L))
    (r : Tendsto (fun t : ℕ => (k t:ℝ)/t) atTop (𝓝 a)) (v : 0<a) (u : a<1) :
    Tendsto (fun t => price t (k t)/width t) atTop (𝓝 (2*scaleAt L*√a)) := by
  have top : Tendsto k atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply (r.pos_mul_atTop v tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with t b
    field_simp
  have d := (((center_ramp m).comp top).const_mul 2).mul (width_fraction r)
  have e := d.sub (excess_small r u)
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards with t
  rw [Function.comp_apply,price]
  have := width_pos (k t)
  have := width_pos t
  field_simp
  ring

theorem Fits.interior_rule (p : Fits N) (m : Tendsto Near.peak atTop (𝓝 L))
    (r : Tendsto (fun t : ℕ => (k t:ℝ)/t) atTop (𝓝 a)) (v : 0<a) (u : a<1)
    {D : ℕ → ℝ} (pos : 0<K) (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (q : Tendsto (fun t => (D t/(N t:ℝ)^2-K*price t (k t))/width t) atTop (𝓝 0)) :
    Tendsto (fun t => width t * D t/heightSum (N t) t) atTop
      (𝓝 (2*scaleAt L*√a/speed)) := by
  have d := q.add ((interior_price m r v u).const_mul K)
  have g := (p.sum_limit l).mul time_fraction
  rw [zero_add] at d
  rw [mul_one] at g
  have b := speed_pos
  have f := d.div g (by positivity)
  rw [show K*(2*scaleAt L*√a)/(speed*K)=2*scaleAt L*√a/speed by field_simp] at f
  apply f.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t z e
  rw [Pi.div_apply,← mul_div_assoc,← add_div,sub_add_cancel]
  have := width_pos t
  by_cases j : heightSum (N t) t = 0
  · simp [j]
  field_simp

theorem Fits.interior (p : Fits N) (m : Tendsto Near.peak atTop (𝓝 L))
    (r : Tendsto (fun t : ℕ => (k t:ℝ)/t) atTop (𝓝 a)) (v : 0<a) (u : a<1) :
    Tendsto (fun t => width t * distance (N t) t (k t)/heightSum (N t) t) atTop
        (𝓝 (2*scaleAt L*√a/speed)) ∧
    Tendsto (fun t => width t * leastBill (N t) t (k t)/heightSum (N t) t) atTop
        (𝓝 (2*scaleAt L*√a/speed)) := by
  obtain ⟨Q,b,_,l,_⟩ := central_unconditional
  have e : 0<Q := by linarith
  have h : ∀ᶠ t in atTop, k t ≤ t := by
    filter_upwards [r.eventually (gt_mem_nhds u),eventually_gt_atTop (0:ℕ)] with t g z
    exact_mod_cast ((div_lt_one (by positivity : (0:ℝ)<t)).mp g).le
  exact ⟨p.interior_rule m r v u e l (p.prefix_price e.le l h),
    p.interior_rule m r v u e l (p.least_price e.le l h)⟩

end CollatzAnalysis.Table
