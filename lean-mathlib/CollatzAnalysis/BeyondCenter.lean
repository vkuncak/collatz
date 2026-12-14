import CollatzAnalysis.MeanAge

/-!
# Through any fixed number of widths past the center

The common denominator for height and time stays large
through the central window, even to the right of its center.
It suffices that the walk have a positive probability of
reaching a slightly higher level. To obtain this without
a normal approximation, split the walk into two nearly
equal pieces. Two successes give a success farther away in
units of the standard deviation.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

theorem two_walks (n m : ℕ) (a b : ℝ) :
    bin n a*bin m b ≤ bin (n+m) (a+b) := by
  have h (y : ℝ) : bin m b*cut b y + 0*cut b y+0 ≤ bin m y := by
    simp only [cut,zero_mul,add_zero]
    split
    next p => rw [mul_one];exact bin_dec _ p
    rw [mul_zero]
    exact bin_nonneg ..
  have v := roll_le h n (a+b)
  rw [roll_linear,zero_mul,add_zero,add_zero,roll_cut,add_sub_cancel_right] at v
  rw [bin_append,mul_comm]
  exact v

def TailFloor (z : ℝ) : Prop :=
  ∃ b : ℝ, 0<b ∧ ∀ᶠ t in atTop, b ≤ bin t (speed*t + z*width t)

theorem small_shift : TailFloor (log 3/16) := by
  refine ⟨1/4,by norm_num,?_⟩
  have u := log_pos (by norm_num : (1:ℝ)<3)
  filter_upwards [middle_limit.eventually (lt_mem_nhds (show (7:ℝ)/16<1/2 by norm_num)),
    width_top.eventually (eventually_ge_atTop 32)] with t h b
  have p := width_pos t
  have z := abs_le.mp (bin_modulus t (speed*t) (speed*t+log 3/16*width t))
  rw [show speed*t-(speed*t+log 3/16*width t)= -(log 3/16*width t) by ring,
    abs_neg,abs_of_pos (by positivity : 0<log 3/16*width t)] at z
  have e : (log 3/16*width t/log 3+1)*(2/width t) ≤ 3/16 := by
    field_simp
    linarith
  unfold middle at h
  linarith

theorem half_widths (t : ℕ) :
    4/3*width t ≤ width (t/2)+width (t-t/2) := by
  have h (j : ℕ) (p : t≤2*j+1) : 2/3*width t ≤ width j := by
    apply le_of_sq_le_sq _ (width_pos _).le
    rw [mul_pow,width_sq,width_sq]
    have a : (t:ℝ)≤2*j+1 := by exact_mod_cast p
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  linarith [h (t/2) (by omega),h (t-t/2) (by omega)]

theorem TailFloor.enlarge {z : ℝ} (h : TailFloor z) (p : 0≤z) :
    TailFloor (4/3*z) := by
  obtain ⟨b,a,h⟩ := h
  obtain ⟨m,v⟩ := eventually_atTop.1 h
  refine ⟨b*b,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*m)] with t u
  have g := v (t/2) (by omega)
  have d := v (t-t/2) (by omega)
  apply ((mul_le_mul g d a.le (bin_nonneg ..)).trans (two_walks ..)).trans
  rw [Nat.add_sub_of_le (Nat.div_le_self ..)]
  apply bin_dec
  rw [Nat.cast_sub (Nat.div_le_self ..)]
  linarith [mul_le_mul_of_nonneg_left (half_widths t) p]

theorem tail_floor (z : ℝ) : TailFloor z := by
  have h := log_pos (by norm_num : (1:ℝ)<3)
  have f (n : ℕ) : TailFloor ((4/3)^n*(log 3/16)) := by
    induction n with
    | zero => rw [pow_zero,one_mul];exact small_shift
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact ih.enlarge (by positivity)
  have d := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4/3)).atTop_mul_const
    (by positivity : 0<log 3/16)
  obtain ⟨n,e⟩ := (d.eventually (eventually_ge_atTop z)).exists
  obtain ⟨b,u,v⟩ := f n
  refine ⟨b,u,?_⟩
  filter_upwards [v] with t a
  exact a.trans (bin_dec _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right e (width_pos t).le)))

theorem extra_width (t : ℕ) (x : ℝ) :
    width t * bin t (x+width t) ≤ roll t ramp x := by
  have d (y : ℝ) : width t * cut (-width t) y + 0*ramp y+0 ≤ ramp y := by
    rw [cut,zero_mul,add_zero,add_zero,ramp]
    split
    · rw [mul_one]
      apply le_max_of_le_left
      linarith
    rw [mul_zero]
    exact le_max_right ..
  have h := roll_le d t x
  rw [roll_linear,zero_mul,add_zero,add_zero,roll_cut,sub_neg_eq_add] at h
  exact h

variable {N : ℕ → ℕ} {x X : ℕ → ℝ} {z : ℝ}

theorem enough_window (a : ∀ᶠ t in atTop, 0≤x t)
    (h : ∀ᶠ t in atTop, x t ≤ speed*t+z*width t) : EnoughTime x := by
  obtain ⟨b,p,v⟩ := tail_floor (z+1)
  have u := speed_pos
  refine ⟨b/2/speed,by positivity,?_⟩
  filter_upwards [a,h,v,width_top.eventually (eventually_ge_atTop (4/b))] with t e f q g
  have d := (div_le_iff₀ p).mp g
  have j := q.trans (bin_dec t (show x t+width t ≤ speed*t+(z+1)*width t by linarith))
  have r := (mul_le_mul_of_nonneg_left j (width_pos _).le).trans (extra_width t (x t))
  have l := (ramp_tally t (x t)).2
  rw [show ramp (x t)=0 from max_eq_right (neg_nonpos.mpr e),sub_zero] at l
  rw [div_mul_eq_mul_div,div_le_iff₀ u,occupation]
  linarith

theorem Fits.window_time_height (p : Fits N)
    (top : Tendsto (fun t => X t/(N t:ℝ)) atTop atTop)
    (u : ∀ᶠ t in atTop, X t ≤ N t*exp (speed*t+z*width t)) :
    Tendsto (fun t => tally (highSet (N t) t (X t)) / (X t*remaining (N t) t (X t)))
      atTop (𝓝 speed) := by
  have b := top.eventually (eventually_gt_atTop 0)
  have h : ∀ᶠ t in atTop, log (X t/(N t:ℝ)) ≤ speed*t + z*width t := by
    filter_upwards [p.pos,b,u] with t a g e
    rw [log_le_iff_le_exp g,div_le_iff₀ (by positivity : 0<(N t:ℝ)),mul_comm]
    exact e
  have r := tendsto_log_atTop.comp top
  have e := enough_window (r.eventually (eventually_ge_atTop 0)) h
  apply (p.height_time r e).congr'
  filter_upwards [p.pos,b] with t a g
  rw [Function.comp_apply,(both_sums a g t).1,(both_sums a g t).2]

end CollatzAnalysis.Table
