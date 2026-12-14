import CollatzAnalysis.DepthRate

/-!
# Splitting a deadline into two pieces

A long first part of length $n$ transports the distribution.
A shorter part of length $m$ lets the previous estimates
separate high values from low ones. We need both $\sqrt n/m$ and $m/n$
to tend to zero.
For this proof $m$ is the integer part of $(t+1)^{3/4}$.
The second comparison takes a geometric mean of two widths.
-/

namespace CollatzAnalysis.Visits

open Real Filter Topology

noncomputable def width (t : ℕ) : ℝ := √((t:ℝ)+1)

theorem width_pos (t : ℕ) : 0 < width t := by unfold width; positivity

theorem width_sq (t : ℕ) : (width t)^2 = t+1 := sq_sqrt (by positivity)

theorem width_top : Tendsto width atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x:=(1:ℝ))))

noncomputable def shortPart (t : ℕ) : ℕ := ⌊width t * √(width t)⌋₊

noncomputable def longPart (t : ℕ) : ℕ := t - shortPart t

theorem rounded :
    Tendsto (fun t => (shortPart t:ℝ) / (width t * √(width t))) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp
    (width_top.atTop_mul_atTop₀ (tendsto_sqrt_atTop.comp width_top))

theorem shortPart_large : Tendsto (fun t => (shortPart t:ℝ)/width t) atTop atTop := by
  apply ((tendsto_sqrt_atTop.comp width_top).atTop_mul_pos zero_lt_one rounded).congr'
  filter_upwards with t
  have := width_pos t
  dsimp
  field_simp

theorem shortPart_small :
    Tendsto (fun t => (shortPart t:ℝ)/((t:ℝ)+1)) atTop (𝓝 0) := by
  apply (rounded.div_atTop (tendsto_sqrt_atTop.comp width_top)).congr'
  filter_upwards with t
  have := width_pos t
  dsimp
  rw [← width_sq t,div_div, mul_assoc,← sq,sq_sqrt this.le, sq]

theorem split_deadline : ∀ᶠ t in atTop, longPart t + shortPart t = t := by
  filter_upwards [shortPart_small.eventually (gt_mem_nhds zero_lt_one)] with t h
  have b := (div_lt_one (by positivity : (0:ℝ)<t+1)).mp h
  have e : shortPart t<t+1 := by exact_mod_cast b
  exact Nat.sub_add_cancel (Nat.le_of_lt_succ e)

theorem longPart_full :
    Tendsto (fun t => ((longPart t:ℝ)+1)/((t:ℝ)+1)) atTop (𝓝 1) := by
  have h := shortPart_small.const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [split_deadline] with t e
  have s : (longPart t:ℝ) + shortPart t = t := by exact_mod_cast e
  field_simp
  linarith

theorem longPart_top : Tendsto longPart atTop atTop := by
  have ht : Tendsto (fun t : ℕ => (t:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h := ht.atTop_mul_pos zero_lt_one longPart_full
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  apply (h.atTop_add (tendsto_const_nhds (x:=(-1:ℝ)))).congr'
  filter_upwards with t
  field_simp
  ring

theorem long_width :
    Tendsto (fun t => width t/width (longPart t)) atTop (𝓝 1) := by
  have h := longPart_full.sqrt.inv₀ (by norm_num)
  rw [sqrt_one, inv_one] at h
  apply h.congr'
  filter_upwards with t
  rw [sqrt_div (by positivity),inv_div]
  rfl

theorem short_width :
    Tendsto (fun t => width (shortPart t)/width t) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℕ => (t:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h := (shortPart_small.add (ht.const_div_atTop 1)).sqrt
  rw [zero_add,sqrt_zero] at h
  apply h.congr'
  filter_upwards with t
  rw [← add_div,sqrt_div (by positivity)]
  rfl

noncomputable def margin (t : ℕ) := √(width (shortPart t)/width t)*width t

theorem margin_small :
    Tendsto (fun t => margin t / width (longPart t)) atTop (𝓝 0) := by
  simpa only [margin,sqrt_zero,zero_mul,mul_div_assoc] using short_width.sqrt.mul long_width

theorem margin_large : Ahead atTop shortPart margin := by
  have s := short_width.sqrt
  rw [sqrt_zero] at s
  have h : Tendsto (fun t => √(width (shortPart t)/width t)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨s,?_⟩
    filter_upwards with t
    exact sqrt_pos.mpr (div_pos (width_pos _) (width_pos _))
  apply (tendsto_inv_nhdsGT_zero.comp h).congr'
  filter_upwards with t
  change (√(width (shortPart t)/width t))⁻¹ = margin t/width (shortPart t)
  have a := width_pos (shortPart t)
  have b := width_pos t
  unfold margin
  rw [inv_eq_one_div, div_eq_div_iff (by positivity) a.ne',one_mul, mul_right_comm,
    ← sq, sq_sqrt (by positivity), div_mul_cancel₀ _ b.ne']

theorem far_shift {x : ℕ → ℝ} {z : ℝ}
    (h : Tendsto (fun t => (x t-speed*t)/width t) atTop (𝓝 z)) (a : ℝ) :
    Ahead atTop longPart (fun t => x t - a - speed*longPart t) := by
  have u := h.sub (width_top.const_div_atTop a)
  have v := (u.add_atTop (shortPart_large.const_mul_atTop speed_pos)).atTop_mul_pos
    zero_lt_one long_width
  apply v.congr'
  filter_upwards [split_deadline] with t eq
  have e : (longPart t:ℝ)+shortPart t=t := by exact_mod_cast eq
  have p := width_pos t
  have q := width_pos (longPart t)
  change _ = (x t-a-speed*longPart t)/width (longPart t)
  field_simp
  rw [← e]
  ring

theorem centered_shift {x : ℕ → ℝ} {z : ℝ}
    (h : Tendsto (fun t => (x t-speed*t)/width t) atTop (𝓝 z)) {c : ℕ → ℝ}
    (a : Tendsto (fun t => c t/width (longPart t)) atTop (𝓝 0)) :
    Tendsto (fun t => (x t-(speed*shortPart t+c t)-speed*longPart t)/width (longPart t))
      atTop (𝓝 z) := by
  have l := (h.mul long_width).sub a
  rw [mul_one,sub_zero] at l
  apply l.congr'
  filter_upwards [split_deadline] with t eq
  have e : (longPart t:ℝ)+shortPart t=t := by exact_mod_cast eq
  have p := width_pos t
  have q := width_pos (longPart t)
  field_simp
  rw [← e]
  ring

end CollatzAnalysis.Visits
