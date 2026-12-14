import CollatzAnalysis.ProfileSlope

/-!
# Passing from the squared multiplier to the sum of distinct values

Work with an actual finite table. At cutoff $N e^x$, replace
each destination by its minimum with the cutoff before adding.
The difference from the sum of the smaller values is the
cutoff times the number at or above it. After normalization
this is exactly `scaledCount`, already controlled at all heights.
-/

namespace CollatzAnalysis.Table

open Real Finset Filter Topology Visits

noncomputable def lowerSum (N t : ℕ) (x : ℝ) :=
  ∑ y ∈ destinations N t, if (y:ℝ) < N*exp x then (y:ℝ) else 0

theorem clip_scale (N : ℕ) (R u : ℝ) : clip (N*R) (N*u) = (N:ℝ)^2 * clip R u := by
  unfold clip
  have h := mul_max_of_nonneg (u-R) 0 (by positivity : 0≤(N:ℝ))
  rw [mul_zero] at h
  rw [← mul_sub,← h]
  ring

theorem split_sum (N t : ℕ) (x : ℝ) :
    ∑ y ∈ destinations N t, min (y:ℝ) (N*exp x) =
      lowerSum N t x + N*exp x*count N t (exp x) := by
  have r : N*exp x*count N t (exp x) =
      ∑ y ∈ destinations N t, if N*exp x ≤ (y:ℝ) then N*exp x else 0 := by
    rw [count,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [r,lowerSum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split_ifs <;> grind

theorem lower_error (N t : ℕ) (x : ℝ) :
    |lowerSum N t x + N*exp x*count N t (exp x) - (N:ℝ)^2 * clipped t x| ≤
      5*(N+(t:ℝ)/4)*2^(t+1) := by
  have h := (test_clip (show 0≤N*exp x by positivity)).table N t
  simp only [clip_scale,average_scale,split_sum] at h
  rw [mul_assoc 5]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum (fun w _ => min_le_left _ _)).trans (lineEnd_le N t)

variable {N : ℕ → ℕ} {K b : ℝ}

theorem Fits.mass_error (p : Fits N) :
    Tendsto (fun t : ℕ => 5*(N t+(t:ℝ)/4)*2^(t+1) / ((N t:ℝ)^2*t)) atTop (𝓝 0) := by
  have l := (p.small.const_mul 20).add (p.extra.const_mul 5)
  rw [mul_zero,mul_zero,add_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
  · exact Eventually.of_forall fun t => by positivity
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t a c
  have u : width t ≤ 2*t := by
    have h : 1≤(t:ℝ) := by exact_mod_cast c
    apply le_of_sq_le_sq _ (by positivity)
    rw [width_sq]
    nlinarith
  have z := width_pos t
  have r : 2^t / ((N t:ℝ)*t) ≤ 2 * (2^t / (N t*width t)) := by
    field_simp
    simpa only [mul_comm] using u
  have h : (1:ℝ) ≤ t := by exact_mod_cast c
  have v : 2^t / (N t:ℝ)^2 ≤ t*2^t/(N t:ℝ)^2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_left (by positivity) h
  calc
    _ = 10 * (2^t / ((N t:ℝ)*t)) + (5/2)*(2^t/(N t:ℝ)^2) := by
      rw [pow_succ]
      field_simp
      ring
    _ ≤ _ := by linarith [show 0 ≤ 2^t/(N t:ℝ)^2 by positivity]

theorem Fits.mass_transfer (p : Fits N) {A B : ℕ → ℝ} {c : ℝ}
    (e : ∀ t, |A t-(N t:ℝ)^2 * B t| ≤ 5 * (N t+(t:ℝ)/4) * 2^(t+1))
    (l : Tendsto (fun t : ℕ => B t / t) atTop (𝓝 c)) :
    Tendsto (fun t : ℕ => A t / ((N t:ℝ)^2*t)) atTop (𝓝 c) := by
  have h : Tendsto (fun t : ℕ => A t / ((N t:ℝ)^2*t) - B t/t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ p.mass_error
    filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t a b
    rw [Real.norm_eq_abs,show A t / ((N t:ℝ)^2*t) - B t/t =
      (A t-(N t:ℝ)^2*B t)/((N t:ℝ)^2*t) by field_simp, abs_div,
      abs_of_pos (show 0 < (N t:ℝ)^2*t by positivity)]
    exact div_le_div_of_nonneg_right (e t) (by positivity)
  simpa only [sub_add_cancel,zero_add] using h.add l

theorem Fits.sum_limit (p : Fits N) (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun t : ℕ => heightSum (N t) t / ((N t:ℝ)^2*t)) atTop (𝓝 (speed*K)) := by
  apply p.mass_transfer (B:=fun t => square t/2) _ (half_square_limit l)
  intro t
  rw [show (N t:ℝ)^2*(square t/2) = (N t:ℝ)^2/2*square t by ring]
  exact height_error _ _

theorem Fits.negligible (p : Fits N) (x : ℕ → ℝ) :
    Tendsto (fun t : ℕ => scaledCount (N t) t (x t)/t) atTop (𝓝 0) := by
  have z : Tendsto (fun t : ℕ => area t (x t)/t) atTop (𝓝 0) := by
    apply squeeze_zero _ _ (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ))
    · exact fun t => div_nonneg (area_front.range _ _).1 (by positivity)
    exact fun t => div_le_div_of_nonneg_right (area_front.range _ _).2 (by positivity)
  have e := (p.error x).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [sub_div,sub_add_cancel,zero_add] using e.add z

theorem Fits.lower_limit (p : Fits N) (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (h : 0≤b) :
    Tendsto (fun t : ℕ => lowerSum (N t) t (b*t) / ((N t:ℝ)^2*t))
      atTop (𝓝 (min b speed*K)) := by
  have a := p.mass_transfer
    (A:=fun t => lowerSum (N t) t (b*t)+N t*exp (b*t)*count (N t) t (exp (b*t)))
    (B:=fun t => clipped t (b*t)) (fun t => lower_error _ _ _) (clipped_limit l h)
  have k := a.sub (p.negligible (fun t => b*t))
  rw [sub_zero] at k
  apply k.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t u v
  rw [scaledCount]
  field_simp
  ring

/-- Weight every different state by its height. The fraction of
the total below $N e^{bt}$ tends to $\min(b,\gamma)/\gamma$.
The conclusion has no unknown constant. -/
theorem Fits.uniform (p : Fits N) (h : 0≤b) :
    Tendsto (fun t : ℕ => lowerSum (N t) t (b*t) / heightSum (N t) t)
      atTop (𝓝 (min b speed/speed)) := by
  obtain ⟨L,a,_,l,_⟩ := Tilt.positive_tails
  have d : 0<L := by linarith
  have s := speed_pos
  have q := (p.lower_limit l h).div (p.sum_limit l) (by positivity)
  rw [mul_div_mul_right _ _ d.ne'] at q
  apply q.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t u v
  rw [Pi.div_apply,div_div_div_cancel_right₀ (by positivity : (N t:ℝ)^2*t≠0)]

theorem half_height :
    Tendsto (fun t : ℕ => lowerSum (2^t) t (speed/2*t) / heightSum (2^t) t)
      atTop (𝓝 (1/2)) := by
  have p := speed_pos
  have a := dyadic.uniform (show 0≤speed/2 by positivity)
  rwa [min_eq_left (by linarith : speed/2≤speed),show speed/2/speed=1/2 by field_simp] at a

end CollatzAnalysis.Table
