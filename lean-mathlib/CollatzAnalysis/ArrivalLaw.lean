import CollatzAnalysis.MovingCut

/-!
# The joint distribution of height and discovery time

Choose each distinct value with probability proportional to
its height. Normalize the discovery time by the deadline.
For every long initial fraction of the time interval we get
the same limiting law of the fluctuations in log height.
The argument uses Cesàro averaging on the inverse side, and
a single geometric sum for the errors in the actual table.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset

/-- Only discoveries after the initial column. The height
at discovery step i+1 must be strictly below N exp(x i). -/
noncomputable def picked (N k : ℕ) (x : ℕ → ℝ) :=
  ∑ i ∈ range k, freshBelow N i (x i)

noncomputable def predicted (K : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  speed*K*(1-bin i (x i))

theorem prefix_error {N k t : ℕ} (p : 0<N) (le : k≤t) (K : ℝ) (x : ℕ → ℝ) :
    |picked N k x/(N:ℝ)^2 - ∑ i ∈ range k, predicted K x i| ≤ allError K N t := by
  rw [picked,Finset.sum_div,← Finset.sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
    (range_mono le) (fun _ _ _ => abs_nonneg _)).trans (moving_bound K p t x))

variable {N k : ℕ → ℕ} {K q a : ℝ} {x : ℕ → ℝ}

theorem Broad.total (p : Broad N) (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun t => (heightSum (N t) t:ℝ)/((N t:ℝ)^2*t)) atTop (𝓝 (speed*K)) := by
  have h : Tendsto (fun t => (heightSum (N t) t:ℝ)/((N t:ℝ)^2*t)-weight t/t)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ p.cost
    filter_upwards [p.pos] with t b
    rw [Real.norm_eq_abs, ← div_div,← sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) t)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have u := bill_full b t
    linarith [abs_nonneg ((heightSum (N t) t:ℝ)/(N t:ℝ)^2 - weight t)]
  simpa only [sub_add_cancel,zero_add] using h.add (show
    Tendsto (fun t : ℕ => weight t/t) atTop (𝓝 (speed*K)) from half_square_limit l)

theorem Broad.prefix (p : Broad N) (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (le : ∀ᶠ t in atTop, k t≤t) (top : Tendsto k atTop atTop)
    (frac : Tendsto (fun t => (k t:ℝ)/t) atTop (𝓝 a))
    (b : Tendsto (fun i => bin i (x i)) atTop (𝓝 q)) :
    Tendsto (fun t => picked (N t) (k t) x / ((N t:ℝ)^2*t))
      atTop (𝓝 (a*(speed*K*(1-q)))) := by
  have m : Tendsto (predicted K x) atTop (𝓝 (speed*K*(1-q))) :=
    (b.const_sub 1).const_mul _
  have v : Tendsto (fun t => (∑ i ∈ range (k t), predicted K x i)/(t:ℝ)) atTop
      (𝓝 (a*(speed*K*(1-q)))) := by
    apply (frac.mul (m.cesaro.comp top)).congr'
    filter_upwards [top.eventually (eventually_gt_atTop (0:ℕ)),eventually_gt_atTop (0:ℕ)]
      with t d z
    simp only [Function.comp_apply]
    field_simp
  have d : Tendsto (fun t => picked (N t) (k t) x / ((N t:ℝ)^2*t) -
      (∑ i ∈ range (k t), predicted K x i)/(t:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (p.budget l)
    filter_upwards [p.pos,le] with t u r
    rw [Real.norm_eq_abs,← div_div,← sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) t)]
    exact div_le_div_of_nonneg_right (prefix_error u r ..) (by positivity)
  simpa only [sub_add_cancel,zero_add] using d.add v

theorem Broad.joint (p : Broad N)
    (le : ∀ᶠ t in atTop, k t≤t) (top : Tendsto k atTop atTop)
    (frac : Tendsto (fun t => (k t:ℝ)/t) atTop (𝓝 a))
    (b : Tendsto (fun i => bin i (x i)) atTop (𝓝 q)) :
    Tendsto (fun t => picked (N t) (k t) x / heightSum (N t) t)
      atTop (𝓝 (a*(1-q))) := by
  obtain ⟨L,h,_,l,_⟩ := Tilt.positive_tails
  have z1 := speed_pos
  have z := mul_pos speed_pos (show 0<L by linarith)
  have f := (p.prefix l le top frac b).div (p.total l) z.ne'
  rw [show a*(speed*L*(1-q))/(speed*L) = a*(1-q) by field_simp] at f
  apply f.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t g r
  rw [Pi.div_apply,div_div_div_cancel_right₀ (show (N t:ℝ)^2 *t ≠ 0 by positivity)]

theorem Broad.mid (p : Broad N) (le : ∀ᶠ t in atTop, k t≤t) (top : Tendsto k atTop atTop)
    (frac : Tendsto (fun t => (k t:ℝ)/t) atTop (𝓝 a)) :
    Tendsto (fun t => picked (N t) (k t) (fun i => speed*(i+1:ℕ)) / heightSum (N t) t)
      atTop (𝓝 (a/2)) := by
  have e : Tendsto (fun i : ℕ => (speed*(i+1:ℕ)-speed*i)/width i) atTop (𝓝 0) := by
    apply (width_top.const_div_atTop speed).congr
    intro i
    push_cast
    ring
  have f := p.joint (x:=fun i => speed*(i+1:ℕ)) le top frac
    (binomial_midpoint id (fun i => speed*(i+1:ℕ)) tendsto_id e)
  rwa [show a*(1-1/2)=a/2 by ring] at f

theorem Broad.discovery (p : Broad N)
    (le : ∀ᶠ t in atTop, k t≤t) (top : Tendsto k atTop atTop)
    (frac : Tendsto (fun t => (k t:ℝ)/t) atTop (𝓝 a)) :
    Tendsto (fun t => (heightSum (N t) (k t):ℝ) / heightSum (N t) t)
      atTop (𝓝 a) := by
  obtain ⟨L,h,_,l,_⟩ := Tilt.positive_tails
  have z := mul_pos speed_pos (show 0<L by linarith)
  have v : Tendsto (fun t => weight (k t)/(t:ℝ)) atTop (𝓝 (a*(speed*L))) := by
    apply (frac.mul ((half_square_limit l).comp top)).congr'
    filter_upwards [top.eventually (eventually_gt_atTop (0:ℕ)),eventually_gt_atTop (0:ℕ)]
      with t b u
    simp only [Function.comp_apply,weight]
    field_simp
  have d : Tendsto (fun t => (heightSum (N t) (k t):ℝ)/((N t:ℝ)^2*t)-weight (k t)/t)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ p.cost
    filter_upwards [p.pos,le] with t b r
    rw [Real.norm_eq_abs,← div_div,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) t)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have u := (bill_full b (k t)).trans (bill_mono _ r)
    exact u.trans (le_mul_of_one_le_left ((abs_nonneg _).trans u) (by norm_num))
  have f := (d.add v).div (p.total l) z.ne'
  simp only [sub_add_cancel,zero_add,mul_div_cancel_right₀ a z.ne'] at f
  apply f.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t g r
  rw [Pi.div_apply,div_div_div_cancel_right₀ (show (N t:ℝ)^2*t≠0 by positivity)]

end CollatzAnalysis.Table
