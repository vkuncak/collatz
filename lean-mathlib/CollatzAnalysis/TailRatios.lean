import CollatzAnalysis.HeightGap
import CollatzAnalysis.UnusedSteps
import CollatzAnalysis.CenterRamp

/-!
# Divide both sums by one walk occupation time

The probability of clearing the height at step $i$ is used
twice. It estimates the scaled count through step $i$, and
it estimates the proportion of the next layer's weight above
the height. The common normalizer is the sum of those
probabilities.

A bounded triangular array gives a regular averaging method
when its row sums grow without bound. This elementary form of
the Toeplitz lemma applies to the layer weights.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits

theorem row_average {b : ℕ → ℕ → ℝ} {u : ℕ → ℝ} {c : ℝ}
    (nn : ∀ t i, 0≤b t i) (cap : ∀ t i, b t i≤1)
    (top : Tendsto (fun t => ∑ i ∈ range t, b t i) atTop atTop)
    (l : Tendsto u atTop (𝓝 c)) :
    Tendsto (fun t => (∑ i ∈ range t, u i*b t i)/(∑ i ∈ range t, b t i))
      atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε p
  obtain ⟨m,h⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp l) _ (half_pos p))
  let v (i : ℕ) := |u i-c|
  have z := top.const_div_atTop (∑ i ∈ range m, v i)
  filter_upwards [top.eventually (eventually_gt_atTop 0),
    z.eventually (gt_mem_nhds (half_pos p))] with t a d
  have w : (∑ i ∈ range t, |u i*b t i-c*b t i|) ≤
      ∑ i ∈ range t, ((if i<m then v i else 0)+(ε/2)*b t i) := by
    apply sum_le_sum
    intro i _
    rw [← sub_mul,abs_mul,abs_of_nonneg (nn t i)]
    split
    · exact (mul_le_of_le_one_right (abs_nonneg _) (cap t i)).trans
        (le_add_of_nonneg_right (mul_nonneg (half_pos p).le (nn ..)))
    next r =>
      rw [zero_add]
      have q := h i (le_of_not_gt r)
      rw [Real.dist_eq] at q
      exact mul_le_mul_of_nonneg_right q.le (nn ..)
  rw [sum_add_distrib,← sum_filter,← mul_sum] at w
  have y : ∑ i ∈ (range t).filter (fun i => i<m), v i ≤ ∑ i ∈ range m, v i := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    exact fun _ _ _ => abs_nonneg _
  rw [Real.dist_eq,div_sub' a.ne',mul_comm _ c,abs_div,abs_of_pos a,div_lt_iff₀ a,
    mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans_lt
  have j := (div_lt_iff₀ a).mp d
  linarith only [y,w,j]

theorem center_occupation {L : ℝ} (m : Tendsto Near.peak atTop (𝓝 L)) :
    Tendsto (fun t => occupation t (speed*t)/width t) atTop (𝓝 (scaleAt L/speed)) := by
  have u : Tendsto (fun t => (excessAt t t-speed*occupation t (speed*t))/width t)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (width_top.const_div_atTop 2)
    filter_upwards with t
    have h := ramp_tally t (speed*t)
    rw [show ramp (speed*t)=0 from max_eq_right (neg_nonpos.mpr
      (mul_nonneg speed_pos.le (by positivity))),sub_zero] at h
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (width_pos t),excessAt,occupation,abs_of_nonneg h.1]
    exact div_le_div_of_nonneg_right h.2 (width_pos t).le
  have b := ((center_ramp m).sub u).div_const speed
  rw [sub_zero] at b
  apply b.congr'
  filter_upwards with t
  rw [← sub_div,sub_sub_cancel,mul_div_assoc,mul_div_cancel_left₀ _ speed_pos.ne']

/-- The comparison walk spends at least square-root order
time above the requested height in expectation. -/
def EnoughTime (x : ℕ → ℝ) : Prop :=
  ∃ b : ℝ, 0<b ∧ ∀ᶠ t in atTop, b*width t ≤ occupation t (x t)

variable {N : ℕ → ℕ} {x : ℕ → ℝ} {K : ℝ}

theorem enough_below (u : ∀ᶠ t in atTop, x t≤speed*t) : EnoughTime x := by
  obtain ⟨L,h,m⟩ := Near.peak_tends
  have d := div_pos (scaleAt_pos h) speed_pos
  refine ⟨_,half_pos d,?_⟩
  filter_upwards [u,(center_occupation m).eventually (lt_mem_nhds (half_lt_self d))] with t v b
  apply ((lt_div_iff₀ (width_pos t)).mp b).le.trans
  exact sum_le_sum (fun i _ => bin_dec i v)

theorem EnoughTime.top (h : EnoughTime x) :
    Tendsto (fun t => occupation t (x t)) atTop atTop := by
  obtain ⟨_,b,u⟩ := h
  exact tendsto_atTop_mono' _ u (width_top.const_mul_atTop b)

theorem EnoughTime.small (h : EnoughTime x) {z : ℕ → ℝ}
    (d : Tendsto (fun t => z t/width t) atTop (𝓝 0)) :
    Tendsto (fun t => z t/occupation t (x t)) atTop (𝓝 0) := by
  obtain ⟨c,b,u⟩ := h
  have v := d.abs.div_const c
  rw [abs_zero,zero_div] at v
  apply squeeze_zero_norm' _ v
  filter_upwards [u] with t q
  have w := width_pos t
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (occupation_pos ..),
    abs_div,abs_of_pos w,div_div,mul_comm _ c]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) q

theorem weighted_ratio (h : EnoughTime x)
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun t => weightedTail t (x t)/occupation t (x t)) atTop (𝓝 (speed*K)) :=
  row_average (b:=fun t i => bin i (x t)) (fun _ _ => bin_nonneg ..)
    (fun _ _ => bin_cap ..) h.top (added_limit l)

theorem Fits.upper_ratio (p : Fits N) (h : EnoughTime x)
    (pos : ∀ᶠ t in atTop, 0≤x t)
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun t => upperSum (N t) t (x t)/(N t:ℝ)^2/occupation t (x t))
      atTop (𝓝 (speed*K)) := by
  have v := (h.small (p.weighted pos)).add (weighted_ratio h l)
  rw [zero_add] at v
  apply v.congr'
  filter_upwards with t
  rw [← add_div,sub_add_cancel]

theorem Fits.unused_ratio (p : Fits N) (h : EnoughTime x)
    (top : Tendsto x atTop atTop)
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun t => timeStock (N t) t (x t)/occupation t (x t)) atTop (𝓝 K) := by
  have g : Tendsto (fun t => scaled (x t)) atTop (𝓝 K) :=
    (l.comp tendsto_exp_atTop).comp top
  have v := (h.small (p.time_sum x)).add g
  rw [zero_add] at v
  apply v.congr'
  filter_upwards [h.top.eventually (eventually_gt_atTop 0)] with t b
  field_simp
  ring

/-!
## Cancel the common denominator

Each entry is counted once. In the denominator it gets
$t-j$ units of time when it first appeared at step $j$.
The height in front of that sum is the cutoff, not the
value of the individual entry.
-/

theorem Fits.height_time (p : Fits N) (top : Tendsto x atTop atTop) (h : EnoughTime x) :
    Tendsto (fun t => upperSum (N t) t (x t) /
        (N t * exp (x t) * unusedSum (N t) t (exp (x t))))
      atTop (𝓝 speed) := by
  obtain ⟨L,v,_,l,_⟩ := central_unconditional
  have b : 0<L := by linarith
  have q := p.upper_ratio h (top.eventually (eventually_ge_atTop 0)) l
  have r := q.div (p.unused_ratio h top l) b.ne'
  rw [mul_div_cancel_right₀ _ b.ne'] at r
  apply r.congr'
  filter_upwards [p.pos,h.top.eventually (eventually_gt_atTop 0)] with t u a
  rw [Pi.div_apply,div_div_div_cancel_right₀ a.ne',timeStock,div_div]
  congr 1
  field_simp

theorem Fits.through_center (p : Fits N) (top : Tendsto x atTop atTop)
    (u : ∀ᶠ t in atTop, x t≤speed*t) :
    Tendsto (fun t => upperSum (N t) t (x t) /
        (N t * exp (x t) * unusedSum (N t) t (exp (x t))))
      atTop (𝓝 speed) := p.height_time top (enough_below u)

end CollatzAnalysis.Table
