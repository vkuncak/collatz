import CollatzAnalysis.ExactSlice

/-!
# What is first discovered in one step?

The increment of the mean square tends to a positive constant.
This is the weight of a single new layer divided by the square
of the cutoff, provided we have many starts per binary period.
The whole distribution of that weight follows the binomial
score comparison, uniformly in the threshold.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

/-- The column being added is t+1. The functions N and t need
not be strictly increasing or defined by a common formula. -/
structure Room (N t : ℕ → ℕ) : Prop where
  pos : ∀ᶠ i in atTop, 0 < N i
  time : Tendsto t atTop atTop
  small : Tendsto (fun i => (2:ℝ)^(t i)/(N i:ℝ)) atTop (𝓝 0)

variable {N t : ℕ → ℕ} {K q : ℝ}

theorem Room.error (p : Room N t) :
    Tendsto (fun i => 2*bill (N i) (t i+1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (by norm_num : (1:ℝ)<2)).comp p.time
  have a := h.add ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
    p.time |>.const_div_atTop 1)
  rw [zero_add] at a
  have b := (p.small.add (a.mul (p.small.pow 2))).const_mul 520
  rw [zero_mul,add_zero,mul_zero] at b
  apply b.congr'
  filter_upwards [p.pos] with i hi
  simp only [Function.comp_apply,bill,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  ring

theorem Room.addition (p : Room N t) (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun i => freshTotal (N i) (t i)/(N i:ℝ)^2) atTop (𝓝 (speed*K)) := by
  have h : Tendsto (fun i => freshTotal (N i) (t i)/(N i:ℝ)^2 - added (t i))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ p.error
    filter_upwards [p.pos] with i h
    rw [Real.norm_eq_abs]
    exact fresh_total_error h _
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h.add ((added_limit l).comp p.time)

theorem Room.raw (p : Room N t) (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x : ℝ,
      |freshBelow (N i) (t i) x/(N i:ℝ)^2 - added (t i) * (1-bin (t i) x)| < ε := by
  intro ε e
  have h := p.time.eventually (layer_uniform l (half_pos e))
  filter_upwards [p.pos,h,p.error.eventually (gt_mem_nhds (half_pos e))] with i g v r x
  have a := (fresh_below_error g (t i) x).trans_lt r
  have b := v x
  rw [abs_lt] at a b ⊢
  constructor <;> linarith

theorem Room.ratio (p : Room N t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x : ℝ,
      |freshBelow (N i) (t i) x / freshTotal (N i) (t i) - (1-bin (t i) x)| < ε := by
  intro ε e
  obtain ⟨L,a,_,l,_⟩ := Tilt.positive_tails
  have h := mul_pos speed_pos (show 0<L by linarith)
  have r := half_pos h
  have z := mul_pos e r
  have b := (p.addition l).eventually (lt_mem_nhds (half_lt_self h))
  have c := p.error.eventually (gt_mem_nhds (half_pos z))
  filter_upwards [p.pos,b,c,p.raw l _ (half_pos z)] with i g u v w x
  have d := (fresh_total_error g (t i)).trans_lt v
  have j := w x
  let s := 1-bin (t i) x
  have h0 : 0≤s := sub_nonneg.mpr (bin_cap ..)
  have h1 : s≤1 := sub_le_self _ (bin_nonneg ..)
  have m := (mul_le_of_le_one_right (abs_nonneg _) h1).trans_lt d
  rw [← abs_of_nonneg h0,← abs_mul] at m
  have a1 := mul_lt_mul_of_pos_left u e
  have a2 := r.trans u
  rw [← div_div_div_cancel_right₀ (show (N i:ℝ)^2 ≠ 0 by positivity)]
  change |freshBelow (N i) (t i) x / (N i:ℝ)^2 / (freshTotal (N i) (t i) / (N i:ℝ)^2) - s| < ε
  rw [div_sub' a2.ne',abs_div,abs_of_pos a2,div_lt_iff₀ a2]
  rw [abs_lt] at m j ⊢
  unfold s at *
  constructor <;> linarith

theorem Room.law (p : Room N t) {x : ℕ → ℝ}
    (b : Tendsto (fun i => bin (t i) (x i)) atTop (𝓝 q)) :
    Tendsto (fun i => freshBelow (N i) (t i) (x i)/freshTotal (N i) (t i))
      atTop (𝓝 (1-q)) := by
  have a : Tendsto
      (fun i => freshBelow (N i) (t i) (x i)/freshTotal (N i) (t i) - (1-bin (t i) (x i)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε h
    filter_upwards [p.ratio ε h] with i w
    simpa only [Real.dist_eq,sub_zero] using w (x i)
  simpa only [sub_add_cancel,zero_add] using a.add (b.const_sub 1)

theorem Room.center (p : Room N t) {x : ℕ → ℝ}
    (h : Tendsto (fun i => (x i-speed*t i)/width (t i)) atTop (𝓝 0)) :
    Tendsto (fun i => freshBelow (N i) (t i) (x i)/freshTotal (N i) (t i))
      atTop (𝓝 (1/2)) := by
  have a := p.law (binomial_midpoint t x p.time h)
  norm_num at a
  exact a

end CollatzAnalysis.Table
