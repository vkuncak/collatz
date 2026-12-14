import CollatzAnalysis.ClippedProfile

/-!
# A uniform law on the log-height axis

Look at the clipped sum between log heights $at$ and $bt$.
We remove a strip of width $(t+1)^{3/4}$ at each end.
This changes the clipped sum by little after division by $t$.
The mean value theorem now samples the scaled count at a
single point in the remaining interval. Below the dividing
line every such sample tends to $K$, and above it to zero.

This proof needs only the two off-center estimates. It does
not use the normal transition or the binomial midpoint.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

noncomputable def buffer (t : ℕ) := (shortPart t:ℝ)

theorem buffer_pos (t : ℕ) : 0≤buffer t := Nat.cast_nonneg _

theorem buffer_top : Tendsto buffer atTop atTop := by
  apply (shortPart_large.atTop_mul_atTop₀ width_top).congr'
  filter_upwards with t
  exact div_mul_cancel₀ _ (width_pos t).ne'

theorem buffer_small : Tendsto (fun t : ℕ => buffer t / t) atTop (𝓝 0) := by
  have a : Tendsto (fun t : ℕ => (1:ℝ)/t) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  have b := shortPart_small.mul (a.const_add 1)
  rw [zero_mul] at b
  apply b.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t h
  unfold buffer
  field_simp

theorem buffer_clear {a b : ℝ} (p : a<b) :
    ∀ᶠ t : ℕ in atTop, a*t+buffer t ≤ b*t-buffer t := by
  have l := buffer_small.const_mul 2
  rw [mul_zero] at l
  filter_upwards [eventually_gt_atTop (0:ℕ),l.eventually (gt_mem_nhds (sub_pos.mpr p))] with t h e
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at e
  linarith

variable {a b K : ℝ}

theorem segment (p : a<b)
    (l : ∀ x : ℕ → ℝ, (∀ᶠ t in atTop, a*t+buffer t ≤ x t ∧ x t ≤ b*t-buffer t) →
      Tendsto (fun t => area t (x t)) atTop (𝓝 K)) :
    Tendsto (fun t : ℕ => (clipped t (b*t)-clipped t (a*t))/t) atTop (𝓝 ((b-a)*K)) := by
  choose x hx using fun t : ℕ => between t (a*t+buffer t) (b*t-buffer t)
  have w := buffer_clear p
  have u := l x (w.mono (fun t h => ⟨(hx t h).1,(hx t h).2.1⟩))
  have e : Tendsto (fun t : ℕ => (clipped t (b*t)-clipped t (a*t))/t -
      (b-a)*area t (x t)) atTop (𝓝 0) := by
    have v := buffer_small.const_mul 2
    rw [mul_zero] at v
    apply squeeze_zero_norm' _ v
    filter_upwards [eventually_gt_atTop (0:ℕ),w] with t r h
    rw [Real.norm_eq_abs,abs_le]
    have one := clipped_change t (le_add_of_nonneg_right (a:=a*t) (buffer_pos t))
    have two := clipped_change t (sub_le_self (b*t) (buffer_pos t))
    have m := (hx t h).2.2
    have g := mul_le_mul_of_nonneg_left (area_front.range t (x t)).2 (buffer_pos t)
    have j := mul_nonneg (buffer_pos t) (area_front.range t (x t)).1
    constructor <;> field_simp <;>
      simp only [mul_comm (t:ℝ) b,mul_comm (t:ℝ) a] <;> linarith
  simpa only [sub_add_cancel,zero_add] using e.add (u.const_mul (b-a))

theorem before (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) (p : 0 < b) (e : b≤speed) :
    Tendsto (fun t : ℕ => (clipped t (b*t)-clipped t 0)/t) atTop (𝓝 (b*K)) := by
  have d : ∀ x : ℕ → ℝ, (∀ᶠ t in atTop, (0:ℝ)*t+buffer t ≤ x t ∧ x t ≤ b*t-buffer t) →
      Tendsto (fun t => area t (x t)) atTop (𝓝 K) := by
    intro x h
    have g : Tendsto x atTop atTop := by
      apply tendsto_atTop_mono' _ _ buffer_top
      filter_upwards [h] with t z
      linarith [z.1]
    apply area_front.under _ (l.comp (tendsto_exp_atTop.comp g))
    unfold Ahead
    apply tendsto_atTop_mono' _ _ shortPart_large
    filter_upwards [h] with t z
    apply div_le_div_of_nonneg_right _ (width_pos t).le
    change buffer t ≤ speed*t - x t
    linarith [z.2,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) t)]
  simpa only [zero_mul,sub_zero] using segment p d

theorem after (p : speed < b) :
    Tendsto (fun t : ℕ => (clipped t (b*t)-clipped t (speed*t))/t) atTop (𝓝 0) := by
  rw [← mul_zero (b-speed)]
  apply segment p
  intro x h
  apply area_front.over
  unfold Ahead
  apply tendsto_atTop_mono' _ _ shortPart_large
  filter_upwards [h] with t z
  apply div_le_div_of_nonneg_right _ (width_pos t).le
  change buffer t ≤ x t - speed*t
  linarith [z.1]

theorem initial_zero :
    Tendsto (fun t : ℕ => clipped t 0/t) atTop (𝓝 0) := by
  apply squeeze_zero _ _ (tendsto_natCast_atTop_atTop.const_div_atTop (2:ℝ))
  · exact fun t => div_nonneg (clipped_bound t (le_refl 0)).1 (by positivity)
  intro t
  exact div_le_div_of_nonneg_right (by simpa using (clipped_bound t (le_refl 0)).2)
    (by positivity)

theorem clipped_limit (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) (p : 0≤b) :
    Tendsto (fun t : ℕ => clipped t (b*t)/t) atTop (𝓝 (min b speed*K)) := by
  have low (c : ℝ) (u : 0<c) (v : c≤speed) :
      Tendsto (fun t : ℕ => clipped t (c*t)/t) atTop (𝓝 (c*K)) := by
    simpa only [sub_div,sub_add_cancel,add_zero] using (before l u v).add initial_zero
  rcases le_or_gt b speed with a | a
  · rw [min_eq_left a]
    rcases p.eq_or_lt with rfl|e
    · simpa only [zero_mul] using initial_zero
    exact low b e a
  rw [min_eq_right a.le]
  simpa only [sub_div,sub_add_cancel,zero_add] using (after a).add (low speed speed_pos le_rfl)

theorem half_square_limit (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun t : ℕ => (square t/2)/t) atTop (𝓝 (speed*K)) := by
  have b : speed ≤ log (3/2) := by
    unfold speed; linarith [log_pos (by norm_num : (1:ℝ)<3/2),log_pos (by norm_num : (1:ℝ)<2)]
  simpa only [min_eq_right b,clipped_final] using clipped_limit l (speed_pos.le.trans b)

theorem square_limit (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun t : ℕ => square t/t) atTop (𝓝 (2*speed*K)) := by
  have a := (half_square_limit l).const_mul 2
  rw [← mul_assoc] at a
  exact a.congr (fun _ => by ring)

end CollatzAnalysis.Table
