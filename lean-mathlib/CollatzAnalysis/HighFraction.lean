import CollatzAnalysis.CenterTime
import CollatzAnalysis.MidColumn

/-!
# Raising the height by a fixed factor

The population stays below 256^n. The high part starts at
432^n. Multiply this height by a real factor b>0 and stop
at any chosen column i≤8n. We divide by the count above
the original threshold in the full table throughout.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset

noncomputable def over (b : ℝ) (n i : ℕ) :=
  (destinations (256^n) i).filter fun y : ℕ => b*432^n ≤ (y:ℝ)

theorem over_one (n : ℕ) : over 1 n (8*n)=large n := by
  ext
  simp [over,large,sample]
  norm_cast
  exact fun _ => Iff.rfl

theorem over_count {b : ℝ} (p : 0<b) (n i : ℕ) :
    count (2^(8*n)) i (exp (speed*(4*n:ℕ)+log b))=(over b n i).card := by
  rw [eight_start]
  unfold count over
  congr 2
  ext y
  rw [exp_add,exp_log p,← mul_assoc,halfway_cut,mul_comm (432^n:ℝ)]

theorem over_scale {b : ℝ} (p : 0<b) (n i : ℕ) :
    scaledCount (2^(8*n)) i (speed*(4*n:ℕ)+log b) =
      b*((over b n i).card*((27:ℝ)/4096)^n) := by
  rw [scaledCount,over_count p,exp_add,exp_log p,eight_start,central_exp]
  push_cast
  rw [show (4096:ℝ)=16*256 by norm_num,div_pow,mul_pow]
  ring

variable {K b q z : ℝ} {i : ℕ → ℕ}

theorem half_shift (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) (u : ℝ) :
    Tendsto (fun t : ℕ => scaledCount (2^t) t (speed/2*t+u)) atTop (𝓝 K) := by
  have a := speed_pos
  apply dyadic.below l ((tendsto_natCast_atTop_atTop.const_mul_atTop
    (by positivity : 0<speed/2)).atTop_add (tendsto_const_nhds (x:=u)))
  have h := (width_top.const_mul_atTop (by positivity : 0<speed/2)).atTop_add
    (width_top.const_div_atTop (-(speed/2+u)))
  apply h.congr'
  filter_upwards with t
  change speed/2*width t+_ = _/width t
  have p := width_pos t
  field_simp
  linear_combination speed * width_sq t

theorem over_all {b : ℝ} (p : 0<b) (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun n => (over b n (8*n)).card*((27:ℝ)/4096)^n) atTop (𝓝 (K/b)) := by
  apply ((half_shift l (log b)).comp eight_top |>.div_const b).congr'
  filter_upwards with n
  simp only [Function.comp_apply,show speed/2*(8*n:ℕ) = speed*(4*n:ℕ) by push_cast;ring,
    over_scale p,mul_div_cancel_left₀ _ p.ne']

theorem over_at (p : 0<b) (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (time : Tendsto i atTop atTop) (le : ∀ᶠ n in atTop, i n≤8*n)
    (h : Tendsto (fun n => (speed*(4*n:ℕ)-speed*i n)/width (i n)) atTop (𝓝 z))
    (cl : BinomialLimit z q) :
    Tendsto (fun n => (over b n (i n)).card*((27:ℝ)/4096)^n) atTop (𝓝 (K*q/b)) := by
  have a : Tendsto (fun n => (speed*(4*n:ℕ)+log b-speed*i n)/width (i n)) atTop (𝓝 z) := by
    have g := h.add ((width_top.comp time).const_div_atTop (log b))
    rw [add_zero] at g
    apply g.congr'
    filter_upwards with n
    simp only [Function.comp_apply]
    ring
  have v := dyadic.at_time eight_top le time l cl (x:=fun n => speed*(4*n:ℕ)+log b) a
  apply (v.div_const b).congr'
  filter_upwards with n
  rw [over_scale p,mul_div_cancel_left₀ _ p.ne']

theorem over_ratio (p : 0<b) :
    Tendsto (fun n => ((over b n (8*n)).card:ℝ)/(large n).card) atTop (𝓝 (1/b)) := by
  obtain ⟨L,a,_,l,_⟩ := central_unconditional
  have lp : 0<L := by linarith
  have y := (over_all p l).div (large_count l) lp.ne'
  rw [show L/b/L=1/b by field_simp] at y
  apply y.congr'
  filter_upwards with n
  exact mul_div_mul_right _ _ (by positivity : ((27:ℝ)/4096)^n≠0)

theorem over_ratio_at (p : 0<b) (time : Tendsto i atTop atTop) (le : ∀ᶠ n in atTop, i n≤8*n)
    (h : Tendsto (fun n => (speed*(4*n:ℕ)-speed*i n)/width (i n)) atTop (𝓝 z))
    (cl : BinomialLimit z q) :
    Tendsto (fun n => ((over b n (i n)).card:ℝ)/(large n).card) atTop (𝓝 (q/b)) := by
  obtain ⟨L,a,_,l,_⟩ := central_unconditional
  have lp : 0<L := by linarith
  have y := (over_at p l time le h cl).div (large_count l) lp.ne'
  rw [show L*q/b/L=q/b by field_simp] at y
  apply y.congr'
  filter_upwards with n
  exact mul_div_mul_right _ _ (by positivity : ((27:ℝ)/4096)^n≠0)

theorem early_count (p : 0<b) :
    Tendsto (fun n => ((over b n (4*n)).card:ℝ)/(large n).card) atTop (𝓝 (1/(2*b))) := by
  rw [← div_div]
  exact over_ratio_at p four_top (Eventually.of_forall fun _ => by omega)
    (by simp only [sub_self,zero_div]; exact tendsto_const_nhds) binomial_midpoint

end CollatzAnalysis.Table
