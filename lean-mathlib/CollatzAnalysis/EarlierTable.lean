import CollatzAnalysis.Reindex

/-!
# Reading the table before its deadline

The error of the finite comparison is nondecreasing in the
deadline. We may therefore move the observation time freely
in the table without changing the condition on the size of
the initial interval.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

theorem words_per_width : Monotone (fun t => (2:ℝ)^t/width t) := by
  apply monotone_nat_of_le_succ
  intro i
  have d : width (i+1) ≤ 2*width i := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (width_pos _).le)
    rw [width_sq,mul_pow,width_sq]
    push_cast
    linarith
  rw [div_le_div_iff₀ (width_pos i) (width_pos (i+1)),pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left d (by positivity)

theorem shorter {N i t : ℕ} (pos : 0<N) (le : i≤t) (x : ℝ) :
    |scaledCount N i x-area i x| ≤
      120*((2:ℝ)^t/(N*width t)) + 5*((t:ℝ)*2^t/N^2) := by
  apply (finite_count pos (exp_pos x).le i).trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · change (2:ℝ)^i/(N*width i) ≤ _
    rw [mul_comm (N:ℝ),← div_div,mul_comm (N:ℝ),← div_div]
    exact div_le_div_of_nonneg_right (words_per_width le) (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (by exact_mod_cast le) (pow_le_pow_right₀ (by norm_num) le)
    (by positivity) (by positivity)

variable {N i t : ℕ → ℕ} {x : ℕ → ℝ} {K z q : ℝ}

theorem Fits.earlier (p : Fits N) (top : Tendsto t atTop atTop)
    (e : ∀ᶠ n in atTop, i n ≤ t n)
    (l : Tendsto (fun t => area (i t) (x t)) atTop (𝓝 K)) :
    Tendsto (fun n => scaledCount (N (t n)) (i n) (x n)) atTop (𝓝 K) := by
  have h := (p.small.const_mul 120).add (p.extra.const_mul 5)
  rw [mul_zero,mul_zero,add_zero] at h
  have a : Tendsto (fun n => scaledCount (N (t n)) (i n) (x n) - area (i n) (x n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (h.comp top)
    filter_upwards [top.eventually p.pos,e] with n ht le
    rw [Real.norm_eq_abs]
    exact shorter ht le (x n)
  simpa only [sub_add_cancel,zero_add] using a.add l

theorem Fits.at_time (p : Fits N) (top : Tendsto t atTop atTop)
    (e : ∀ᶠ n in atTop, i n ≤ t n)
    (time : Tendsto i atTop atTop) (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (cl : BinomialLimit z q)
    (h : Tendsto (fun n => (x n-speed*i n)/width (i n)) atTop (𝓝 z)) :
    Tendsto (fun n => scaledCount (N (t n)) (i n) (x n)) atTop (𝓝 (K*q)) :=
  p.earlier top e (moving_profile l cl time h)

theorem Fits.too_soon (p : Fits N) (top : Tendsto t atTop atTop)
    (e : ∀ᶠ n in atTop, i n ≤ t n)
    (h : Ahead atTop i (fun n => x n-speed*i n)) :
    Tendsto (fun n => scaledCount (N (t n)) (i n) (x n)) atTop (𝓝 0) :=
  p.earlier top e (above_limits (x:=x) h).1

end CollatzAnalysis.Table
