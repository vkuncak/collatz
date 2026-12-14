import CollatzAnalysis.EarlierTable

/-!
# When the entries at the center are first seen

Keep the same population and height when changing the deadline.
The fraction already present in the shorter table is exactly
the tail of the number of unused steps at first discovery.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

noncomputable def scaledLag (t i : ℕ) := ((t:ℝ)-i)/width t

noncomputable def observed (N t i : ℕ) :=
  (count N i (exp (speed*t)):ℝ) / count N t (exp (speed*t))

variable {N i t : ℕ → ℕ} {a K q : ℝ}

theorem gap_width (top : Tendsto t atTop atTop)
    (h : Tendsto (fun n => scaledLag (t n) (i n)) atTop (𝓝 a)) :
    Tendsto (fun n => ((i n:ℝ)+1)/((t n:ℝ)+1)) atTop (𝓝 1) := by
  have r := (h.mul ((width_top.comp top).const_div_atTop 1)).const_sub 1
  rw [mul_zero,sub_zero] at r
  apply r.congr'
  filter_upwards with n
  change 1-scaledLag (t n) (i n)*(1/width (t n)) = _
  rw [scaledLag,div_mul_div_comm,mul_one,← sq,width_sq]
  field_simp
  ring

theorem gap_clock (top : Tendsto t atTop atTop)
    (h : Tendsto (fun n => scaledLag (t n) (i n)) atTop (𝓝 a)) :
    Tendsto i atTop atTop := by
  have ht : Tendsto (fun n => (t n:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp top).atTop_add tendsto_const_nhds
  have u := ht.atTop_mul_pos zero_lt_one (gap_width top h)
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  apply (u.atTop_add (tendsto_const_nhds (x:=(-1:ℝ)))).congr'
  filter_upwards with n
  field_simp
  ring

theorem gap_shift (top : Tendsto t atTop atTop)
    (h : Tendsto (fun n => scaledLag (t n) (i n)) atTop (𝓝 a)) :
    Tendsto (fun n => (speed*t n-speed*i n)/width (i n)) atTop (𝓝 (speed*a)) := by
  have r := (gap_width top h).sqrt.inv₀ (by norm_num)
  rw [sqrt_one,inv_one] at r
  have v := (h.mul r).const_mul speed
  rw [mul_one] at v
  apply v.congr'
  filter_upwards with n
  rw [scaledLag,sqrt_div (by positivity),inv_div]
  change speed * (((t n:ℝ)-i n)/width (t n) * (width (t n) / width (i n))) = _
  have w := width_pos (t n)
  have u := width_pos (i n)
  field_simp

theorem gap_large (h : Tendsto (fun n => scaledLag (t n) (i n)) atTop atTop)
    (le : ∀ᶠ n in atTop, i n≤t n) :
    Ahead atTop i (fun n => speed*t n - speed*i n) := by
  apply tendsto_atTop_mono' _ _ ((tendsto_const_nhds (x:=speed)).pos_mul_atTop speed_pos h)
  filter_upwards [le] with n e
  have a : (i n:ℝ)≤t n := by exact_mod_cast e
  have u : width (i n)≤width (t n) := sqrt_le_sqrt (by linarith)
  change speed * scaledLag (t n) (i n) ≤ _ / width (i n)
  rw [scaledLag,← mul_div_assoc,← mul_sub]
  exact div_le_div_of_nonneg_left (mul_nonneg speed_pos.le (sub_nonneg.mpr a))
    (width_pos _) u

theorem observed_eq {M : ℕ} (p : 0<M) (t i : ℕ) :
    observed M t i = scaledCount M i (speed*t) / scaledCount M t (speed*t) := by
  rw [observed,scaledCount,scaledCount,mul_div_mul_left _ _ (exp_pos _).ne',
    div_div_div_cancel_right₀ (by positivity)]

theorem Fits.observed_limit (p : Fits N) (top : Tendsto t atTop atTop)
    (le : ∀ᶠ n in atTop, i n ≤ t n)
    (h : Tendsto (fun n => scaledLag (t n) (i n)) atTop (𝓝 a))
    (cl : BinomialLimit (speed*a) q) :
    Tendsto (fun n => observed (N (t n)) (t n) (i n)) atTop (𝓝 (2*q)) := by
  obtain ⟨L,b,_,l,_⟩ := central_unconditional
  have v : 0<L := by linarith
  have full := table_midpoint p l (x:=fun n => speed*n)
    (by simp only [sub_self,zero_div]; exact tendsto_const_nhds)
  have early := p.at_time top le (gap_clock top h) l cl
    (x:=fun n => speed*t n) (gap_shift top h)
  have y := early.div (full.comp top) (by positivity)
  rw [show L*q/(L/2)=2*q by field_simp] at y
  apply y.congr'
  filter_upwards [top.eventually p.pos] with n u
  exact (observed_eq u _ _).symm

theorem Fits.negligible_lag (p : Fits N) (top : Tendsto t atTop atTop)
    (le : ∀ᶠ n in atTop, i n ≤ t n)
    (h : Tendsto (fun n => scaledLag (t n) (i n)) atTop (𝓝 0)) :
    Tendsto (fun n => observed (N (t n)) (t n) (i n)) atTop (𝓝 1) := by
  have l := p.observed_limit top le h (q:=1/2) (by rw [mul_zero]; exact binomial_midpoint)
  norm_num at l
  exact l

theorem Fits.large_lag (p : Fits N) (top : Tendsto t atTop atTop)
    (le : ∀ᶠ n in atTop, i n ≤ t n)
    (h : Tendsto (fun n => scaledLag (t n) (i n)) atTop atTop) :
    Tendsto (fun n => observed (N (t n)) (t n) (i n)) atTop (𝓝 0) := by
  obtain ⟨L,b,_,l,_⟩ := central_unconditional
  have v : 0<L := by linarith
  have full := table_midpoint p l (x:=fun n => speed*n)
    (by simp only [sub_self,zero_div]; exact tendsto_const_nhds)
  have early := p.too_soon top le (x:=fun n => speed*t n) (gap_large h le)
  have y := early.div (full.comp top) (by positivity)
  rw [zero_div] at y
  apply y.congr'
  filter_upwards [top.eventually p.pos] with n u
  exact (observed_eq u _ _).symm

end CollatzAnalysis.Table
