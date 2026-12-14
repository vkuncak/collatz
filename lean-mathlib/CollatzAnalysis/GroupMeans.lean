import CollatzAnalysis.DyadicTally

/-!
# The means of the two groups

Normalize a group mean by the threshold 432^n. In the
early group the growth is of order √n. A sum of tail
counts gives the lower bound. Prediction error supplies
the upper bound. In the late group the normalized mean
divided by n tends to 8 times the speed.
-/

namespace CollatzAnalysis.Table

open Real Finset Filter Topology Visits

noncomputable def groupMean (n : ℕ) (A : Finset ℕ) :=
  tally A / (432^n*(A.card:ℝ))

theorem dyadic_bill (t : ℕ) : bill (2^t) t ≤ 260 := by
  have a : (t:ℝ)≤2^t := by exact_mod_cast (Nat.lt_two_pow_self (n:=t)).le
  rw [bill,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity : (2:ℝ)^t≠0),sq,
    mul_div_mul_right _ _ (by positivity : (2:ℝ)^t≠0)]
  linarith [(div_le_one (by positivity : (0:ℝ)<2^t)).mpr a]

theorem early_upper :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ,
      tally (over 1 n (4*n)) / ((256:ℝ)^n)^2 ≤ C*width (4*n) := by
  refine ⟨16*|added 0*allowance|+1040,by positivity,?_⟩
  intro n
  have b := distance_bound (by positivity : 0<256^n) (show 4*n≤8*n by omega)
  have d := dyadic_bill (8*n)
  rw [eight_start] at d
  push_cast at b
  have k : width (8*n) ≤ 2*width (4*n) := by
    apply le_of_sq_le_sq _ (by have := width_pos (4*n); positivity)
    rw [mul_pow,width_sq,width_sq]
    push_cast
    linarith
  have x := div_le_div_of_nonneg_right (early_bound n) (by positivity : 0≤((256:ℝ)^n)^2)
  apply (x.trans b).trans
  have u := mul_le_mul_of_nonneg_right (le_abs_self (added 0*allowance)) (width_pos (8*n)).le
  have v := mul_le_mul_of_nonneg_left k (abs_nonneg (added 0*allowance))
  linarith only [d,u,v,width_one (4*n)]

theorem group_scale {K : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    {A : ℕ → Finset ℕ}
    (h : Tendsto (fun n => ((A n).card:ℝ)/(large n).card) atTop (𝓝 (1/2))) :
    Tendsto (fun n => (432:ℝ)^n*(A n).card/((256:ℝ)^n)^2) atTop (𝓝 (K/2)) := by
  have y := h.mul (large_count l)
  rw [show 1/2*K=K/2 by ring] at y
  apply y.congr'
  filter_upwards [base_many] with n p
  rw [show (27:ℝ)/4096=432/256^2 by norm_num,div_pow,pow_right_comm]
  have a : ((large n).card:ℝ) ≠ 0 := by positivity
  field_simp

theorem group_mean_lower : ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
    c*width (4*n) ≤ groupMean n (over 1 n (4*n)) := by
  obtain ⟨c,p,h⟩ := early_lower
  refine ⟨c,p,?_⟩
  obtain ⟨L,v,_,l,_⟩ := central_unconditional
  have t := group_scale l equal_counts.1
  filter_upwards [h,t.eventually (lt_mem_nhds (show 0<L/2 by linarith))] with n a r
  have e : 0<(432:ℝ)^n*(over 1 n (4*n)).card :=
    (div_pos_iff_of_pos_right (by positivity : (0:ℝ)<((256:ℝ)^n)^2)).mp r
  rw [groupMean,le_div_iff₀ e,← mul_assoc]
  apply le_trans _ a
  have u := card_le_card (over_subset 1 n)
  rw [over_one] at u
  have := width_pos (4*n)
  gcongr

theorem group_mean_upper : ∃ C : ℝ, 0<C ∧ ∀ᶠ n in atTop,
    groupMean n (over 1 n (4*n)) ≤ C*width (4*n) := by
  obtain ⟨C,c,h⟩ := early_upper
  obtain ⟨L,v,_,l,_⟩ := central_unconditional
  have a := group_scale l equal_counts.1
  have v₀ : 0<L := by linarith
  refine ⟨C/(L/4),by positivity,?_⟩
  filter_upwards [a.eventually (lt_mem_nhds (show L/4<L/2 by linarith))] with n e
  change L/4 < _ at e
  have z := div_le_div₀ (mul_nonneg c.le (width_pos _).le) (h n)
    (by positivity : (0:ℝ)<L/4) e.le
  rw [div_div_div_cancel_right₀ (by positivity : ((256:ℝ)^n)^2≠0),
    mul_div_right_comm] at z
  exact z

theorem early_mean :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n in atTop,
      c*width (4*n) ≤ groupMean n (over 1 n (4*n)) ∧
      groupMean n (over 1 n (4*n)) ≤ C*width (4*n) := by
  obtain ⟨c,p,u⟩ := group_mean_lower
  obtain ⟨C,r,v⟩ := group_mean_upper
  exact ⟨c,C,p,r,u.and v⟩

theorem later_scale {K : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun n : ℕ => tally (later 1 n)/(((256:ℝ)^n)^2*n)) atTop (𝓝 (4*speed*K)) := by
  have a := (dyadic.sum_limit l).comp eight_top
  have t := (later_sum.mul a).mul_const 8
  rw [show 1/2*(speed*K)*8=4*speed*K by ring] at t
  have h : ∀ᶠ n in atTop, 0<tally (sample n) := by
    filter_upwards [large_sum.eventually (lt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n u
    by_contra! q
    simp [le_antisymm q (tally_nonneg _)] at u
  apply t.congr'
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n p g
  simp only [Function.comp_apply,eight_start]
  rw [sample,tally_table] at p ⊢
  push_cast
  field_simp

theorem late_mean :
    Tendsto (fun n : ℕ => groupMean n (later 1 n)/n) atTop (𝓝 (8*speed)) := by
  obtain ⟨L,v,_,l,_⟩ := central_unconditional
  have a := group_scale l equal_counts.2
  have v₀ : 0<L := by linarith
  have d := (later_scale l).div a (by positivity)
  rw [show 4*speed*L/(L/2)=8*speed by field_simp; ring] at d
  apply d.congr'
  filter_upwards with n
  rw [Pi.div_apply,groupMean,mul_comm (((256:ℝ)^n)^2),← div_div,
    div_div_div_cancel_right₀ (by positivity : ((256:ℝ)^n)^2≠0),div_right_comm]

end CollatzAnalysis.Table
