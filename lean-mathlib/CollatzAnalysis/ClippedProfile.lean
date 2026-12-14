import CollatzAnalysis.FiniteLimits

/-!
# How much height is below a cutoff?

Cap the contribution of each destination at a height $R$.
Integrating the capped contribution from zero to $u$ gives
$$
  \tfrac12\left(u^2-(u-R)_+^2\right).
$$
Average this expression over the inverse profile with $R=e^x$.
Differentiating with respect to **log height** gives the
scaled excess `Visits.area`. Thus the same estimates that count
high states control a sum of heights. Everything in this
calculation is a finite average.
-/

namespace CollatzAnalysis.Table

open Real Finset Filter Topology Visits

noncomputable def clip (R u : ℝ) := (u^2 - max (u-R) 0 ^ 2)/2

theorem test_clip {R : ℝ} (p : 0≤R) : Test (fun y => min y R) (clip R) := by
  refine ⟨by simp [clip,p],fun {_} h => le_min h p,
    fun {_ _} _ h => min_le_min h le_rfl,?_,?_⟩
  · intro a b _ h
    unfold clip
    rcases le_total b R with q|q
    · rw [max_eq_right (by linarith),max_eq_right (by linarith),min_eq_left (h.trans q)]
      nlinarith [sq_nonneg (b-a)]
    rcases le_total a R with r|r
    · rw [max_eq_left (by linarith),max_eq_right (by linarith),min_eq_left r]
      nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr q)]
    rw [max_eq_left (by linarith),max_eq_left (by linarith),min_eq_right r]
    exact le_of_eq (by ring)
  · intro a b _ h
    unfold clip
    rcases le_total b R with q|q
    · rw [max_eq_right (by linarith),max_eq_right (by linarith),min_eq_left q]
      nlinarith [sq_nonneg (b-a)]
    rcases le_total a R with r|r
    · rw [max_eq_left (by linarith),max_eq_right (by linarith),min_eq_right q]
      nlinarith [sq_nonneg (a-R)]
    rw [max_eq_left (by linarith),max_eq_left (by linarith),min_eq_right q]
    exact le_of_eq (by ring)

theorem plus_square (x : ℝ) : HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2*max x 0) x := by
  rcases lt_trichotomy x 0 with n|rfl|p
  · rw [max_eq_right n.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds n] with y hy
    simp [max_eq_right (le_of_lt hy)]
  · rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have g : Tendsto (fun y : ℝ => max y 0) (𝓝 0) (𝓝 0) := by
      simpa using (show Tendsto (fun y:ℝ => y) (𝓝 0) (𝓝 0) from tendsto_id).max (tendsto_const_nhds (x:=0))
    apply (tendsto_nhdsWithin_of_tendsto_nhds g).congr'
    filter_upwards with y
    simp only [smul_eq_mul,zero_add,max_self,zero_pow (by decide : 2≠0),sub_zero]
    rcases le_or_gt y 0 with a|a
    · rw [max_eq_right a];norm_num
    rw [max_eq_left a.le];field_simp
  rw [max_eq_left p.le]
  have h : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    have t := (hasDerivAt_id' x).pow 2
    simp at t
    exact t
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds p] with y hy
  simp [max_eq_left (le_of_lt hy)]

noncomputable def clipped (t : ℕ) (x : ℝ) :=
  average t (fun y => clip (exp x) (U t y))

theorem clip_deriv (u x : ℝ) :
    HasDerivAt (fun y => clip (exp y) u) (exp x*max (u-exp x) 0) x := by
  have d := (plus_square (u-exp x)).comp x ((hasDerivAt_exp x).const_sub u)
  have e := (d.const_sub (u^2)).div_const 2
  rw [show exp x*max (u-exp x) 0 = -(2*max (u-exp x) 0 * -exp x)/2 by ring]
  exact e

theorem clipped_deriv (t : ℕ) (x : ℝ) : HasDerivAt (clipped t) (area t x) x := by
  have e := (HasDerivAt.fun_sum (u:=range (3^t))
    (A:=fun i y => clip (exp y) (U t i))
    (A':=fun i => exp x*max (U t i-exp x) 0) (fun i _ => clip_deriv (U t i) x)).div_const (3^t)
  rw [← mul_sum,mul_div_assoc] at e
  exact e

theorem between (t : ℕ) (a b : ℝ) :
    ∃ x, a≤b → a≤x ∧ x≤b ∧ clipped t b - clipped t a = (b-a)*area t x := by
  rcases lt_or_ge a b with p|p
  · have c : Continuous (clipped t) :=
      continuous_iff_continuousAt.mpr (fun x => (clipped_deriv t x).continuousAt)
    obtain ⟨x,⟨u,v⟩,e⟩ := exists_hasDerivAt_eq_slope _ (area t) p c.continuousOn
      (fun x _ => clipped_deriv t x)
    exact ⟨x,fun _ => ⟨u.le,v.le, by rw [e,mul_div_cancel₀ _ (sub_pos.mpr p).ne']⟩⟩
  exact ⟨a,fun h => by simp [le_antisymm p h]⟩

theorem clipped_change (t : ℕ) {a b : ℝ} (p : a≤b) :
    0≤clipped t b - clipped t a ∧ clipped t b - clipped t a ≤ b-a := by
  obtain ⟨x,r⟩ := between t a b
  rw [(r p).2.2]
  obtain ⟨u,v⟩ := area_front.range t x
  exact ⟨mul_nonneg (sub_nonneg.mpr p) u, mul_le_of_le_one_right (sub_nonneg.mpr p) v⟩

theorem clip_nonneg {R u : ℝ} (p : 0≤R) (e : 0≤u) : 0 ≤ clip R u := by
  have h := test_clip p
  rw [← h.start]
  exact h.increasing le_rfl e

theorem clipped_zero (t : ℕ) : clipped t 0 = whole.coeff t-1/2 := by
  have e (i : ℕ) : clip (exp 0) (U t i)=U t i-1/2 := by
    rw [clip,exp_zero,max_eq_left (sub_nonneg.mpr (one_le_U t i))]
    ring
  simp only [clipped,e,average_sub,average_const,mean]

theorem clipped_bound (t : ℕ) {x : ℝ} (p : 0≤x) :
    0≤clipped t x ∧ clipped t x ≤ 2+x := by
  have h := clipped_change t p
  rw [clipped_zero] at h
  have a : 0≤clipped t 0 := by
    rw [clipped,average]
    exact div_nonneg (sum_nonneg (fun i _ => clip_nonneg (exp_pos _).le
      (zero_le_one.trans (one_le_U t i)))) (by positivity)
  rw [clipped_zero] at a
  constructor <;> linarith [whole.coeff_le t,constant_bound.2]

theorem clipped_final (t : ℕ) :
    clipped t (log (3/2)*t) = square t/2 := by
  have e (i : ℕ) : clip (exp (log (3/2)*t)) (U t i) = (U t i)^2/2 := by
    have r : U t i ≤ exp (log (3/2)*t) := by
      rw [mul_comm,exp_natCast_mul,exp_log (by norm_num),div_pow,U]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (Collatz.FirstRows.profile_bounds t i).2) (by positivity)
    rw [clip,max_eq_right (sub_nonpos.mpr r)]
    ring
  simp only [clipped,e,square,average,← sum_div]
  ring

end CollatzAnalysis.Table
