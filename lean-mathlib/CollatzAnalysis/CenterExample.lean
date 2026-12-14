import CollatzAnalysis.CenterTime

/-!
# A pair of deadlines using only integer powers

Use the population below 16^(n^4) and ask for distinct
values at least 27^(n^4). Take the full deadline 4n^4.
Compare what we have already seen n steps before the end
and n³ steps before the end. The two limiting fractions
are one and zero.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

def observedCount (m i : ℕ) :=
  ((destinations (16^m) i).filter fun y => 27^m≤y).card

theorem integer_count (m i : ℕ) :
    count (2^(4*m)) i (exp (speed*(4*m:ℕ)))=observedCount m i := by
  rw [central_exp,show (2:ℕ)^(4*m)=16^m by rw [pow_mul]; norm_num]
  unfold count observedCount
  congr 2
  ext y
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by positivity)]
  norm_cast

theorem integer_ratio (m i : ℕ) :
    observed (2^(4*m)) (4*m) i=(observedCount m i:ℝ)/central m := by
  rw [observed,integer_count,integer_count]
  rfl

theorem quartic_top : Tendsto (fun n : ℕ => 4*n^4) atTop atTop :=
  tendsto_atTop_mono (f:=id) (by
    intro n
    exact (Nat.le_self_pow (by decide : 4≠0) n).trans (Nat.le_mul_of_pos_left _ (by decide)))
    tendsto_id

theorem quartic_width (n : ℕ) (p : 0<n) :
    (n:ℝ)^2 ≤ width (4*n^4) ∧ width (4*n^4) ≤ 3*n^2 := by
  have l : (1:ℝ)≤n := by exact_mod_cast p
  constructor
  · apply le_of_sq_le_sq _ (width_pos _).le
    rw [width_sq,← pow_mul]
    push_cast
    linarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4]
  apply le_of_sq_le_sq _ (by positivity)
  rw [width_sq,mul_pow,← pow_mul]
  push_cast
  norm_num
  linarith [one_le_pow₀ l (n:=4)]

theorem last_linear :
    Tendsto (fun n : ℕ => (observedCount (n^4) (4*n^4-n):ℝ)/central (n^4)) atTop (𝓝 1) := by
  have a : Tendsto (fun n : ℕ => scaledLag (4*n^4) (4*n^4-n)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ))
    · filter_upwards with n
      have e : ((4*n^4-n:ℕ):ℝ)≤(4*n^4:ℕ) := by exact_mod_cast Nat.sub_le _ _
      exact div_nonneg (sub_nonneg.mpr e) (width_pos _).le
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
    have k := (Nat.le_self_pow (by decide : 4≠0) n).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<4))
    rw [scaledLag,Nat.cast_sub k,sub_sub_cancel]
    apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
      (quartic_width n p).1)
    exact le_of_eq (by field_simp)
  apply (dyadic.negligible_lag quartic_top
    (Eventually.of_forall fun n => Nat.sub_le _ _) a).congr'
  exact Eventually.of_forall fun n => integer_ratio (n^4) _

theorem last_cubic :
    Tendsto (fun n : ℕ => (observedCount (n^4) (4*n^4-n^3):ℝ)/central (n^4)) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => scaledLag (4*n^4) (4*n^4-n^3)) atTop atTop := by
    have l : Tendsto (fun n : ℕ => (n:ℝ)/3) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
    apply tendsto_atTop_mono' _ _ l
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
    have k := (Nat.pow_le_pow_right p (by decide : 3≤4)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<4))
    rw [scaledLag,Nat.cast_sub k,sub_sub_cancel]
    apply le_trans _ (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (width_pos _)
      (quartic_width n p).2)
    push_cast
    exact le_of_eq (by field_simp)
  apply (dyadic.large_lag quartic_top
    (Eventually.of_forall fun n => Nat.sub_le _ _) a).congr'
  exact Eventually.of_forall fun n => integer_ratio (n^4) _

end CollatzAnalysis.Table
