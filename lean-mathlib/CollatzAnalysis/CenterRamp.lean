import CollatzAnalysis.EndpointPrice
import CollatzAnalysis.CenterCount

/-!
# The central excess at every deadline

At multiples of four a single mass gives the exact answer.
Inserting up to three more steps changes the centered score
by a bounded amount. This extends the limit without evaluating
the binomial constant or assuming a central limit theorem.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits

noncomputable def scaleAt (L : ℝ) := 3*log 3/8 * L

theorem scaleAt_pos {L : ℝ} (p : 0<L) : 0<scaleAt L := by
  have := log_pos (by norm_num : (1:ℝ)<3)
  unfold scaleAt
  positivity

theorem ramp_shift (t : ℕ) (x y : ℝ) :
    |roll t ramp x-roll t ramp y| ≤ |x-y| := by
  induction t generalizing x y with
  | zero =>
    simp only [roll,ramp]
    rw [abs_le]
    have u := le_abs_self (x-y)
    have v := neg_le_abs (x-y)
    have w := abs_nonneg (x-y)
    rcases le_total (-x) 0 with a|a <;> rcases le_total (-y) 0 with b|b <;>
      simp only [max_eq_left,max_eq_right,a,b] <;> constructor <;> linarith
  | succ t ih =>
    have a := ih (x+log 2) (y+log 2)
    have b := ih (x-log (3/2)) (y-log (3/2))
    rw [add_sub_add_right_eq_sub,abs_le] at a
    rw [sub_sub_sub_cancel_right,abs_le] at b
    rw [roll,transfer,transfer,abs_le]
    constructor <;> linarith

theorem excess_step_bound (t : ℕ) :
    |excessAt (t+1) (t+1)-excessAt t t| ≤ log 3 := by
  have a := ramp_shift t (speed*(t+1:ℕ)+log 2) (speed*t)
  have b := ramp_shift t (speed*(t+1:ℕ)-log (3/2)) (speed*t)
  have p := log_pos (by norm_num : (1:ℝ)<3)
  rw [show speed*(t+1:ℕ)+log 2-speed*t=3/4*log 3 by
    rw [speed_formula];push_cast;ring,abs_of_pos (by positivity : 0<3/4*log 3),abs_le] at a
  rw [show speed*(t+1:ℕ)-log (3/2)-speed*t= -(log 3/4) by
    rw [speed_formula,log_div (by norm_num : (3:ℝ)≠0) (by norm_num : (2:ℝ)≠0)]
    push_cast
    ring,abs_neg,abs_of_pos (by positivity : 0<log 3/4),abs_le] at b
  rw [excessAt,excessAt,roll,transfer,abs_le]
  constructor <;> linarith

theorem excess_round (t : ℕ) :
    |excessAt t t - excessAt (4*(t/4)) (4*(t/4))| ≤ 3*log 3 := by
  have f (i j : ℕ) (h : i≤j) :
      |excessAt j j - excessAt i i| ≤ ((j:ℝ)-i)*log 3 := by
    induction j,h using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      rw [abs_le,Nat.cast_add,Nat.cast_one]
      constructor <;> linarith [abs_le.mp ih,abs_le.mp (excess_step_bound j)]
  apply (f _ _ (by omega)).trans
  apply mul_le_mul_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<3)).le
  rw [sub_le_iff_le_add]
  exact_mod_cast (show t≤3+4*(t/4) by omega)

theorem time_fraction : Tendsto (fun t : ℕ => (t:ℝ)/width t^2) atTop (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).const_add 1
  rw [add_zero] at h
  have v := h.inv₀ one_ne_zero
  rw [inv_one] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t p
  rw [width_sq]
  field_simp

theorem width_fraction {k : ℕ → ℕ} {a : ℝ}
    (h : Tendsto (fun t : ℕ => (k t:ℝ)/t) atTop (𝓝 a)) :
    Tendsto (fun t => width (k t)/width t) atTop (𝓝 (√a)) := by
  have z := tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  have u := (h.add z).div (z.const_add 1) (by norm_num)
  rw [add_zero,add_zero,div_one] at u
  apply u.sqrt.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t p
  rw [Pi.div_apply,← add_div,show 1+1/(t:ℝ)=(t+1)/(t:ℝ) by field_simp,
    div_div_div_cancel_right₀ (by positivity : (t:ℝ)≠0),sqrt_div (by positivity)]
  rfl

theorem quarter_ratio :
    Tendsto (fun t : ℕ => ((t/4:ℕ):ℝ)/t) atTop (𝓝 (1/4)) := by
  have a : Tendsto (fun t : ℕ => ((t/4:ℕ):ℝ)/t-1/4) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_natCast_atTop_atTop.const_div_atTop 1)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with t p
    have b : 4*((t/4:ℕ):ℝ) ≤ t := by exact_mod_cast (by omega : 4*(t/4)≤t)
    have c : (t:ℝ) ≤ 4*((t/4:ℕ):ℝ)+3 := by exact_mod_cast (by omega : t≤4*(t/4)+3)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> field_simp <;> linarith
  have b := a.add_const (1/4)
  rw [zero_add] at b
  apply b.congr'
  filter_upwards with t
  ring

theorem center_ramp {L : ℝ} (l : Tendsto Near.peak atTop (𝓝 L)) :
    Tendsto (fun t => excessAt t t/width t) atTop (𝓝 (scaleAt L)) := by
  have q : Tendsto (fun n : ℕ => n/4) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (4*m)] with n h
    omega
  have sqr : √((1:ℝ)/4)=1/2 := by
    rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have v := (((l.comp q).mul (time_fraction.comp q)).mul
    (width_fraction quarter_ratio)).const_mul (3*log 3/4)
  rw [sqr,show 3*log 3/4*(L*1*(1/2))=scaleAt L by unfold scaleAt;ring] at v
  have e : Tendsto (fun t => (excessAt t t-excessAt (4*(t/4)) (4*(t/4)))/width t)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (width_top.const_div_atTop (3*log 3))
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (width_pos t)]
    exact div_le_div_of_nonneg_right (excess_round t) (width_pos t).le
  have b := e.add v
  rw [zero_add] at b
  apply b.congr'
  filter_upwards with t
  simp only [Function.comp_apply,Near.peak,excessAt,ramp_center]
  have := width_pos (t/4)
  have := width_pos t
  push_cast
  field_simp
  ring

end CollatzAnalysis.Table
