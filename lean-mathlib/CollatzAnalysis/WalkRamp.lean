import CollatzAnalysis.BinomialMidpoint

/-!
# Counting crossings by a terminal excess

Write $S_i$ for the walk of log multipliers with probabilities
$1/4,3/4$ and mean step $\gamma$. We want the expected number
of times $S_i\ge x$ before a deadline. The terminal positive
part $(S_k-x)_+$ almost suffices. A step applied to this ramp
pays the drift on the high side, plus an error near the corner.

The walk preserves the exponential away from the corner because
$(2+3\cdot 2/3)/4=1$. Clip that exponential and the error has
a bounded sum, uniformly in the cut and the deadline.
-/

namespace CollatzAnalysis.Visits

open Finset Real

noncomputable def ramp (x : ℝ) := max (-x) 0

noncomputable def buffer (x : ℝ) := max (1 - exp x) 0

theorem ramp_step (x : ℝ) :
    0 ≤ transfer ramp x - ramp x - speed * cut 0 x ∧
    transfer ramp x - ramp x - speed * cut 0 x ≤
      2 * (transfer buffer x - buffer x) := by
  have a := log_pos (by norm_num : (1:ℝ)<3/2)
  have b := log_pos (by norm_num : (1:ℝ)<2)
  have neg (y : ℝ) (h : y≤0) : ramp y = -y ∧ buffer y = 1-exp y :=
    ⟨max_eq_left (neg_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr (exp_le_one_iff.mpr h))⟩
  have pos (y : ℝ) (h : 0≤y) : ramp y = 0 ∧ buffer y = 0 :=
    ⟨max_eq_right (neg_nonpos.mpr h),
      max_eq_right (sub_nonpos.mpr (one_le_exp_iff.mpr h))⟩
  unfold transfer cut speed
  by_cases h : x≤0
  · have u := neg x h
    have v := neg (x-log (3/2)) (by linarith)
    rw [ite_eq_left h,u.1,u.2,v.1,v.2,exp_sub,exp_log (by norm_num)]
    rcases le_total (x+log 2) 0 with d | d
    · have w := neg _ d
      rw [w.1,w.2,exp_add,exp_log (by norm_num)]
      constructor <;> linarith
    have w := pos _ d
    have e := add_one_le_exp (x+log 2)
    rw [exp_add,exp_log (by norm_num)] at e
    rw [w.1,w.2]
    constructor <;> linarith
  have u := pos x (by linarith)
  have v := pos (x+log 2) (by linarith)
  rw [ite_eq_right h,u.1,u.2,v.1,v.2]
  rcases le_total (x-log (3/2)) 0 with d | d
  · have w := neg _ d
    have p : 2/3 ≤ exp (x-log (3/2)) := by
      rw [exp_sub,exp_log (by norm_num)]
      linarith [one_le_exp_iff.mpr (by linarith : 0≤x)]
    have e := mul_le_mul_of_nonneg_left (add_one_le_exp (-(x-log (3/2))))
      (exp_pos (x-log (3/2))).le
    rw [← exp_add,add_neg_cancel,exp_zero] at e
    rw [w.1,w.2]
    constructor
    · linarith
    nlinarith [mul_le_mul_of_nonneg_right p (neg_nonneg.mpr d)]
  have w := pos _ d
  rw [w.1,w.2]
  constructor <;> linarith

theorem ramp_gain (i : ℕ) (x : ℝ) :
    0 ≤ roll (i+1) ramp x - roll i ramp x - speed * bin i x ∧
    roll (i+1) ramp x - roll i ramp x - speed * bin i x ≤
      2 * (roll (i+1) buffer x - roll i buffer x) := by
  induction i generalizing x with
  | zero => exact ramp_step x
  | succ i ih =>
    have u := ih (x+log 2)
    have v := ih (x-log (3/2))
    rw [bin_succ]
    simp only [roll,transfer] at u v ⊢
    constructor <;> linarith

theorem ramp_tally (k : ℕ) (x : ℝ) :
    0 ≤ roll k ramp x - ramp x - speed * ∑ i ∈ range k, bin i x ∧
    roll k ramp x - ramp x - speed * ∑ i ∈ range k, bin i x ≤ 2 := by
  have a : 0 ≤ roll k ramp x - ramp x - speed * ∑ i ∈ range k, bin i x ∧
      roll k ramp x - ramp x - speed * ∑ i ∈ range k, bin i x ≤
        2 * (roll k buffer x - buffer x) := by
    induction k with
    | zero => simp [roll]
    | succ k ih =>
      rw [sum_range_succ]
      constructor <;> linarith [ramp_gain k x]
  have b : roll k buffer x ≤ 1 := by
    rw [roll_sum]
    apply le_trans _ (mass_sum k).le
    apply sum_le_sum
    intro i hi
    apply mul_le_of_le_one_right (mass_nonneg ..)
    exact max_le (sub_le_self _ (exp_pos _).le) zero_le_one
  have c : 0 ≤ buffer x := le_max_right _ _
  exact ⟨a.1, by linarith [a.2]⟩

/-!
## Exactly one boundary mass

Choose $h$ so the final scores above or at $x$ have at least
$h$ rises. It is fine to take $h=t+1$ for the empty tail.
Subtract the mean excess times the probability of that tail.
The remaining terms are adjacent differences and leave exactly
one binomial mass. This step works for every real cut.
-/

theorem ramp_terminal {t h : ℕ} {x : ℝ} (ht : h ≤ t+1)
    (site : ∀ j : ℕ, j ≤ t → (x ≤ j*log 3 - t*log 2 ↔ h ≤ j)) :
    roll t ramp x - (speed*t - x)*bin t x =
      log 3/4 * (mass t h * h) := by
  let f (j : ℕ) := mass t j * ramp (x-(j*log 3-t*log 2)) -
    (speed*t - x)*(if x≤j*log 3-t*log 2 then mass t j else 0)
  have small : ∑ j ∈ range h, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    have u := mem_range.mp hj
    have a := mt (site j (by omega)).mp (not_le.mpr u)
    unfold f ramp
    rw [ite_eq_right a,max_eq_right (by linarith)]
    ring
  let g (j : ℕ) := log 3/4 * (mass t (h+j)*(h+j:ℕ))
  have large : ∑ j ∈ range (t+1-h), f (h+j) = g 0 - g (t+1-h) := by
    rw [← sum_range_sub']
    apply sum_congr rfl
    intro j hj
    have u := mem_range.mp hj
    have a := (site (h+j) (by omega)).mpr (by omega)
    have c := adjacent t (h+j)
    unfold f g ramp
    rw [ite_eq_left a,max_eq_left (by linarith),← Nat.add_assoc,speed_formula]
    push_cast
    rw [← Nat.cast_add (R:=ℝ) h j,c]
    ring
  rw [roll_sum,bin_sum,mul_sum,← sum_sub_distrib]
  change ∑ j ∈ range (t+1), f j = _
  rw [← Nat.add_sub_of_le ht,sum_range_add,small,large]
  simp only [g,Nat.add_zero,Nat.add_sub_of_le ht,mass_end,zero_mul,mul_zero,sub_zero,zero_add]

theorem ramp_center (n : ℕ) :
    roll (4*n) ramp (speed*(4*n:ℕ)) = log 3/4 * (mass (4*n) (3*n) * (3*n:ℕ)) := by
  have l := log_pos (by norm_num : (1:ℝ)<3)
  have site (j : ℕ) (_ : j ≤ 4*n) :
      speed*(4*n:ℕ) ≤ j*log 3 - (4*n:ℕ)*log 2 ↔ 3*n ≤ j := by
    rw [speed_formula]
    push_cast
    rw [← Nat.cast_le (α:=ℝ)]
    push_cast
    conv_rhs => rw [← mul_le_mul_iff_left₀ l]
    constructor <;> intro <;> linarith
  simpa using ramp_terminal (by omega : 3*n ≤ 4*n+1) site

end CollatzAnalysis.Visits
