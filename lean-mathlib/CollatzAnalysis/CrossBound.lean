import CollatzAnalysis.OwnHeight

/-!
# How many discoveries cross the wrong side of a line?

Cut the plot at step $k$ and log height $\gamma k$. An early
point above the horizontal line, or a late point below it,
disagrees with the prediction from time. Bound its weight
by moving the two gains from depth zero. Only the variance
of the score is required.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset

theorem bin_left {n : ℕ} {x : ℝ} (h : x<speed*n) :
    1-bin n x ≤ spread*n/(speed*n-x)^2 := by
  let d := speed*n-x
  have p : 0<d := sub_pos.mpr h
  have bound (y : ℝ) : -1*cut 0 y+0*cut 0 y+1 ≤ quadratic (1/d^2) d 0 0 y := by
    unfold cut quadratic
    simp only [Nat.cast_zero,mul_zero,sub_zero,add_zero]
    split
    · have v := mul_nonneg (by positivity : 0≤(1:ℝ)/d^2) (sq_nonneg (y+d))
      linarith
    rw [one_div,inv_mul_eq_div]
    have e : 1 ≤ (y+d)^2/d^2 := by
      rw [le_div_iff₀ (by positivity)]
      rename_i r
      nlinarith
    linarith
  have q := roll_le bound n x
  rw [roll_linear,roll_quadratic,quadratic,show x-speed*n+d=0 by unfold d;ring] at q
  unfold bin
  simpa only [d,zero_pow (by decide : 2≠0),zero_add,add_zero,one_div,inv_mul_eq_div,
    zero_mul,neg_one_mul,sub_eq_neg_add] using q

/-- A uniform allowance for the variance and the initial
log-height interval. -/
noncomputable def allowance := 1 + (2 * spread + 2 * (ceiling 0)^2)/speed^2

noncomputable def reserve (t j : ℕ) := 4*allowance*(width t)^2/(width t+j)

theorem width_one (t : ℕ) : 1 ≤ width t := by
  nlinarith [width_sq t,width_pos t,(Nat.cast_nonneg (α:=ℝ) t)]

theorem allowance_one : 1 ≤ allowance :=
  le_add_of_nonneg_right (by have h := spread_pos;positivity)

theorem reserve_nonneg (t j : ℕ) : 0 ≤ reserve t j := by
  have b := width_pos t
  have r := allowance_one
  unfold reserve
  positivity

theorem reserve_zero (t : ℕ) : reserve t 0 = 4*allowance*width t := by
  have h := width_pos t
  unfold reserve
  simp only [Nat.cast_zero,add_zero]
  field_simp

theorem reserve_diff {t j : ℕ} {u : ℝ} (p : 0≤u) (b : u≤1)
    (e : (speed*j)^2*u ≤ (2*spread+2*(ceiling 0)^2)*(width t)^2) :
    u ≤ reserve t j - reserve t (j+1) := by
  have h := width_one t
  have q := width_pos t
  have v := speed_pos
  have a : (j:ℝ)^2*u ≤ (allowance-1)*width t^2 := by
    rw [allowance,add_sub_cancel_left,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [e]
  have d := mul_le_mul_of_nonneg_left b (sq_nonneg (width t))
  have c := mul_le_mul_of_nonneg_right (show (width t+j)^2 ≤
    2*((width t)^2+(j:ℝ)^2) by nlinarith [sq_nonneg (width t-j)]) p
  have g := mul_le_mul_of_nonneg_right (show width t+j+1 ≤ 2*(width t+j) by
    linarith [Nat.cast_nonneg (α:=ℝ) j]) (mul_nonneg p (by positivity : 0 ≤ width t+j))
  rw [reserve,reserve,Nat.cast_add,Nat.cast_one,← add_assoc]
  field_simp
  linarith only [a,c,d,g]

theorem distant {t j i : ℕ} {u g : ℝ} (le : i≤t) (p : 0≤u) (b : u≤1)
    (gap : speed*j ≤ g + ceiling 0) (far : 0<g → u≤spread*i/g^2) :
    u ≤ reserve t j - reserve t (j+1) := by
  have c : 0≤ceiling 0 := by
    have h := log_pos (by norm_num : (1:ℝ)<3/2)
    unfold ceiling
    positivity
  have z := spread_pos
  have v := speed_pos
  have h : 0 ≤ speed*j := by positivity
  have a : (speed*j)^2 ≤ 2*(max g 0)^2+2*(ceiling 0)^2 := by
    have e : speed*j ≤ max g 0 + ceiling 0 :=
      gap.trans (add_le_add (le_max_left ..) le_rfl)
    nlinarith [sq_nonneg (max g 0-ceiling 0),pow_le_pow_left₀ h e 2]
  have d : (max g 0)^2 * u ≤ spread*t := by
    rcases le_or_gt g 0 with m|m
    · rw [max_eq_right m];simp;positivity
    rw [max_eq_left m.le,mul_comm]
    exact ((le_div_iff₀ (by positivity)).mp (far m)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast le) z.le)
  apply reserve_diff p b
  rw [width_sq]
  linarith only [d,mul_le_mul_of_nonneg_right a p,
    mul_le_mul_of_nonneg_left b (sq_nonneg (ceiling 0)), z,
    mul_nonneg (sq_nonneg (ceiling 0)) (Nat.cast_nonneg (α:=ℝ) t)]

theorem early_large {i k t : ℕ} (e : i≤k) (h : i≤t) :
    sliceGain overStock i (speed*k) ≤
      added 0 * (reserve t (k-i) - reserve t (k-i+1)) := by
  have b := high_upper i 0 (speed*k)
  rw [Nat.add_zero] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (added_nonneg 0)
  apply distant (g:=speed*k-ceiling 0-speed*i) h (bin_nonneg ..) (bin_cap ..)
  · rw [Nat.cast_sub e]
    linarith
  exact fun g => bin_far (sub_pos.mp g)

theorem late_small {i k t : ℕ} (e : k ≤ i) (h : i≤t) :
    sliceGain underStock i (speed*k) ≤
      added 0 * (reserve t (i-k) - reserve t (i-k+1)) := by
  have b := low_upper i 0 (speed*k)
  rw [Nat.add_zero] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (added_nonneg 0)
  apply distant (g:=speed*i-speed*k) h (sub_nonneg.mpr (bin_cap ..))
    (sub_le_self _ (bin_nonneg ..))
  · have c : 0≤ceiling 0 := by
      have u := log_pos (by norm_num : (1:ℝ)<3/2)
      unfold ceiling
      positivity
    rw [Nat.cast_sub e]
    linarith
  exact fun g => bin_left (sub_pos.mp g)

/-!
## Add from the beginning to the cut, and from the cut to the end

The two errors each telescope on their own side of the cut.
-/

theorem early_model {k t : ℕ} (e : k≤t) :
    observe (overStock (speed*k)) k ≤ added 0*reserve t 0 := by
  have base : observe (overStock (speed*k)) 0 = 0 := by
    have h : 1 ≤ exp (speed*k) :=
      one_le_exp_iff.mpr (mul_nonneg speed_pos.le (by positivity))
    have a (i : ℕ) : U 0 i = 1 := by simp [U,Collatz.FirstRows.profile]
    have b : overStock (speed*k) 1 = 0 :=
      max_eq_right (sub_nonpos.mpr (stock_mono h))
    simp only [observe,a,b,average_const]
  have d (i : ℕ) (u : i≤k) : observe (overStock (speed*k)) i ≤
      added 0 * (reserve t (k-i+1)-reserve t (k+1)) := by
    induction i with
    | zero => simp [base]
    | succ i ih =>
      have f := early_large (k:=k) (Nat.le_of_succ_le u)
        ((Nat.le_of_succ_le u).trans e)
      rw [sliceGain,delta] at f
      rw [show k-i.succ+1=k-i by omega]
      linarith only [ih (Nat.le_of_succ_le u),f]
  have c := d k le_rfl
  rw [Nat.sub_self] at c
  have r : reserve t 1 ≤ reserve t 0 := by
    have h := width_pos t
    have v := allowance_one
    simp only [reserve,Nat.cast_zero,Nat.cast_one,add_zero]
    exact div_le_div_of_nonneg_left (by positivity) h (by linarith)
  exact c.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (reserve_nonneg ..)).trans r) (added_nonneg 0))

theorem late_model {k t : ℕ} (e : k≤t) :
    observe (underStock (speed*k)) t - observe (underStock (speed*k)) k ≤
      added 0*reserve t 0 := by
  have d (i : ℕ) (u : k ≤ i) (v : i ≤ t) :
      observe (underStock (speed*k)) i - observe (underStock (speed*k)) k ≤
      added 0*(reserve t 0 - reserve t (i-k)) := by
    induction i,u using Nat.le_induction with
    | base => simp
    | succ i r ih =>
      have f := late_small r (Nat.le_of_succ_le v)
      rw [sliceGain,delta] at f
      rw [show i.succ-k=i-k+1 by omega]
      linarith only [ih (Nat.le_of_succ_le v),f]
  exact (d t e le_rfl).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (reserve_nonneg ..)) (added_nonneg 0))

end CollatzAnalysis.Table
