import CollatzAnalysis.DepthExcess

/-!
# How long before the high states appear?

The two log shifts have mean $-\gamma$ and variance $v$
under weights $1/4$ and $3/4$. An exact identity for
quadratics gives a comparison on both sides of
$x=\gamma t$. This controls both scaled tails for heights
$s=e^x$ that grow with time. All comparisons concern the
actual root averages. There is no hypothesis on independence.
-/

namespace CollatzAnalysis.Visits

open Real Filter Topology

noncomputable def speed := (3*log (3/2)-log 2)/4

noncomputable def spread := 3/16*(log 3)^2

theorem speed_pos : 0 < speed := by
  unfold speed
  linarith [log_gap]

theorem speed_formula : speed = 3/4*log 3 - log 2 := by
  rw [speed,log_div (by norm_num : (3:ℝ)≠0) (by norm_num : (2:ℝ)≠0)]
  ring

theorem spread_pos : 0 < spread :=
  mul_pos (by norm_num) (pow_pos (log_pos (by norm_num : (1:ℝ)<3)) _)

theorem transfer_mono {f g : ℝ → ℝ} (p : ∀ x, f x≤g x) (x : ℝ) :
    transfer f x ≤ transfer g x := by
  unfold transfer
  gcongr <;> apply p

noncomputable def quadratic (a b c : ℝ) (t : ℕ) (x : ℝ) :=
  a*((x-speed*t+b)^2+spread*t)+c

theorem transfer_quadratic (a b c : ℝ) (t : ℕ) (x : ℝ) :
    transfer (quadratic a b c t) x = quadratic a b c (t+1) x := by
  unfold transfer quadratic speed spread
  rw [log_div (by norm_num : (3:ℝ)≠0) (by norm_num : (2:ℝ)≠0)]
  push_cast
  ring

variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

theorem Front.le_limit (p : Front f g) (t : ℕ) (x : ℝ) : f t x ≤ g x :=
  ge_of_tendsto (p.limit x) (by
    filter_upwards [eventually_ge_atTop t] with u h
    exact p.mono x h)

theorem Front.gap (p : Front f g) (t : ℕ) (x : ℝ) :
    g x - f (t+1) x ≤ transfer (fun y => g y - f t y) x := by
  let h := fun y => (p.limit y).sub_const (f t y)
  have u := ((p.limit x).comp (tendsto_add_atTop_nat 1)).sub_const (f (t+1) x)
  have v := ((h (x+log 2)).add ((h (x-log (3/2))).const_mul 3)).div_const 4
  apply le_of_tendsto_of_tendsto u v
  filter_upwards [eventually_ge_atTop t] with n hn
  exact p.change hn x

theorem Front.upper (p : Front f g) {d : ℝ} (hd : 0<d) (t : ℕ) (x : ℝ) :
    f t x ≤ quadratic (1/d^2) (-d) 0 t x := by
  have pos := speed_pos
  have var := spread_pos
  induction t generalizing x with
  | zero =>
    by_cases h : 0≤x
    · rw [p.initial x h]
      unfold quadratic
      positivity
    apply (p.range 0 x).2.trans
    simp only [quadratic,Nat.cast_zero,mul_zero,sub_zero,add_zero,one_div,inv_mul_eq_div]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  | succ t ih =>
    by_cases h : 0≤x
    · exact (p.step t x h).trans ((transfer_mono ih x).trans_eq (transfer_quadratic _ _ _ _ _))
    apply (p.range _ x).2.trans
    rw [quadratic,add_zero,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    have l : x-speed*(t+1:ℕ) ≤ 0 := sub_nonpos.mpr (by
      exact le_trans (by linarith : x≤0) (by positivity))
    have k : 0≤spread*(t+1:ℕ) := by positivity
    nlinarith [mul_nonpos_of_nonpos_of_nonneg l hd.le]

theorem Front.lower (p : Front f g) {d : ℝ} (hd : 0<d) (t : ℕ) (x : ℝ) :
    g x - f t x ≤ quadratic (4/d^2) d (32/d^2) t x := by
  induction t generalizing x with
  | zero =>
    refine (sub_le_self _ (p.range 0 x).1).trans ?_
    simp only [quadratic,Nat.cast_zero,mul_zero,sub_zero,add_zero,div_mul_eq_mul_div,
      ← add_div]
    rw [le_div_iff₀ (by positivity)]
    rcases le_total (-d/2) x with l|l
    · have h : g x≤1 := le_of_tendsto' (p.limit x) (fun n => (p.range n x).2)
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg d),
        mul_nonneg (by linarith : 0≤2*(x+d)-d) (by linarith : 0≤2*(x+d)+d)]
    have h : g x≤2*exp (-d/2) :=
      (le_of_tendsto' (p.limit x) (fun t => p.low t x)).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr l) (by norm_num))
    have e : d^2 ≤ 16*exp (d/2) := by
      rw [show d/2=d/4+d/4 by ring,exp_add]
      nlinarith [add_one_le_exp (d/4),exp_pos (d/4)]
    have r := mul_le_mul h e (sq_nonneg d) (by positivity)
    rw [neg_div,exp_neg] at r
    have eq : 2 * (exp (d / 2))⁻¹ * (16 * exp (d / 2)) = 32 := by field_simp; norm_num
    rw [eq] at r
    nlinarith
  | succ t ih =>
    exact (p.gap t x).trans ((transfer_mono ih x).trans_eq (transfer_quadratic _ _ _ _ _))

theorem Front.above (p : Front f g) {t : ℕ} {x : ℝ} (h : speed*t<x) :
    f t x ≤ spread*t/(x-speed*t)^2 := by
  have l := p.upper (sub_pos.mpr h) t x
  unfold quadratic at l
  simpa only [add_neg_cancel,zero_pow (by decide : 2≠0),zero_add,add_zero,
    one_div,inv_mul_eq_div] using l

theorem Front.below (p : Front f g) {t : ℕ} {x : ℝ} (h : x<speed*t) :
    g x - f t x ≤ (4*spread*t+32)/(speed*t-x)^2 := by
  have l := p.lower (sub_pos.mpr h) t x
  rw [quadratic,show x-speed*t+(speed*t-x)=0 by ring,zero_pow (by decide : 2≠0),
    zero_add,div_mul_eq_mul_div,← add_div,← mul_assoc] at l
  exact l

/-!
## Outside a window of order square root of time

We allow the time and the requested log height to vary with
any common index. A difference divided by $\sqrt{t+1}$
tending to positive infinity is written `Ahead`.
-/

variable {ι : Type} {l : Filter ι} {t : ι → ℕ} {x : ι → ℝ}

def Ahead (l : Filter ι) (t : ι → ℕ) (d : ι → ℝ) :=
  Tendsto (fun n => d n / √((t n:ℝ)+1)) l atTop

theorem Ahead.bound {d : ι → ℝ} (h : Ahead l t d) (c : ℝ) :
    Tendsto (fun n => c*((t n:ℝ)+1)/(d n)^2) l (𝓝 0) := by
  have e : Tendsto (fun n => c * ((d n / √((t n:ℝ)+1))⁻¹)^2) l (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp h).pow 2).const_mul c
  apply e.congr'
  filter_upwards with n
  rw [inv_div,div_pow,sq_sqrt (by positivity),mul_div_assoc]

theorem Ahead.pos {d : ι → ℝ} (h : Ahead l t d) : ∀ᶠ n in l, 0<d n := by
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n u
  by_contra! b
  exact u.not_ge (div_nonpos_of_nonpos_of_nonneg b (sqrt_nonneg _))

theorem Front.over (p : Front f g)
    (h : Ahead l t (fun n => x n-speed*t n)) :
    Tendsto (fun n => f (t n) (x n)) l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.bound spread)
  · exact Eventually.of_forall fun n => (p.range _ _).1
  filter_upwards [h.pos] with n a
  apply (p.above (sub_pos.mp a)).trans
  exact div_le_div_of_nonneg_right (by linarith [spread_pos]) (sq_nonneg _)

theorem Front.under (p : Front f g) {K : ℝ}
    (h : Ahead l t (fun n => speed*t n-x n)) (lim : Tendsto (fun n => g (x n)) l (𝓝 K)) :
    Tendsto (fun n => f (t n) (x n)) l (𝓝 K) := by
  have k := h.bound (4*spread+32)
  have r := lim.sub k
  rw [sub_zero] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' r lim
  · filter_upwards [h.pos] with n a
    rw [sub_le_comm]
    apply (p.below (sub_pos.mp a)).trans
    exact div_le_div_of_nonneg_right (by nlinarith [spread_pos,Nat.cast_nonneg (α:=ℝ) (t n)]) (sq_nonneg _)
  exact Eventually.of_forall fun n => p.le_limit _ _

theorem above_limits (h : Ahead l t (fun n => x n-speed*t n)) :
    Tendsto (fun n => area (t n) (x n)) l (𝓝 0) ∧
    Tendsto (fun n => roots (t n) (x n)) l (𝓝 0) :=
  ⟨area_front.over h,roots_front.over h⟩

theorem below_limits {K : ℝ} (a : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (g : Tendsto x l atTop) (h : Ahead l t (fun n => speed*t n-x n)) :
    Tendsto (fun n => area (t n) (x n)) l (𝓝 K) ∧
    Tendsto (fun n => roots (t n) (x n)) l (𝓝 K) := by
  have r := tendsto_exp_atTop.comp g
  exact ⟨area_front.under h (a.comp r),roots_front.under h ((multiplier_limit a).comp r)⟩

end CollatzAnalysis.Visits
