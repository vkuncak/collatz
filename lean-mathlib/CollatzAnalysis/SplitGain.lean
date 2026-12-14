import CollatzAnalysis.ConcaveLaw

/-!
# Split a new discovery at a height

The normalized sum below a threshold has a particularly
simple inverse model. At a root with multiplier $z$ it
contributes $\min(z,e^x)^2/2$. The remainder of $z^2/2$
is the weight above the cut. Each is increasing in $z$,
so the two-branch comparison transports both gains.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

noncomputable def stock (z : ℝ) := max z 0 ^ 2 / 2

noncomputable def underStock (x z : ℝ) := min (stock z) (stock (exp x))

noncomputable def overStock (x z : ℝ) := max (stock z - stock (exp x)) 0

theorem stock_mono : Monotone stock := by
  intro u v h
  unfold stock
  gcongr

theorem stock_eq {z : ℝ} (p : 0≤z) : stock z = z^2/2 := by rw [stock,max_eq_left p]

theorem stock_scale (a z : ℝ) (p : 0<a) :
    stock (a*z)=a^2*stock z := by
  rw [stock,stock,show max (a*z) 0=a*max z 0 by
    rw [mul_max_of_nonneg _ _ p.le,mul_zero]]
  ring

structure Slice (f : ℝ → ℝ → ℝ) : Prop where
  mono (x : ℝ) : Monotone (f x)
  scale (x a z : ℝ) (p : 0<a) : f x (a*z)=a^2*f (x-log a) z

theorem low_slice : Slice underStock := by
  constructor
  · intro x u v h
    exact min_le_min (stock_mono h) le_rfl
  intro x a z p
  have e : exp x = a*exp (x-log a) := by rw [exp_sub,exp_log p];field_simp
  have q := congrArg stock e
  rw [stock_scale _ _ p] at q
  rw [underStock,underStock,stock_scale _ _ p,q,mul_min_of_nonneg _ _ (sq_nonneg _)]

theorem high_slice : Slice overStock := by
  constructor
  · intro x u v h
    exact max_le_max (sub_le_sub_right (stock_mono h) _) le_rfl
  intro x a z p
  have e : exp x = a*exp (x-log a) := by rw [exp_sub,exp_log p];field_simp
  have q := congrArg stock e
  rw [stock_scale _ _ p] at q
  rw [overStock,overStock,stock_scale _ _ p,q,mul_max_of_nonneg _ _ (sq_nonneg _),mul_sub,mul_zero]

noncomputable def sliceGain (f : ℝ → ℝ → ℝ) (t : ℕ) (x : ℝ) :=
  delta (observe (f x)) t

variable {f : ℝ → ℝ → ℝ}

theorem Slice.nonneg (s : Slice f) (t : ℕ) (x : ℝ) : 0 ≤ sliceGain f t x :=
  sub_nonneg.mpr (average_increasing (s.mono x) (Nat.le_succ t))

theorem Slice.step (s : Slice f) (t : ℕ) (x : ℝ) :
    sliceGain f (t+1) x ≤ transfer (sliceGain f t) x := by
  have a (z : ℝ) : f x (z/2) = 1/4*f (x+log 2) z := by
    rw [show z/2=1/2*z by ring,s.scale x _ _ (by norm_num),one_div,log_inv,sub_neg_eq_add]
    norm_num
  have b (z : ℝ) : f x (3*z/2) = 9/4*f (x-log (3/2)) z := by
    rw [show 3*z/2=3/2*z by ring,s.scale x _ _ (by norm_num)]
    norm_num
  have d := branch_change (s.mono x) (Nat.le_succ t)
  simp only [observe,b] at d
  simp only [a,average_scale] at d
  unfold transfer sliceGain delta observe
  linarith

theorem Slice.move (s : Slice f) (n m : ℕ) (x : ℝ) :
    sliceGain f (n+m) x ≤ roll n (sliceGain f m) x := by
  induction n generalizing x with
  | zero => simp [roll]
  | succ n ih =>
    rw [Nat.succ_add,roll]
    exact (s.step ..).trans (transfer_mono ih x)

theorem split_weight (x : ℝ) (t : ℕ) :
    observe (underStock x) t + observe (overStock x) t = weight t := by
  rw [observe,observe,← average_add,weight_eq,observe]
  have h (z : ℝ) : underStock x z + overStock x z = stock z := by
    unfold underStock overStock
    rcases le_total (stock z) (stock (exp x)) with r|r
    · rw [min_eq_left r,max_eq_right (sub_nonpos.mpr r),add_zero]
    rw [min_eq_right r,max_eq_left (sub_nonneg.mpr r)]
    ring
  simp only [h,stock]

theorem split_gain (t : ℕ) (x : ℝ) :
    sliceGain underStock t x + sliceGain overStock t x = added t := by
  simp only [added,sliceGain,delta]
  linarith only [split_weight x t,split_weight x (t+1)]

/-!
## The two endpoints

A threshold at or below one gives no new weight below the
threshold. Beyond the maximum possible multiplier there is
no weight above. Transporting just these two facts from a
fixed early deadline gives two complementary bounds.
-/

theorem low_zero (t : ℕ) {x : ℝ} (e : x≤0) : sliceGain underStock t x = 0 := by
  have h (k i : ℕ) : underStock x (U k i) = stock (exp x) :=
    min_eq_right (stock_mono ((exp_le_one_iff.mpr e).trans (one_le_U ..)))
  simp only [sliceGain,delta,observe,h,average_const,sub_self]

noncomputable def ceiling (m : ℕ) := log (3/2)*(m+1:ℕ)

theorem high_zero (m : ℕ) {x : ℝ} (e : ceiling m ≤ x) : sliceGain overStock m x = 0 := by
  have h (k : ℕ) (l : k≤m+1) (i : ℕ) : overStock x (U k i) = 0 := by
    refine max_eq_right (sub_nonpos.mpr (stock_mono ?_))
    apply (U_mono i l).trans
    apply le_trans _ (exp_le_exp.mpr e)
    change U (m+1) i ≤ exp (ceiling m)
    rw [ceiling,mul_comm,exp_natCast_mul,exp_log (by norm_num),div_pow,U]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (Collatz.FirstRows.profile_bounds (m+1) i).2) (by positivity)
  simp only [sliceGain,delta,observe,h _ (le_refl _),h _ (Nat.le_succ m),average_const,sub_self]

theorem added_nonneg (m : ℕ) : 0 ≤ added m := by
  rw [← split_gain m 0]
  exact add_nonneg (low_slice.nonneg ..) (high_slice.nonneg ..)

theorem low_upper (n m : ℕ) (x : ℝ) :
    sliceGain underStock (n+m) x ≤ added m * (1 - bin n x) := by
  have b (y : ℝ) : sliceGain underStock m y ≤ 0*cut 0 y + (-added m)*cut 0 y + added m := by
    unfold cut
    split
    · rename_i h
      rw [low_zero m h]
      linarith
    linarith [split_gain m y,high_slice.nonneg m y]
  have p := roll_le b n x
  rw [roll_linear] at p
  unfold bin
  exact (low_slice.move ..).trans (by linarith only [p])

theorem high_upper (n m : ℕ) (x : ℝ) :
    sliceGain overStock (n+m) x ≤ added m * bin n (x-ceiling m) := by
  have b (y : ℝ) :
      sliceGain overStock m y ≤ added m * cut (ceiling m) y + 0*cut 0 y + 0 := by
    unfold cut
    split
    · linarith [split_gain m y,low_slice.nonneg m y]
    rename_i h
    rw [high_zero m (le_of_not_ge h)]
    simp
  have p := roll_le b n x
  rw [roll_linear,roll_cut] at p
  exact (high_slice.move ..).trans (by linarith only [p])

end CollatzAnalysis.Table
