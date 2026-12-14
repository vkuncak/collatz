import CollatzAnalysis.HighWords
import CollatzAnalysis.Transition

/-!
# The transition for the actual table

Time, cutoff and requested height can all move at once.
It suffices that the number $2^t$ of length-$t$ parity
words be small compared with $N\sqrt{t+1}$. This includes
$N=2^t$ and even allows more words than starts.

The comparison is uniform in height. Therefore only the
conclusion inside the transition window requires the
classical binomial limit.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

structure Fits (N : ℕ → ℕ) : Prop where
  pos : ∀ᶠ t in atTop, 0 < N t
  small : Tendsto (fun t => (2:ℝ)^t/(N t*width t)) atTop (𝓝 0)

theorem dyadic : Fits (fun t => 2^t) where
  pos := Eventually.of_forall (fun _ => by positivity)
  small := by
    apply (width_top.const_div_atTop 1).congr'
    filter_upwards with t
    push_cast
    have := width_pos t
    field_simp

theorem poly_small :
    Tendsto (fun t : ℕ => (t:ℝ)*(t+1)/2^t) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).add
    (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with t
  ring

variable {N : ℕ → ℕ} {x : ℕ → ℝ} {K z q : ℝ}

theorem Fits.extra (p : Fits N) :
    Tendsto (fun t : ℕ => (t:ℝ)*2^t/(N t:ℝ)^2) atTop (𝓝 0) := by
  have h := (p.small.pow 2).mul poly_small
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [p.pos] with t ht
  rw [div_pow,mul_pow,width_sq]
  field_simp

/-- The fraction per start multiplied by $s$, with $s=e^x$. -/
noncomputable def scaledCount (N t : ℕ) (x : ℝ) :=
  exp x * (count N t (exp x) / (N:ℝ))

theorem Fits.error (p : Fits N) (x : ℕ → ℝ) :
    Tendsto (fun t => scaledCount (N t) t (x t) - area t (x t)) atTop (𝓝 0) := by
  have h := (p.small.const_mul 120).add (p.extra.const_mul 5)
  rw [mul_zero,mul_zero,add_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [p.pos] with t ht
  rw [Real.norm_eq_abs]
  exact finite_count ht (exp_pos _).le t

theorem Fits.transfer (p : Fits N)
    (l : Tendsto (fun t => area t (x t)) atTop (𝓝 K)) :
    Tendsto (fun t => scaledCount (N t) t (x t)) atTop (𝓝 K) := by
  simpa only [sub_add_cancel, zero_add] using (p.error x).add l

theorem Fits.above (p : Fits N) (a : Ahead atTop id (fun t => x t - speed*t)) :
    Tendsto (fun t => scaledCount (N t) t (x t)) atTop (𝓝 0) :=
  p.transfer ((above_limits (x:=x) a).1)

theorem Fits.below (p : Fits N) (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (g : Tendsto x atTop atTop) (a : Ahead atTop id (fun t => speed*t - x t)) :
    Tendsto (fun t => scaledCount (N t) t (x t)) atTop (𝓝 K) :=
  p.transfer ((below_limits l g a).1)

theorem Fits.transition (p : Fits N) (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (cl : BinomialLimit z q) (h : Tendsto (fun t => (x t-speed*t)/width t) atTop (𝓝 z)) :
    Tendsto (fun t => scaledCount (N t) t (x t)) atTop (𝓝 (K*q)) :=
  p.transfer (profile_transition l cl h).1

theorem dyadic_center (cl : BinomialLimit 0 (1/2)) :
    ∃ K : ℝ, 1/4000 ≤ K ∧ K≤1 ∧ Tendsto (fun s => s*E s) atTop (𝓝 K) ∧
      Tendsto (fun t => scaledCount (2^t) t (speed*t)) atTop (𝓝 (K/2)) := by
  obtain ⟨K,a,b,l,m,_⟩ := midpoint cl
  exact ⟨K,a,b,l,dyadic.transfer m⟩

/-!
## Integer cutoffs at the center

Every four steps multiply the starting cutoff by 16 and the
central height by 27. Thus the central count has a particularly
simple statement without logarithms or any rounding of heights.
-/

def central (n : ℕ) :=
  ((destinations (16^n) (4*n)).filter (fun y => 27^n ≤ y)).card

theorem central_exp (n : ℕ) :
    exp (speed*(4*n:ℕ)) = (27:ℝ)^n/16^n := by
  push_cast
  rw [speed_formula,show (3/4*log 3-log 2)*(4*n) = (n:ℝ)*(3*log 3)-(n:ℝ)*(4*log 2) by ring,
    exp_sub,exp_natCast_mul,exp_natCast_mul]
  have a : exp (3*log 3)=27 := by
    rw [show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,exp_natCast_mul,exp_log (by norm_num)]
    norm_num
  have b : exp (4*log 2)=16 := by
    rw [show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,exp_natCast_mul,exp_log (by norm_num)]
    norm_num
  rw [a,b]

theorem central_eq (n : ℕ) :
    scaledCount (2^(4*n)) (4*n) (speed*(4*n:ℕ)) = central n * ((27:ℝ)/256)^n := by
  have e : (2:ℕ)^(4*n)=16^n := by rw [pow_mul];norm_num
  rw [scaledCount,central_exp,e]
  have h : count (16^n) (4*n) ((27:ℝ)^n/16^n) = central n := by
    unfold count central
    congr 2
    ext y
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_div_cancel₀ _ (by positivity)]
    norm_cast
  rw [h,div_pow,show (256:ℝ)=16^2 by norm_num,← pow_mul,pow_mul']
  push_cast
  ring

theorem central_limit (cl : BinomialLimit 0 (1/2)) :
    ∃ K : ℝ, 1/4000≤K ∧ K≤1 ∧ Tendsto (fun s => s*E s) atTop (𝓝 K) ∧
      Tendsto (fun n => central n * ((27:ℝ)/256)^n) atTop (𝓝 (K/2)) := by
  obtain ⟨K,a,b,c,l⟩ := dyadic_center cl
  have top : Tendsto (fun n : ℕ => 4*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (by intro n; dsimp; omega) tendsto_id
  exact ⟨K,a,b,c,(l.comp top).congr (fun n => central_eq n)⟩

end CollatzAnalysis.Table
