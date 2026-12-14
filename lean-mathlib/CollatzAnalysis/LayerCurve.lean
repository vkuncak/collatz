import CollatzAnalysis.SplitGain
import CollatzAnalysis.BinomialMidpoint

/-!
# All heights in one column

The inverse model for the weight of newly reached values has
a distribution function. Compare it directly with the ordinary
binomial score. The error estimate holds at every threshold at
once. Its two terms come from the loss in total weight since
a chosen earlier step and from the width of the score window
at that step.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

theorem bin_dec (t : ℕ) : Antitone (bin t) := by
  intro x y e
  induction t generalizing x y with
  | zero =>
    simp only [bin,roll,cut]
    split_ifs <;> linarith
  | succ t ih =>
    rw [bin_succ,bin_succ]
    linarith [ih (add_le_add_left e (log 2)),ih (sub_le_sub_right e (log (3/2)))]

theorem bin_cap (t : ℕ) (x : ℝ) : bin t x ≤ 1 := by
  induction t generalizing x with
  | zero =>
    simp only [bin,roll,cut]
    split <;> norm_num
  | succ t ih =>
    rw [bin_succ]
    linarith [ih (x+log 2),ih (x-log (3/2))]

theorem bin_shift (n m : ℕ) (x : ℝ) :
    bin (n+m) (x + m*log (3/2)) ≤ bin n x ∧
    bin n x ≤ bin (n+m) (x - m*log 2) := by
  have l := log_pos (by norm_num : (1:ℝ)<3/2)
  have k := log_pos (by norm_num : (1:ℝ)<2)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,Nat.cast_succ,bin_succ,bin_succ (n+m)]
    have h (z : ℝ) (p : x + m*log (3/2) ≤ z) : bin (n+m) z ≤ bin n x :=
      (bin_dec _ p).trans ih.1
    have g (z : ℝ) (p : z ≤ x - m*log 2) : bin n x ≤ bin (n+m) z :=
      ih.2.trans (bin_dec _ p)
    constructor
    · linarith [h (x+((m:ℝ)+1)*log (3/2)+log 2) (by linarith),
      h (x+((m:ℝ)+1)*log (3/2)-log (3/2)) (by linarith)]
    linarith [g (x-((m:ℝ)+1)*log 2+log 2) (by linarith),
      g (x-((m:ℝ)+1)*log 2-log (3/2)) (by linarith)]

theorem bin_cost (t m : ℕ) {x y : ℝ} (h : |x-y|≤(m+1:ℕ)*log 3) :
    bin t x ≤ bin t y + ((m:ℝ)+2)*(2/width t) := by
  have p := log_pos (by norm_num : (1:ℝ)<3)
  have q := width_pos t
  have a := (div_le_iff₀ p).mpr h
  push_cast at a
  have u := (le_abs_self _).trans (bin_modulus t x y)
  rw [← sub_le_iff_le_add']
  exact u.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem bin_bracket (n m : ℕ) (x : ℝ) :
    bin (n+m) x ≤ bin n x + ((m:ℝ)+2)*(2/width (n+m)) ∧
    bin n (x-ceiling m) ≤ bin (n+m) x + ((m:ℝ)+2)*(2/width (n+m)) := by
  have l := log_pos (by norm_num : (1:ℝ)<3/2)
  have k := log_pos (by norm_num : (1:ℝ)<2)
  have r := log_div (by norm_num : (3:ℝ)≠0) (by norm_num : (2:ℝ)≠0)
  constructor
  · refine (bin_cost (n+m) m (x:=x) (y:=x+m*log (3/2)) ?_).trans
      (add_le_add (bin_shift n m x).1 le_rfl)
    rw [abs_le]
    push_cast
    constructor <;> nlinarith
  refine (bin_shift n m (x-ceiling m)).2.trans (bin_cost _ _ ?_)
  rw [abs_le,ceiling]
  push_cast
  constructor <;> nlinarith

noncomputable def loss (m t : ℕ) :=
  added m - added t + added m*((m:ℝ)+2)*(2/width t)

theorem layer_bound {m t : ℕ} (le : m≤t) (x : ℝ) :
    |sliceGain underStock t x - added t * (1 - bin t x)| ≤ loss m t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' le
  have u := added_nonneg m
  have a := added_anti (Nat.le_add_left m n)
  have b := mul_le_mul_of_nonneg_left (bin_bracket n m x).1 u
  have c := mul_le_mul_of_nonneg_left (bin_bracket n m x).2 u
  have d := mul_le_mul_of_nonneg_right a (bin_nonneg (n+m) x)
  have e := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr (bin_cap (n+m) x))
  rw [abs_le,loss]
  constructor
  · linarith only [high_upper n m x,split_gain (n+m) x,c,e]
  linarith only [low_upper n m x,b,d]

theorem loss_limit {K : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) (m : ℕ) :
    Tendsto (loss m) atTop (𝓝 (added m - speed*K)) := by
  have a := (added_limit l).const_sub (added m)
  have b := (width_top.const_div_atTop 2).const_mul (added m*((m:ℝ)+2))
  unfold loss
  simpa only [mul_zero,add_zero] using a.add b

theorem layer_uniform {K : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x : ℝ, |sliceGain underStock t x - added t * (1-bin t x)| < ε := by
  obtain ⟨m,h⟩ := ((added_limit l).eventually (gt_mem_nhds
    (show speed*K < speed*K+ε by linarith))).exists
  have u := (loss_limit l m).eventually (gt_mem_nhds (show added m - speed*K < ε by linarith))
  filter_upwards [u,eventually_ge_atTop m] with t ht e
  exact fun x => (layer_bound e x).trans_lt ht

theorem layer_error {K : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) (x : ℕ → ℝ) :
    Tendsto (fun t => sliceGain underStock t (x t) - added t * (1 - bin t (x t)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε p
  filter_upwards [layer_uniform l p] with t h
  simpa only [Real.dist_eq,sub_zero] using h (x t)

theorem layer_curve {K q : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    {x : ℕ → ℝ} (b : Tendsto (fun t => bin t (x t)) atTop (𝓝 q)) :
    Tendsto (fun t => sliceGain underStock t (x t)) atTop (𝓝 (speed*K*(1-q))) := by
  simpa only [sub_add_cancel,zero_add] using
    (layer_error l x).add ((added_limit l).mul (b.const_sub 1))

end CollatzAnalysis.Table
