import CollatzAnalysis.HeightMass

/-!
# From an average to the next term

For a sequence with decreasing increments, the slope on
$[t,2t]$ and the slope on $[0,t]$ bound the next increment
from below and above. This lets us pass from the accumulated
weight of all discoveries to the weight at just one time.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits

noncomputable def delta (f : ℕ → ℝ) (t : ℕ) := f (t+1) - f t

theorem secant {f : ℕ → ℝ} (h : Antitone (delta f)) (m n : ℕ) :
    n * delta f (m+n) ≤ f (m+n) - f m ∧ f (m+n) - f m ≤ n * delta f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := h (show m+n ≤ m+n.succ by omega)
    have b := h (show m ≤ m+n by omega)
    have e : f (m+n.succ) = f (m+n) + delta f (m+n) := by
      rw [Nat.add_succ,delta];ring
    rw [e,Nat.cast_succ]
    constructor
    · linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n)]
    linarith

theorem slope {f : ℕ → ℝ} (h : Antitone (delta f)) {a : ℝ}
    (l : Tendsto (fun t => f t / t) atTop (𝓝 a)) :
    Tendsto (delta f) atTop (𝓝 a) := by
  have t2 : Tendsto (fun t : ℕ => t+t) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => Nat.le_add_right ..) tendsto_id
  have p := ((l.comp t2).const_mul 2).sub l
  have q := l.sub (tendsto_natCast_atTop_atTop.const_div_atTop (f 0))
  rw [show 2*a-a=a by ring] at p
  rw [sub_zero] at q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' p q
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    have u : (0:ℝ)<t := by exact_mod_cast ht
    have r := (secant h t t).2
    simp only [Function.comp_apply,Nat.cast_add]
    rw [show 2*(f (t+t)/((t:ℝ)+t))-f t/t=(f (t+t)-f t)/t by field_simp;ring]
    exact (div_le_iff₀ u).mpr (by linarith)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have u : (0:ℝ)<t := by exact_mod_cast ht
  have r := (secant h 0 t).1
  simp only [Nat.zero_add] at r
  rw [← sub_div]
  exact (le_div_iff₀ u).mpr (by linarith)

/-!
## The weight added at the next deadline

In the comparison of two successive inverse profiles, squaring
a multiplier contributes $1/4$ on the even branch. The other
branch has factor $9/4$ on one third of all roots. These
weights add to one, so the gain cannot increase.
-/

noncomputable def weight (t : ℕ) := square t/2

noncomputable def added := delta weight

theorem weight_eq (t : ℕ) : weight t = observe (fun z => max z 0 ^ 2 / 2) t := by
  have e (i : ℕ) : max (U t i) 0 = U t i :=
    max_eq_left (zero_le_one.trans (one_le_U ..))
  simp only [weight,square,observe,e,average,← Finset.sum_div]
  ring

theorem added_anti : Antitone added := by
  have mono : Monotone (fun z : ℝ => max z 0 ^ 2 / 2) := by
    intro x y h
    dsimp
    gcongr
  have a (z : ℝ) : max (z/2) 0 ^ 2 / 2 = 1/4*(max z 0 ^ 2 / 2) := by
    rw [show z/2=1/2*z by ring,
      show max (1/2*z) 0=1/2*max z 0 by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),mul_zero]]
    ring
  have b (z : ℝ) : max (3*z/2) 0 ^ 2 / 2 = 9/4*(max z 0 ^ 2 / 2) := by
    rw [show 3*z/2=3/2*z by ring,
      show max (3/2*z) 0=3/2*max z 0 by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤3/2),mul_zero]]
    ring
  apply antitone_nat_of_succ_le
  intro t
  have f := branch_change mono (Nat.le_succ t)
  simp only [added,delta,weight_eq,observe]
  simp only [observe,b] at f
  simp only [a,average_scale] at f
  linarith

theorem added_limit {K : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto added atTop (𝓝 (speed*K)) :=
  slope (f:=weight) added_anti (half_square_limit l)

end CollatzAnalysis.Table
