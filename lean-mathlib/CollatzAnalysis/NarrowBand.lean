import CollatzAnalysis.TimeCut

/-!
# Adding small errors in a moving window

Suppose the $i$th error in row $t$ is bounded uniformly by
$r_i\to0$. The sum of absolute errors is then $o(t)$.
If the errors also decay like $(t+1)/d^2$ with distance $d$
from some center, their sum is $o(\sqrt{t+1})$. The center
can change arbitrarily between rows.

Use a wide window, of width $a\sqrt{t+1}$ with $a\ge1$.
Over its middle we use the fact that the errors eventually
fall below $1/a^2$. Outside, we use the square decay.
One telescoping bound works in both regions.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits

def gapSteps (i j : ℕ) := i-j+(j-i)

noncomputable def window (C a : ℝ) (t d : ℕ) :=
  4*(C+1)*width t^2/(a*width t + d)

theorem window_step {C a e : ℝ} {t d : ℕ} (p : 0≤e) (b : 1≤a)
    (small : a^2*e≤1) (far : (d:ℝ)^2*e ≤ C*width t^2) :
    e ≤ window C a t d - window C a t (d+1) := by
  have z := width_one t
  have w := width_pos t
  have lo : 1 ≤ a*width t + d :=
    one_le_mul_of_one_le_of_one_le b z |>.trans (le_add_of_nonneg_right (by positivity))
  have u := mul_le_mul_of_nonneg_right small (sq_nonneg (width t))
  have v := mul_le_mul_of_nonneg_right (show (a*width t+d)^2 ≤
    2*((a*width t)^2+(d:ℝ)^2) by nlinarith [sq_nonneg (a*width t-d)]) p
  have h := mul_le_mul_of_nonneg_right (show a*width t+d+1 ≤ 2*(a*width t+d) by linarith)
    (mul_nonneg p (by linarith : 0≤a*width t+d))
  rw [window,window,Nat.cast_add,Nat.cast_one,← add_assoc]
  field_simp
  linarith only [far,u,v,h]

theorem window_nn {C a : ℝ} (p : 0≤C) (q : 1≤a) (t d : ℕ) :
    0 ≤ window C a t d := by
  have := width_pos t
  unfold window
  positivity

theorem window_dec {C a : ℝ} (p : 0≤C) (q : 1≤a) (t : ℕ) :
    Antitone (window C a t) := by
  intro i j h
  have := width_pos t
  unfold window
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

theorem window_sum {C a : ℝ} (p : 0≤C) (q : 1≤a) (t k : ℕ) :
    (∑ i ∈ range t, (window C a t (gapSteps k i) -
      window C a t (gapSteps k i+1))) ≤ 2 * window C a t 0 := by
  let v := window C a t
  let f (i : ℕ) := v (k+1-i) - v (i-k)
  have d : Antitone v := window_dec p q t
  have n : ∀ i, 0≤v i := window_nn p q t
  have h : (∑ i ∈ range t, (v (gapSteps k i)-v (gapSteps k i+1))) ≤
      ∑ i ∈ range t, (f (i+1)-f i) := by
    apply sum_le_sum
    intro i _
    unfold f gapSteps
    rcases lt_or_ge i k with u|u
    · rw [show i+1-k=0 by omega,show i-k=0 by omega,
        show k+1-(i+1)=k-i by omega,show k+1-i=k-i+1 by omega,add_zero]
      linarith
    rw [show k-i=0 by omega,zero_add,show i+1-k=i-k+1 by omega]
    linarith [d (show k+1-(i+1)≤k+1-i by omega)]
  apply h.trans
  rw [sum_range_sub]
  change f t - f 0 ≤ 2*v 0
  unfold f
  linarith [d (Nat.zero_le (k+1-t)),d (Nat.zero_le (0-k)),n (t-k),n (k+1-0)]

theorem window_bound {C a : ℝ} {t k m : ℕ} {e r : ℕ → ℝ}
    (p : 0≤C) (q : 1≤a)
    (nn : ∀ i, 0≤r i) (small : ∀ i≥m, a^2*r i≤1)
    (near : ∀ i<t, 0≤e i ∧ e i≤r i)
    (far : ∀ i<t, (gapSteps k i:ℝ)^2*e i ≤ C*width t^2) :
    ∑ i ∈ range t, e i ≤ ∑ i ∈ range m, r i + 8*(C+1)/a*width t := by
  let v := window C a t
  have h : ∑ i ∈ range t, e i ≤
      ∑ i ∈ range t, ((if i<m then r i else 0) +
        (v (gapSteps k i) - v (gapSteps k i+1))) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨u,w⟩ := near i (mem_range.mp hi)
    split
    next b =>
      exact w.trans (le_add_of_nonneg_right (sub_nonneg.mpr
        (window_dec p q t (Nat.le_succ _))))
    next b =>
      rw [zero_add]
      exact window_step u q ((mul_le_mul_of_nonneg_left w (sq_nonneg a)).trans
        (small i (by omega))) (far i (mem_range.mp hi))
  rw [sum_add_distrib,← sum_filter] at h
  apply h.trans
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    exact fun i _ _ => nn i
  apply (window_sum p q t k).trans
  have := width_pos t
  simp only [window,Nat.cast_zero,add_zero]
  field_simp
  exact le_of_eq (by ring)

theorem narrow_band {k : ℕ → ℕ} {e : ℕ → ℕ → ℝ} {r : ℕ → ℝ} {C : ℝ}
    (p : 0≤C) (nn : ∀ i, 0≤r i) (lim : Tendsto r atTop (𝓝 0))
    (near : ∀ t i, i<t → 0≤e t i ∧ e t i≤r i)
    (far : ∀ t i, i<t → (gapSteps (k t) i:ℝ)^2*e t i ≤ C*width t^2) :
    Tendsto (fun t => (∑ i ∈ range t, e t i)/width t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  have vv : Tendsto (fun a : ℝ => 8*(C+1)/a) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  obtain ⟨a,q,h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (vv.eventually (gt_mem_nhds (half_pos pos)))).exists
  change 8*(C+1)/a < ε/2 at h
  have b := lim.const_mul (a^2)
  rw [mul_zero] at b
  obtain ⟨m,u⟩ := eventually_atTop.1 (b.eventually (gt_mem_nhds zero_lt_one))
  have v := width_top.const_div_atTop (∑ i ∈ range m, r i)
  filter_upwards [v.eventually (gt_mem_nhds (half_pos pos))] with t d
  have w := width_pos t
  have z := window_bound (k:=k t) p q nn (fun i g => (u i g).le) (near t) (far t)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg
    (sum_nonneg fun i hi => (near t i (mem_range.mp hi)).1) w.le)]
  apply (div_le_div_of_nonneg_right z w.le).trans_lt
  rw [add_div,mul_div_cancel_right₀ _ w.ne']
  linarith

end CollatzAnalysis.Table
