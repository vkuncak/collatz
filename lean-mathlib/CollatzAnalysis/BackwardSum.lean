module

public import Mathlib.Analysis.Normed.Group.Tannery
public import CollatzAnalysis.Reals

@[expose] public section

namespace CollatzAnalysis.Survival

open Finset Filter Topology
open scoped Classical
noncomputable section

open Real

/-!
# Adding a triangular array from its last column

The entries at any fixed distance from the last column
have limits. If an absolutely summable bound holds at
these distances uniformly in the row, the limits may
be summed. This is the form of Tannery's theorem for
finite rows, each with its order reversed.
-/

def fromEnd (a : ℕ → ℕ → ℝ) (n j : ℕ) :=
  if j≤n then a n (n-j) else 0

theorem fromEnd_total (a : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑' j, fromEnd a n j = ∑ i ∈ range (n+1), a n i := by
  rw [tsum_eq_sum (s:=range (n+1)) (fun j hj => by
    rw [fromEnd,ite_eq_right (fun h => hj (mem_range.mpr (Nat.lt_succ_of_le h)))]),
    ← sum_range_reflect (a n) (n+1)]
  exact sum_congr rfl fun j h => by
    rw [fromEnd,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp h)),Nat.add_sub_cancel]

theorem backward_sum {a : ℕ → ℕ → ℝ} {g b : ℕ → ℝ} (h : Summable b)
    (d : ∀ j, Tendsto (fun n => a n (n-j)) atTop (𝓝 (g j)))
    (u : ∀ᶠ n in atTop, ∀ j≤n, |a n (n-j)|≤b j) :
    Tendsto (fun n => ∑ i ∈ range (n+1), a n i) atTop (𝓝 (∑' j, g j)) := by
  have p (j : ℕ) : 0≤b j := by
    obtain ⟨n,t,l⟩ := (u.and (eventually_ge_atTop j)).exists
    exact (abs_nonneg _).trans (t j l)
  simp_rw [← fromEnd_total]
  apply tendsto_tsum_of_dominated_convergence h
  · intro j
    apply (d j).congr'
    filter_upwards [eventually_ge_atTop j] with n l
    exact (ite_eq_left l).symm
  filter_upwards [u] with n t j
  rw [Real.norm_eq_abs,fromEnd]
  split
  · exact t j ‹_›
  rw [abs_zero]
  exact p j

theorem back_weight {r : ℝ} (p : 0<r) {j n : ℕ} (l : j≤n) (y : ℝ) :
    r^(n-j)*y/r^n=y/r^j := by
  rw [show r^n=r^(n-j)*r^j by rw [← pow_add,Nat.sub_add_cancel l]]
  exact mul_div_mul_left _ _ (pow_ne_zero _ p.ne')

theorem weighted_backward {r d C : ℝ} (p : 0<r) (q : 0≤d) (lt : d<r)
    {a : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ j, Tendsto (fun n => a n (n-j)) atTop (𝓝 (g j)))
    (u : ∀ᶠ n in atTop, ∀ j≤n, |a n (n-j)|≤C*d^j) :
    Tendsto (fun n => (∑ i ∈ range (n+1), r^i*a n i)/r^n) atTop (𝓝 (∑' j, g j/r^j)) := by
  have m := (summable_geometric_of_lt_one (div_nonneg q p.le)
    ((div_lt_one p).mpr lt)).mul_left C
  have dist (n : ℕ) : (∑ i ∈ range (n+1), r^i*a n i)/r^n=
      ∑ i ∈ range (n+1), r^i*a n i/r^n := by simp only [div_eq_mul_inv,sum_mul]
  simp_rw [dist]
  refine backward_sum (a:=fun n i => r^i*a n i/r^n) (g:=fun j => g j/r^j) m ?_ ?_
  · intro j
    apply ((h j).div_const (r^j)).congr'
    filter_upwards [eventually_ge_atTop j] with n l
    exact (back_weight p l _).symm
  filter_upwards [u] with n t j l
  rw [back_weight p l,abs_div,abs_of_pos (pow_pos p _),div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (t j l) (pow_nonneg p.le _)

end

end CollatzAnalysis.Survival
