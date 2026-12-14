import CollatzAnalysis.GapSeries

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# A quadratic form with a strict lower bound

Index a finite matrix by arbitrary natural shifts. Each row
has diagonal entry one. The other entries are nonnegative,
and each positive gap occurs at most once on each side.
Consequently their sum is strictly below one. The constants
in the resulting bounds do not depend on the number of shifts.
-/

def gap (i j : ℕ) := i-j+(j-i)
def off (i j : ℕ) := if i=j then 0 else rho (gap i j)

theorem gap_symm (i j : ℕ) : gap i j = gap j i := Nat.add_comm ..

theorem off_symm (i j : ℕ) : off i j = off j i := by
  simp only [off,gap_symm i j,eq_comm (a := i)]

theorem off_nonneg (i j : ℕ) : 0≤off i j := by
  rw [off]; split
  · exact le_rfl
  exact rho_nonneg _

theorem one_side (i : ℕ) (S : Finset ℕ)
    (h : (∀ j ∈ S, j < i) ∨ (∀ j ∈ S, i < j)) :
    ∑ j ∈ S, off i j ≤ 296/625 := by
  let f := fun j => gap i j - 1
  have l : Set.InjOn f S := by
    intro x hx y hy e
    change x ∈ S at hx
    change y ∈ S at hy
    unfold f gap at e
    rcases h with p|p <;> have := p x hx <;> have := p y hy <;> omega
  have b := sum_rho (S.image f)
  rw [sum_image l] at b
  apply le_of_eq_of_le _ b
  apply sum_congr rfl
  intro j hj
  have p : j < i ∨ i < j := h.imp (fun t => t j hj) (fun t => t j hj)
  rw [off,ite_eq_right (by omega : i≠j)]
  congr 1
  unfold f gap
  omega

theorem row_bound (i : ℕ) (S : Finset ℕ) (hi : i ∈ S) :
    ∑ j ∈ S, off i j ≤ 592/625 := by
  rw [← sum_erase_add _ _ hi,show off i i=0 by simp [off],add_zero,
    ← sum_filter_add_sum_filter_not (S.erase i) (fun j => j < i)]
  have a := one_side i ((S.erase i).filter (fun j => j < i))
    (.inl fun _ h => (mem_filter.mp h).2)
  have b := one_side i ((S.erase i).filter (fun j => ¬j < i))
    (.inr fun j h => by
      obtain ⟨l,p⟩ := mem_filter.mp h
      have := (mem_erase.mp l).1
      omega)
  linarith

def quadratic (S : Finset ℕ) (a : ℕ → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, a i * a j * rho (gap i j)

def normSq (S : Finset ℕ) (a : ℕ → ℝ) := ∑ i ∈ S, (a i)^2

theorem split_diagonal (S : Finset ℕ) (a : ℕ → ℝ) :
    quadratic S a - normSq S a = ∑ i ∈ S, ∑ j ∈ S, a i * a j * off i j := by
  rw [quadratic,normSq,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_erase_add S _ hi,← sum_erase_add S (fun j => a i * a j * off i j) hi]
  simp only [show gap i i = 0 by simp [gap],rho_zero,mul_one,show off i i = 0 by simp [off],
    mul_zero,add_zero,← sq,add_sub_cancel_right]
  apply sum_congr rfl
  intro j hj
  rw [off,ite_eq_right (Ne.symm (mem_erase.mp hj).1)]

theorem off_total (S : Finset ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, (a i)^2 * off i j ≤ 592/625 * normSq S a := by
  rw [normSq,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum,mul_comm (592/625)]
  exact mul_le_mul_of_nonneg_left (row_bound i S hi) (sq_nonneg _)

theorem off_total' (S : Finset ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, (a j)^2 * off i j ≤ 592/625 * normSq S a := by
  rw [sum_comm]
  apply le_of_eq_of_le _ (off_total S a)
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [off_symm]

theorem quadratic_error (S : Finset ℕ) (a : ℕ → ℝ) :
    |quadratic S a - normSq S a| ≤ 592/625 * normSq S a := by
  rw [split_diagonal]
  apply (abs_sum_le_sum_abs _ _).trans
  have b := add_le_add (off_total S a) (off_total' S a)
  rw [← sum_add_distrib] at b
  have e : ∀ x y : ℝ, 2*|x*y| ≤ x^2+y^2 := by
    intro x y
    rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x+y)],by nlinarith [sq_nonneg (x-y)]⟩
  have step : 2*(∑ i ∈ S, |∑ j ∈ S, a i*a j*off i j|) ≤
      592/625 * normSq S a + 592/625 * normSq S a := by
    apply le_trans _ b
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ)≤2)).trans
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (off_nonneg i j),← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (e _ _) (off_nonneg _ _)
  linarith

theorem quadratic_bounds (S : Finset ℕ) (a : ℕ → ℝ) :
    (33/625)*normSq S a ≤ quadratic S a ∧ quadratic S a ≤ (1217/625)*normSq S a := by
  obtain ⟨p,q⟩ := abs_le.mp (quadratic_error S a)
  constructor <;> linarith

end

end CollatzAnalysis.Pairs
