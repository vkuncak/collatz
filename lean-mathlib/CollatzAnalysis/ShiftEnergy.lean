import CollatzAnalysis.ShiftProducts

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# No cancellation of the order of growth by a fixed linear combination

Expand each square, use the product theorem with translated
intervals, and then sum over the fixed finite set of shifts.
The uniform bounds for the limiting quadratic form are
independent of the choice of shifts and coefficients.
-/

def energy (S : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) :=
  ∑ x ∈ range (2^n), (∑ i ∈ S, a i * Collatz.walk n (x+i))^2

def normalized (S : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) := energy S a n / 10^n

theorem energy_eq (S : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) :
    normalized S a n = ∑ i ∈ S, ∑ j ∈ S, a i * a j * entry i j n := by
  unfold normalized energy entry
  simp only [sq,sum_mul_sum]
  simp only [sum_div,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  ring

theorem energy_limit (S : Finset ℕ) (a : ℕ → ℝ) :
    Tendsto (normalized S a) atTop (𝓝 (quadratic S a * (1/3:ℝ))) := by
  rw [quadratic,sum_mul]
  simp only [sum_mul,mul_assoc]
  have t := tendsto_finsetSum S fun i _ => tendsto_finsetSum S fun j _ =>
    ((entry_limit i j).const_mul (a j)).const_mul (a i)
  apply t.congr
  intro n
  simp only [energy_eq,mul_assoc]

def relative (S : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) := energy S a n / products 0 n

theorem relative_limit (S : Finset ℕ) (a : ℕ → ℝ) :
    Tendsto (relative S a) atTop (𝓝 (quadratic S a)) := by
  have p := (energy_limit S a).div one_column (by norm_num)
  rw [mul_div_cancel_right₀ _ (by norm_num : (1/3:ℝ)≠0)] at p
  apply p.congr
  intro n
  change normalized S a n / cross 0 n = relative S a n
  rw [relative,products_sum,normalized,cross_exact,div_div_div_cancel_right₀ (by positivity)]

theorem no_cancellation (S : Finset ℕ) (a : ℕ → ℝ) :
    ∃ q : ℝ, (33/625)*normSq S a ≤ q ∧ q ≤ (1217/625)*normSq S a ∧
      Tendsto (relative S a) atTop (𝓝 q) :=
  ⟨quadratic S a,(quadratic_bounds S a).1,(quadratic_bounds S a).2,relative_limit S a⟩

end

end CollatzAnalysis.Pairs
