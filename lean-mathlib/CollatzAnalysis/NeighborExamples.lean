import CollatzAnalysis.NeighborDifferences
import Collatz.HeightNeighbors

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# Link the executable examples to the limit theorems

The book computes natural-number sums as lists. Here are the
identities with the finite sets in the proof, including both
directions of the truncated subtraction in the difference.
-/

theorem products_sum (d n : ℕ) : products d n = unscaled d n := tally_sum ..

theorem differences_sum (n : ℕ) : (differences n:ℝ) = changes n := by
  rw [differences,tally_sum,Nat.cast_sum,changes]
  apply sum_congr rfl
  intro x _
  have r (a b : ℕ) : (((a-b+(b-a))^2:ℕ):ℝ) = ((b:ℝ)-a)^2 := by
    rcases le_total a b with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_pow,Nat.cast_sub h]
    rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_pow,Nat.cast_sub h,sub_sq_comm]
  exact r ..

theorem neighbor_ratios (d : ℕ) :
    Tendsto (fun n => (products d n:ℝ)/products 0 n) atTop (𝓝 (rho d)) := by
  simpa only [products_sum] using neighbors d

theorem adjacent_difference :
    Tendsto (fun n => (differences n:ℝ)/products 0 n) atTop (𝓝 (2*(1-rho 1))) := by
  simpa only [differences_sum,products_sum] using changes_limit

end

end CollatzAnalysis.Pairs
