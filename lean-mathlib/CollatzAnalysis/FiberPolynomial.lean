import CollatzAnalysis.ShiftedCounts

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Every fixed multiplicity has an eventual counting polynomial

Use Mathlib's Gregory–Newton formula to turn the vanishing
forward difference into an explicit rational polynomial.
The variable counts additional rises after the stated bound.
-/

theorem total_formula (d : ℕ) (w : ℕ → ℚ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
      ∀ x : ℕ, P.eval (x:ℚ) = total w d (threshold d+x) := by
  refine ⟨formula d (threshold d) (total w d),formula_degree ..,?_⟩
  exact formula_eval (fun _ h => total_diff w d h)

theorem distinct_formula (d : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
      ∀ x : ℕ, P.eval (x:ℚ) = ((heights d (threshold d+x)).card : ℚ) := by
  simpa only [total_distinct] using total_formula d (fun _ => 1)

theorem histogram_formula (d k : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
      ∀ x : ℕ, P.eval (x:ℚ) = (histogram d k (threshold d+x) : ℚ) := by
  simpa only [total_histogram] using total_formula d (fun m => if m=k then 1 else 0)

theorem actual_formula (d : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
      ∀ x : ℕ, let h := threshold d+x
              P.eval (x:ℚ) = (((bandRows d h).image (walk (h+d))).card : ℚ) := by
  simpa only [all_heights] using distinct_formula d

end

end CollatzAnalysis.Collisions
