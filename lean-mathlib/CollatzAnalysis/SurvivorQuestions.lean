import Collatz.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Interval

namespace CollatzAnalysis.SurvivorQuestions

open Collatz Filter

/-- The actual high-block starts surviving all meetings with strictly smaller
positive starts by the rival's deadline. Both paths use the shortcut clock. -/
noncomputable def survivors (n d c : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2^n) (2^(n+1))).filter fun x =>
    ¬ ∃ y j : ℕ, 0 < y ∧ y < x ∧ j ≤ d+c ∧ walk j y = walk d x

/-- Binary entropy at the fraction of rises where the shortcut multiplier
has zero logarithmic drift. -/
noncomputable def criticalEntropy : ℝ :=
  let p := Real.log 2 / Real.log 3
  Neg.neg (p * Real.log p + (1-p) * Real.log (1-p)) / Real.log 2

/-- The base-two log of one plus the survivor count, divided by input width. -/
noncomputable def logRate (n d c : ℕ) : ℝ :=
  Real.log (1 + ((survivors n d c).card : ℝ)) / ((n : ℝ) * Real.log 2)

/-- If $m(n)+c(n)=o(n)$, the count with observation date $n+m(n)$ and
rival deadline $n+m(n)+c(n)$ has logarithmic rate $H_2(\log_3 2)$.
Adding 1 makes the logarithm defined even when the finite count is zero. -/
def NearWidthExponent : Prop :=
  ∀ m c : ℕ → ℕ,
    Tendsto (fun n : ℕ => ((m n : ℝ) + c n) / n) atTop (nhds 0) →
    Tendsto (fun n : ℕ => logRate n (n + m n) (c n)) atTop (nhds criticalEntropy)

/-- Some fixed linear budgets in bit length leave only subexponentially
many survivors. The observation date is $an$ and the rival gets $bn$
additional steps. Larger budgets preserve any existing meeting, so integer
multiples suffice for this existential question. -/
def SubexponentialAtLinearBudget : Prop :=
  ∃ a b : ℕ, 1 < a ∧ Tendsto (fun n : ℕ => logRate n (a*n) (b*n)) atTop (nhds 0)

end CollatzAnalysis.SurvivorQuestions
