import CollatzAnalysis.Rhin
import CollatzAnalysis.PowerSeparation

/-!
# A loss over every pair of landings

For a landing from the section, divide the rescaled endpoint
by its sharp one-jump upper bound. The positive part is called
`efficiency`, with value zero for a jump to 1 or a start outside
the section. One jump can attain 1. In each consecutive pair,
at least one efficiency is strictly less than two thirds.

The older argument assumed an explicit estimate of Rhin. We can
now apply its geometric part to the unconditional power gap.
This controls the product of efficiencies. It does not compare
the final endpoint with the initial start.
-/

namespace CollatzAnalysis.NoRepeat

open Collatz Collatz.LandingCost

theorem after_power {y a : ℕ} (mem : InS y) (low : 2 ≤ a)
    (hit : 4*y+1=3^(a+2)) :
    value (landing y) < 2/3*capacity y :=
  after_power_of_gap power_gap mem low hit

theorem consecutive {x : ℕ} (mem : InS x) (next : InS (landing x)) :
    value (landing x) < 2/3*capacity x ∨
    value (landing (landing x)) < 2/3*capacity (landing x) :=
  consecutive_of_gap power_gap mem next

theorem pair (x : ℕ) : efficiency x * efficiency (landing x) < 2/3 :=
  efficient_pair_of_gap power_gap x

theorem fraction_bound (n x : ℕ) :
    fraction n x ≤ (2/3:ℝ)^(n/2) ∧ (2 ≤ n → fraction n x < (2/3:ℝ)^(n/2)) :=
  fraction_bound_of_gap power_gap n x

end CollatzAnalysis.NoRepeat
