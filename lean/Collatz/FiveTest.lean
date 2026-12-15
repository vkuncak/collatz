import Collatz.FiveSearch

/-!
# What Lean computes

The combined check (`Five.checked`) uses
`native_decide`. It evaluates a bounded walk at
each small start and introduces one compiled
decision axiom. The sample tests in the first
section use kernel reduction.

See the [independent script](https://github.com/vkuncak/collatz/blob/main/research_directions/inverse-error-2026-12-15/check_five.py)
for the five samples, the individual deadlines
and the exact examples.
-/

namespace Collatz.Five

theorem checked : pass=true := by native_decide

end Collatz.Five
