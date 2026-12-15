import Collatz.GapSolid
/-!
# What the computation certifies

One `native_decide` check (`Gap.checked`) certifies
the ten empty tables, the restriction on even steps
at gap six and the direct small cases. Its additional
axiom is recorded in the
[Lean receipt](https://github.com/vkuncak/collatz/blob/main/lean/gap_verification.txt).
The [independent check](https://github.com/vkuncak/collatz/blob/main/research_directions/inverse-error-2026-12-15/check_gap.py)
also gives the intermediate sizes.

We will now explain **why six is different** and find
the growth rate of the required waiting time. The
examples below use no compiled decision axiom.
-/

namespace Collatz.Gap

theorem checked : pass=true := by native_decide

end Collatz.Gap
