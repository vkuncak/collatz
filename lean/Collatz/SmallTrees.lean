import Collatz.SmallPlan

/-!
# One optional native computation

This lemma checks the 385 trees in `Windows.Small.plan` using
`native_decide`. It has an extra compiler trust assumption.
The cap of six is enforced by the checker itself. An independent
enumeration of these same roots finds 2,164,894 nodes and
a maximum depth of 58.

The [proof of 23 visits](results.html#r-local-periods) uses this
lemma (`Windows.Small.checked`). The proof of 17 uses the
elementary growth bound and can be built without this file.
-/

namespace Collatz.Windows.Small

theorem checked : plan.verify := by native_decide

theorem tested : plan.Tested := Plan.verify_sound checked

end Collatz.Windows.Small
