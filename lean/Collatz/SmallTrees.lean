import Collatz.SmallPlan

/-!
# One optional native computation

This lemma checks the 385 trees in `Small.plan` using
`native_decide`. It has an extra compiler trust assumption.
The cap of six is enforced by the checker itself. An independent
enumeration of these same roots finds 2,164,894 nodes and
a maximum depth of 58.

Only the stronger small-interval conclusion uses this lemma.
The proof using the elementary growth bound can be read and
built without importing this file.
-/

namespace Collatz.Windows.Small

theorem checked : plan.verify := by native_decide

theorem tested : plan.Tested := Plan.verify_sound checked

end Collatz.Windows.Small
