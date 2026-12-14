import Collatz.SmallTrees
import CollatzAnalysis.Periods17

/-!
# The additional conclusion using native evaluation

Here the full list of small windows has been checked by
`Windows.Small.checked`. Its use of `native_decide` adds one
compiler trust assumption. There is no assumption about coverage
beyond the interval checked by the kernel. The separate proof
of 17 visits remains available without importing this module.
-/

namespace CollatzAnalysis.Lap

open Collatz

theorem periods23 : LapPeriod.Periods 23 :=
  LapPeriod.transfer (by decide) verified22 (local23 Windows.Small.tested)

theorem index_period {k i : ℕ} (pk : 0<k) (pi : 0 < i) (loop : orbit indexStep i k=k) :
    23 ≤ i := periods23.indices pk pi loop

end CollatzAnalysis.Lap
