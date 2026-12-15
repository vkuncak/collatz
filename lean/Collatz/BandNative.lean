import BandScan

/-!
# The compiled equality

The table and progression test returned true (`Band.checked`).
This one equality uses `native_decide`. The proof that the
test covers all starts (`Band.upper_interval`) takes the
equality as an explicit hypothesis. No compiled result about
other widths or about exact convergence is needed here.
-/

namespace Collatz.Band

theorem checked : run 25 = true := by native_decide

end Collatz.Band
