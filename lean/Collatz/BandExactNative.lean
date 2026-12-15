import BandExactScan

/-!
# A second, independent test

The exact arithmetic test (`Band.checkedExact`) uses
`native_decide`. This separate equality needs no compiled
check of the unsigned loop. Reusing the formulas for
the cuts does not require reusing either of its deadlines.
-/

namespace Collatz.Band

theorem checkedExact : exactScan 81 H H 1 1 (L-H)=true := by native_decide

end Collatz.Band
