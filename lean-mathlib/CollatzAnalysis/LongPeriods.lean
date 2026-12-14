import Collatz.LongPlan
import CollatzAnalysis.PlanPrice
import CollatzAnalysis.RestartCost

/-!
# From the sixteen rows to a period bound

The table in `Windows.Long` lowers the exponential coefficient to
$1.97$. The room for the last comparison is small. We use
$1.97(317/200)^{97} < 4.99\cdot10^{19}$, with the rational numbers
kept exact in the proof. The additive term only needs to cover
$100(317/200)^8$.

There are two separate inputs to `periods98`. Convergence below
$2^{71}$ forces a large minimum. The finite check
`Windows.Long.Remaining` bounds the rate at which successive
climbs can grow. The theorem `ninety_eight` uses only the second
input if we start from a cycle whose minimum is already large.
-/

namespace CollatzAnalysis.Lap

open Collatz Ledger Windows FloorRank VisitPieces

set_option maxRecDepth 4000

theorem longRule (remaining : Windows.Long.Remaining) : Rule (1970/1000) := by
  intro m i hi high again small
  have t : ∀ j : Fin 5, threshold j≤45*2^(69+Long.offset j) := by decide +kernel
  have start := Long.begin_at hi (lt_of_lt_of_le small (t ⟨i,by omega⟩))
  have limit : (100000:ℝ)/1000*rate^Long.plan.cap ≤ 10^7 := by
    norm_num [Long.plan,rate]
  have room : i<Long.plan.rows+Long.plan.cap := by change i<16+8; omega
  exact control_of_plan Long.ready (Long.tested remaining) Long.priced limit
    room high again start

theorem ninety_eight {x P : ℕ} (c : MinCycle x P) (floor : 2^71≤x)
    (remaining : Windows.Long.Remaining) : 98≤arrivals P x := by
  have f : Fits 97 (1970/1000) :=
    ⟨by decide,by norm_num,by norm_num,by norm_num [rate]⟩
  exact Lap.visits c floor (longRule remaining) f

theorem periods98 (verified : LapPeriod.Below (2^71)) (remaining : Windows.Long.Remaining) :
    LapPeriod.Periods 98 :=
  LapPeriod.transfer (by decide) verified (fun c h => ninety_eight c h remaining)

end CollatzAnalysis.Lap
