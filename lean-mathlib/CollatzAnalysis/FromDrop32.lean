import Collatz.DropNative
import Collatz.StepCounts
import CollatzAnalysis.DropLength32
import CollatzAnalysis.DropVisits32

/-!
# Period bounds with the new finite interval discharged

The two imported mathematical arguments take a lower bound
on the cycle minimum. The only numerical trajectory check
used below is the one in Chapter 44. No external interval or
additional native tree test is assumed.

In particular, a positive cycle of the landing index map
$F$ has at least 33 steps. A nontrivial shortcut cycle has
at least 125,743 shortcut steps and 79,335 odd inputs.
On the ordinary clock those lower bounds add to 205,078.
-/

namespace CollatzAnalysis.FromDrop32

open Collatz

theorem verified : LapPeriod.Below (2^32) :=
  fun _ pos lt => DropScan.reaches32 pos lt.le

theorem length {x P : ℕ} (cycle : NontrivialCycle x) (pos : 0 < P) (loop : walk P x=x) :
    125743 ≤ P ∧ 79335 ≤ oddCount P x :=
  DropLength32.length verified cycle pos loop

theorem ordinary_length {x n : ℕ} (cycle : NontrivialOrdinaryCycle x) (pos : 0 < n)
    (loop : orbit ordinary n x=x) : 205078 ≤ n :=
  StepCounts.transfer (P:=125743) (O:=79335) (fun c h l => length c h l) cycle pos loop

theorem periods : LapPeriod.Periods 33 :=
  LapPeriod.transfer (by decide) verified DropVisits32.visits

theorem index_period {k i : ℕ} (pk : 0 < k) (pi : 0 < i) (loop : orbit indexStep i k=k) :
    33 ≤ i := periods.indices pk pi loop

end CollatzAnalysis.FromDrop32
