import Collatz.PrefixMerge
import CollatzAnalysis.SmallGap

/-!
# A bound for every nontrivial cycle

The initial interval through $2^{22}$ is already proved by
`Prefix.reaches22`. It was checked by kernel reduction. We
can now close the proof with **no remaining mathematical or
computational premises**. A nontrivial shortcut cycle contains
at least 17 visits to $20\bmod27$, and a positive cycle of
the index map has period at least 17.

As a concrete example, the last theorem applies directly to a
call of the loop evaluator. It does not need to know the minimum
reached between successive calls.
-/

namespace CollatzAnalysis.Lap

open Collatz

theorem verified22 : LapPeriod.Below (2^22) :=
  fun x pos lt => Prefix.reaches22 x pos lt.le

theorem periods17 : LapPeriod.Periods 17 :=
  LapPeriod.transfer (by decide) verified22 local17

theorem no_short_loop {x i : ℕ} (pos : 0 < i) (short : i<17) : jumps i x≠some x :=
  fun h => Nat.not_le_of_lt short (periods17.evaluator pos h)

end CollatzAnalysis.Lap
