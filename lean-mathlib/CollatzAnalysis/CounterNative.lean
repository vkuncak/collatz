import CollatzAnalysis.AllBands
import Collatz.ScoreNative

/-!
# The uniform counter with a native finite check

This module combines the input at fewer than 19 bits with the
general theorem. The native check adds compiler trust. The middle
range is conditional on a delay bound independent of that check.
-/

namespace CollatzAnalysis.Comparison

open Collatz Collatz.WordComparison

theorem small_block {k n : ℕ} (hk : 0 < k) (lo : k < 19) (len : n ≤ 2^33) (a : ℕ) :
    runningMax k (a+n) = max (runningMax k a) (scoreBlock 630138897 397573379 k a n) :=
  (small_records checked_scores hk lo _).block shorter hk len

theorem uniform (delay : DelayInput) {k n : ℕ} (hk : 0 < k) (len : n ≤ 2^33) (a : ℕ) :
    runningMax k (a+n) = max (runningMax k a) (scoreBlock 630138897 397573379 k a n) :=
  all_blocks checked_scores (middle_exits delay) hk len a

theorem uniform_short {k n : ℕ} (hk : 0 < k) (len : n ≤ 2500) (a : ℕ) :
    runningMax k (a+n) = max (runningMax k a) (scoreBlock 630138897 397573379 k a n) :=
  table_free checked_scores hk len a

end CollatzAnalysis.Comparison
