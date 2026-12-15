import CollatzAnalysis.ScoreLog
import Collatz.ScoreSource
import Collatz.TimeEnvelope

/-!
# Record heights on the two clocks

We discharge the three integer hypotheses separately. No
interval computation is used here, including at $k=64$.
The definition of a record still refers to the entire band
of exact $k$-bit starts.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz BandRecord WordGrowth FallClock

theorem limit32 : Score.Limit32 := fun p h s => factor32 p h s

theorem limit63 : Score.FourThirds := fun p h s => high63 p h s

theorem limit96 : ArcBound (2^96) := by
  intro x t hi sp
  by_cases p : 0 < x
  · exact (high96 p hi sp).le
  by_cases z : 0 < t
  · have : 2^96 ≤ x := hi 0 z
    omega
  simp [show t = 0 by omega, show x = 0 by omega, walk,orbit,oddCount]

theorem aligned64 {k : ℕ} (size : 64 ≤ k) (b : ℕ) : Aligned k b :=
  Score.align limit63 size b

theorem running64 {k : ℕ} (size : 64 ≤ k) (b B : ℕ) :
    (∃ u, u ≤ latest k b ∧ B ≤ M k u) ↔ ∃ j, j ≤ b ∧ B ≤ peakMax k j :=
  (aligned64 size b).running (by omega) B

theorem three_times {k b : ℕ} (size : 64 ≤ k)
    (high : ∀ j, j < b → peakMax k j < peakMax k b) :
    ∃ t, t ≤ latest k b ∧ latest k b ≤ t+2 ∧ M k t = peakMax k b ∧
      ∀ i, i < t → M k i < peakMax k b :=
  Score.within_two limit63 size high

theorem record96 {k : ℕ} (size : 96 ≤ k) : RecordBound k :=
  record_bound (by omega) (Nat.pow_le_pow_right (by decide) size) limit96

theorem two_times {k b : ℕ} (size : 96 ≤ k)
    (high : ∀ j, j < b → peakMax k j < peakMax k b) :
    ∃ t, (t = latest k b ∨ t+1 = latest k b) ∧ M k t = peakMax k b ∧
      ∀ i, i < t → M k i < peakMax k b :=
  first_peak (by omega) (record96 size) high

theorem envelope {k : ℕ} (hk : 96 ≤ k) (u : ℕ) :
    (∀ j, j ≤ u → 3^(cutTime k u j-j)*2^(k-1) ≤ 2^cutTime k u j*M k (cutTime k u j)) ∧
    (∀ t, t ≤ u → ∃ j, j ≤ u ∧
      8*(2^cutTime k u j*M k t) < 9*(3^(cutTime k u j-j)*2^k)) :=
  ⟨fun j _ => time_lower (by omega) j _ (Nat.min_le_right _ _),
    fun _ => time_upper (by omega) (record96 hk)⟩

end CollatzAnalysis.ScoreBound
