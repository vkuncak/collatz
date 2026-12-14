import CollatzAnalysis.ScoreRanges
import Collatz.SmallScores

/-!
# The same counter for every bit length

For $k\ge64$ the high-stretch theorem alone suffices. Below 19 bits
we can test the necessary record condition by a short scan. In the
intermediate bands we need a bound on *how long* a row could still
set a new record, not an accuracy theorem for billions of steps.

We isolate the external input `DelayInput`. It follows from the
ordinary delay record 2456 at 28019077177231758495, provided
[the record table](https://www.ericr.nl/wondrous/delrecs.html) is
complete up to that entry. A shortcut step uses one or two
ordinary steps. No claim about table completeness is checked here.
-/

namespace CollatzAnalysis.Comparison

open Collatz Collatz.LastSource Collatz.WordComparison Collatz.WordGrowth

theorem medium_gap : GapThrough 2500 1024 := by
  intro t h _ le _ lt
  apply Suffix.from_log (by decide) lt
  intro p
  have cert : Farey.check 1539 971 1054 665 2593 (1/1024) := by decide +kernel
  have a := Farey.lower cert p (by omega)
  push_cast at a ⊢
  exact a

theorem at_19 : Accurate (2^19) 2500 := accurate medium_gap (by decide) (by decide)

/-- A sufficient delay premise, in shortcut time. -/
def DelayInput : Prop := ∀ x, 0 < x → x < 2^64 → ∃ i, i ≤ 2456 ∧ walk i x = 1

/-- The weaker exit information actually used. -/
def MiddleExits : Prop := ∀ k, 19 ≤ k → k < 64 → ExitBy k 2500

theorem middle_exits (delay : DelayInput) : MiddleExits := by
  intro k lo hi x sx
  have a : 2^18 ≤ x := (Nat.pow_le_pow_right (by decide) (show 18 ≤ k-1 by omega)).trans sx.1
  have b := sx.2.trans_le (Nat.pow_le_pow_right (by decide) hi.le)
  obtain ⟨i,le,h⟩ := delay x (by omega) b
  refine ⟨i,?_,by omega,?_⟩
  · by_contra! bad
    rw [show i=0 by omega] at h
    change x=1 at h
    omega
  rw [h]
  exact lt_trans (show 1<x by omega) sx.2

theorem shorter : Separates 630138897 397573379 (2^33) :=
  fun t h tp le => short_counter t h tp (le.trans (by decide))

theorem all_records (finite : SmallCheck) (exit : MiddleExits) {k : ℕ} (hk : 0 < k) :
    RecordScores 630138897 397573379 k (2^33) := by
  by_cases lo : k < 19
  · exact small_records finite hk lo _
  by_cases hi : k < 64
  · exact (exit k (by omega) hi).records hk at_19
      (Nat.pow_le_pow_right (by decide) (by omega)) shorter (by decide)
  exact at_64.records shorter hk (Nat.pow_le_pow_right (by decide) (by omega))

theorem all_blocks (finite : SmallCheck) (exit : MiddleExits) {k n : ℕ} (hk : 0 < k)
    (len : n ≤ 2^33) (a : ℕ) :
    runningMax k (a+n) = max (runningMax k a) (scoreBlock 630138897 397573379 k a n) :=
  (all_records finite exit hk).block shorter hk len

/-- With short blocks the middle bands require no computational premise. -/
theorem table_free (finite : SmallCheck) {k n : ℕ} (hk : 0 < k) (len : n ≤ 2500) (a : ℕ) :
    runningMax k (a+n) = max (runningMax k a) (scoreBlock 630138897 397573379 k a n) := by
  have sep : Separates 630138897 397573379 2500 :=
    fun t h tp le => shorter t h tp (le.trans (by decide))
  by_cases lo : k < 19
  · exact (small_records finite hk lo _).block sep hk len
  exact (at_19.records sep hk (Nat.pow_le_pow_right (by decide) (by omega))).block sep hk len

end CollatzAnalysis.Comparison
