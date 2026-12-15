import CollatzAnalysis.WrapSeparation
import Collatz.DigitExamples

/-!
# A fixed binary digit of the exact orbit

The core development isolates the condition on the projected
machine (`Digit.Faithful`). Discharging it via the sign of the
parity multiplier gives a theorem about exact positive integers
with no bound assumed on their trajectories. The finite
computation used here is `DropScan.checked32` for exact $T$.
The final corollary takes a larger interval as a separate
explicit assumption, to illustrate what it would add.
-/

namespace CollatzAnalysis.Machine

open Collatz

theorem valid63 : Digit.Faithful 63 := Digit.faithful63 separated

theorem small63 {x t : ℕ} (pos : 0 < t) (closed : walk t x = x)
    (z : Digit.ZeroRun 63 t x) : x < 2^63 :=
  Digit.small_copy valid63 pos closed z

theorem visit63 {x k : ℕ} (lo : 2^63 ≤ x) (size : x < 2^(64+k)) :
    ∃ i ≤ k+2^64, Digit.bit 63 (walk i x) = 1 :=
  Digit.high_hit valid63 lo size

theorem sees63 (x : ℕ) : (∃ t, 2^63 ≤ walk t x) ↔ ∃ i, Digit.bit 63 (walk i x) = 1 :=
  Digit.seen_below valid63

theorem tail63 (x n : ℕ) :
    (∃ t ≥ n, 2^63 ≤ walk t x) ↔ ∃ i ≥ n, Digit.bit 63 (walk i x) = 1 := by
  have h := sees63 (walk n x)
  simp only [walk,← orbit_add] at h
  constructor
  · rintro ⟨t,ge,hit⟩
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ge
    obtain ⟨i,p⟩ := h.mp ⟨a,hit⟩
    exact ⟨n+i,by omega,p⟩
  rintro ⟨t,ge,hit⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ge
  obtain ⟨i,p⟩ := h.mpr ⟨a,hit⟩
  exact ⟨n+i,by omega,p⟩

theorem with_interval (interval : ∀ y : ℕ, 0 < y → y < 2^63 → Reaches T y 1)
    {x : ℕ} (pos : 0 < x) (fails : ¬ Reaches T x 1) (n : ℕ) :
    ∃ i ≥ n, Digit.bit 63 (walk i x) = 1 := by
  refine (tail63 x n).mp ⟨n, le_rfl, le_of_not_gt fun h => ?_⟩
  exact fails (Reaches.trans ⟨n,rfl⟩ (interval _ (walk_pos pos n) h))

end CollatzAnalysis.Machine
