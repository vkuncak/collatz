import CollatzAnalysis.ShortValues

/-!
# What the new interval gives in shortcut steps

The local comparison now has a short proof. Write $P$ for
the number of shortcut steps around a nontrivial cycle and
$O$ for the number of odd inputs. At a minimum $x\ge2^{32}$
we bound $P/O$ by the two neighbors
$$
      50508/31867 < P/O < 75235/47468
$$
whenever either proposed lower bound fails. The left
inequality uses $3^O<2^P$. For the right, use the logarithm
gap together with the suffix estimate at the minimum.
The determinant is one, so both the numerator and denominator
of any intervening fraction are at least the sums of their
counterparts at the two ends. No reduction of $P/O$ is needed.

This module isolates the mathematical implication from the
compiled verification of the starting interval.
-/

namespace CollatzAnalysis.DropLength32

open Collatz FloorRank WordGrowth Gelfond

theorem between {x P : ℕ} (c : MinCycle x P) (floor : 2^32 ≤ x)
    (short : P ≤ 158670) :
    50508*oddCount P x < 31867*P ∧ 47468*P < 75235*oddCount P x := by
  obtain ⟨lt,pos⟩ := CyclePair.positive c
  constructor
  · have cert : Farey.check 75235 47468 50508 31867 125743 (45/2^22) := by decide +kernel
    have h := (Farey.edges cert).1
    by_contra! bad
    have bh : (31867:ℝ)*P ≤ 50508*oddCount P x := by exact_mod_cast bad
    have a := mul_le_mul_of_nonneg_right bh (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    have z := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α:=ℝ) (oddCount P x))
    unfold Lam at z pos
    push_cast at z
    linarith only [a,z,pos]
  · by_contra! bad
    have g := CyclePair.slope (D:=10000000000) (by decide) (by decide) (by decide)
      c.pos bad (by decide +kernel)
    have h := CyclePair.price c (CyclePair.scale lt (by decide) g)
    have count := split_count P x
    have rises := c.counts.1
    have low := Nat.mul_le_mul_right P (Nat.mul_le_mul_left 2 floor)
    have up := Nat.mul_le_mul_left (falls P x) (Nat.add_le_add_left short 10000000000)
    rw [Nat.mul_add 2 x 1,Nat.add_mul] at h
    omega

theorem at_minimum {x P : ℕ} (c : MinCycle x P) (floor : 2^32 ≤ x) :
    125743 ≤ P ∧ 79335 ≤ oddCount P x := by
  by_contra! bad
  have rises := c.counts.1
  obtain ⟨a,b⟩ := between c floor (by omega)
  let i := 31867*P-50508*oddCount P x
  let j := 75235*oddCount P x-47468*P
  have r : 1 ≤ i := by unfold i; omega
  have s : 1 ≤ j := by unfold j; omega
  have h : P=75235*i+50508*j := by unfold i j; omega
  have g : oddCount P x=47468*i+31867*j := by unfold i j; omega
  omega

theorem length (base : LapPeriod.Below (2^32)) {x P : ℕ}
    (cycle : NontrivialCycle x) (pos : 0<P) (loop : walk P x=x) :
    125743 ≤ P ∧ 79335 ≤ oddCount P x := by
  obtain ⟨_,c,floor,odd⟩ := Grid.at_start (by decide) base cycle pos loop
  rw [← odd]
  exact at_minimum c floor

end CollatzAnalysis.DropLength32
