import CollatzAnalysis.Suffix
import Collatz.SmallCorrection

/-!
# The direct correction fits inside the search budget

The finite correction in the modular search has a computable upper endpoint.
We need only a coarse estimate of its growth. The power gap supplied by the
local Gelfond development suffices. No hypothesis on stopping times or
outside hypothesis on logarithms is used here.

Use the exact integer limit in a program. The uniform bound below, with its
large fixed factor, is intended only for comparing exponents.
-/

namespace CollatzAnalysis.StreamBound

open Collatz Collatz.DropScan

theorem cutoff {u t : ℕ} (g : 341≤u) (h : t≤u*2^79) :
    correctionLimit t ≤ 2^(2*u) := by
  have m : t≤2^u := h.trans (Suffix.half_bits g)
  apply limit_gap (Suffix.long_gap g h)
  have p := Nat.mul_le_mul_right (2^u+1) m
  have v := Nat.le_mul_of_pos_left (2^u) (Nat.two_pow_pos u)
  rw [two_mul u, Nat.pow_add]
  rw [Nat.mul_add (2^u),Nat.mul_one] at p
  omega

theorem small_interval {k t : ℕ} (h : t≤2*k) :
    correctionLimit t ≤ 2^(682+k/4) := by
  let u := 341+k/8
  have s : t≤u*2^79 := by unfold u; omega
  apply (cutoff (by unfold u;omega) s).trans
  exact Nat.pow_le_pow_right (by decide) (by unfold u;omega)

theorem verified_count {k a b : ℕ} (l : k≤a+b) (h : a+b≤2*k) (m : 2≤a+b) :
    correctionLimit (a+b) ≤ 2^(682+k/4) ∧
    (lateRows (2^k) (a+b)).length =
      ranked aboveLine a b (2^k) +
      directCorrection (min (correctionLimit (a+b)) (2^k)) (a+b) :=
  ⟨small_interval h, computable_count m (Nat.pow_le_pow_right (by decide) l)⟩

end CollatzAnalysis.StreamBound
