import Collatz.ScoreBridge
import Collatz.DigitNative
import Collatz.DigitStream

/-!
# The sharp answer for bit 31

In [Chapter 52](Chapter52.html) the compiled
machine computation gave the exact-walk inequality
$$
             5h\le3t+104(H_{31}+1).
$$
The constant 104 is sharp even for walks with
$H_{31}=0$ (`Digit.best_missing`). An exact
witness is

`13479918551110007416249548710638096449767632033984500735`.

Among the first 152 inputs, 112 are odd. Bit 31
is clear throughout. This gives $560-456=104$
(`Digit.charge_witness`). The kernel checks the
lift of the short machine witness.

The general criterion now gives another proof
that **all 32-bit words terminate**
(`Digit.alternative32`). It uses the compiled
odd-count check alone. It needs neither the
direct unsigned first-drop computation nor the
32-bit interval test on exact arithmetic.
-/

namespace Collatz.Digit

abbrev record31 : Nat := 13479918551110007416249548710638096449767632033984500735

set_option maxRecDepth 6000 in
theorem charge_witness :
    ZeroRun 31 152 record31 ∧ oddCount 152 record31=112 := by
  have r : 1346327551 < 2^31 := by decide
  have h : seed 31 1346327551 152=record31 := by
    rw [seed,← (stream_ok ..).1]
    decide +kernel
  have ⟨a,c⟩ := copy_all (b:=31) r 152 0
  rw [h,Nat.mul_zero,Nat.add_zero] at a c
  have q := Wrap.exact_score
  exact ⟨a,by rw [c 152 (by decide)];change Wrap.odds 32 152 1346327551=112;omega⟩

theorem best_charge (B : Nat) : ChargeBound 31 5 3 B ↔ 104≤B := by
  constructor
  · intro h
    have u := h.missing record31 (by decide) 152 charge_witness.1.absent
    rw [charge_witness.2] at u
    omega
  intro p x _ t
  exact Nat.le_trans (odds31 t x) (Nat.add_le_add_left (Nat.mul_le_mul_right _ p) _)

theorem best_missing (B : Nat) : Missing 31 5 3 B ↔ 104≤B := by
  rw [missing_iff (by decide),best_charge]

theorem alternative32 : Ends 31 :=
  (finite_iff (by decide)).mpr ⟨104,(best_charge 104).mpr (Nat.le_refl _)⟩

end Collatz.Digit
