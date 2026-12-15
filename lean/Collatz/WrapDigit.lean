import Collatz.DigitNative
import Collatz.WrapWide

/-!
# A necessary visit inside a 64-bit loop

Suppose the 64-bit program keeps running. In every block
of 1306 consecutive inputs after its first step, there
must be at least one with **bit 31 set** (`Wrap.gap64`).
Number bits from zero at the right. If the program enters
a cycle of length $t$, then bit 31 must be set at least
$31t/20852$ times per lap (`Wrap.digit64`).

Why should a bit halfway up the word matter? On a stretch
where it is zero, the 31 lower bits follow the 32-bit
machine. That limits the number of odd inputs. Without
enough odd inputs the 64-bit value would fall below the
threshold where termination is already known. Both bounds
use a separate compiled count (`Digit.cap31`) and the height
check behind `Wrap.lower_limit`. [Chapter 52](Chapter52.html)
proves the counting argument and applies it to exact $T$.

## Back to exact arithmetic

The machine loops, their periods and the 214-step deadline
concern only fixed-width arithmetic. For ordinary positive
integers $T$ never sends a positive input to zero.
[Chapter 2](Chapter02.html) uses a remainder to *select*
states on the exact trajectory. The next value is still
computed with all the digits.
-/

namespace Collatz.Wrap

open Digit

theorem high64 {x : Nat} (bad : ¬ Stops 64 x) (t : Nat) :
    High (step 64) t x := by
  intro i _
  have := lower_limit bad i
  omega

theorem tally64 {x : Nat} (size : x < 2^63) (bad : ¬ Stops 64 x) (t : Nat) :
    62*t ≤ 41704*(hits 31 (step 64) t x+1)+1265*31 := by
  have hi := lower_limit bad t
  exact dates (by decide) (machine_match (by decide)) cap31 (fun y => Nat.mod_le _ _)
    (high64 bad t) (by omega) (by omega)

theorem gap64 {x : Nat} (bad : ¬ Stops 64 x) (s : Nat) :
    ∃ i < 1306, bit 31 (orbit (step 64) (s+1+i) x) = 1 := by
  let y := orbit (step 64) (s+1) x
  have l : y < 2^63 := by unfold y;rw [orbit_succ];exact lower
  have e : ¬ Stops 64 y := by
    rintro ⟨m,h⟩
    exact bad ⟨s+1+m,by rw [orbit_add];exact h⟩
  have p := tally64 l e 1306
  obtain ⟨i,h,q⟩ := positive_hits.mp (show 0 < hits 31 (step 64) 1306 y by omega)
  exact ⟨i,h,by rw [orbit_add];exact q⟩

theorem digit64 {x t : Nat} (bad : ¬ Stops 64 x) (lap : orbit (step 64) t x = x) :
    31*t ≤ 20852*hits 31 (step 64) t x := by
  have hi := lower_limit bad 0
  rw [orbit] at hi
  exact frequency (by decide) (machine_match (by decide)) cap31 (fun y => Nat.mod_le _ _)
    (high64 bad t) lap (by omega)

end Collatz.Wrap
