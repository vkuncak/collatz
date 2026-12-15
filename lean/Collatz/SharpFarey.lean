import Collatz.TwoPowers
import Collatz.RecordScores

/-!
# Ruling out near ties by neighboring fractions

How can one check all possible $h,t$ without listing
them? Compare $h/t$ with
$$
       \frac{47468}{75235}
       \quad\text{and}\quad
       \frac{31867}{50508}.
$$
The determinant is one. Any fraction strictly
between these neighbors has denominator at least
$75235+50508=125743$. A power comparison at each
endpoint puts the true threshold $\log_3 2$ in between.

The two endpoint vectors also give a **gap**.
On either side we can express the exponent pair in
terms of an endpoint and nonnegative multiples of
the two favorable ratios (`Multiplier.power_multiple`).
The contracting side stays at most $99999/100000$.
The gap lets us control the added ones when the
input is large (`WordComparison.Accurate`).

For steps through 447, a similar calculation uses $253/401$
and $53/84$. Then $2^{16}$ already suffices as a floor.
For steps through 125,742 use $2^{32}$ (`DropScan.at32`).
-/

namespace Collatz.DropScan
open WordComparison LastSource Multiplier

theorem through447 : GapThrough 447 400 := by
  intro t h p l _ u
  have a : 3^253≤2^401 := by decide +kernel
  have b : 2^84≤3^53 := by decide +kernel
  have v : 401*h≤253*t := by
    apply Nat.le_of_not_gt
    intro z
    have w : 84*h≥53*t := by omega
    have r := power_multiple (i:=401*h-253*t-1) (j:=84*h-53*t)
      (k:=h) (r:=t) (M:=512) (by decide) b a (by decide +kernel) (by omega) (by omega)
    omega
  have g : 84*h<53*t := by omega
  have z := power_multiple (i:=53*t-84*h-1) (j:=253*t-401*h)
    (k:=t) (r:=h) (M:=400) (by decide) a b (by decide +kernel) (by omega) (by omega)
  omega

theorem at16 : Accurate (2^16) 447 := accurate through447 (by decide) (by decide)

set_option exponentiation.threshold 80000 in
theorem local_pair {h t : Nat} (p : 0<t) (l : t≤125742) :
    (47468*t<75235*h ∧ 200000*2^t≤199999*3^h) ∨
    (75235*h≤47468*t ∧ 100000*3^h≤99999*2^t) := by
  have a : 3^47468≤2^75235 := by decide +kernel
  have b : 2^50508≤3^31867 := by decide +kernel
  by_cases z : 47468*t<75235*h
  · have w : 50508*h≥31867*t := by omega
    exact Or.inl ⟨z,power_multiple (i:=75235*h-47468*t-1) (j:=50508*h-31867*t)
      (M:=200000) (by decide) b a (by decide +kernel) (by omega) (by omega)⟩
  have v := Nat.le_of_not_gt z
  have g : 50508*h<31867*t := by omega
  exact Or.inr ⟨v,power_multiple (i:=31867*t-50508*h-1) (j:=47468*t-75235*h)
    (M:=100000) (by decide) a b (by decide +kernel) (by omega) (by omega)⟩

theorem through125742 : GapThrough 125742 100000 := by
  intro t h p l _ u
  have := local_pair (h:=h) p l
  omega

theorem at32 : Accurate (2^32) 125742 := accurate through125742 (by decide) (by decide)

theorem local_counter : Separates 75235 47468 125742 := by
  intro t h p l
  have e := local_pair (h:=h) p l
  have := Nat.two_pow_pos t
  omega

theorem same_counter : Separates 630138897 397573379 125742 := by
  intro t h p l
  rw [local_counter t h p l]
  constructor
  · intro z
    have w : 50508*h≥31867*t := by omega
    omega
  intro z
  omega

end Collatz.DropScan
