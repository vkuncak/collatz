import Collatz.QuietBound
import Collatz.TwoSided

/-!
# Starting a lap in the right place

Now take an unsigned lap of $p>0$ steps, with $h$
odd inputs and $q>0$ overflows. The
[estimate at every width](results.html#r-all-widths)
gives
$$
                      \frac{3^h}{2^p}>(11/10)^q .
$$
This fraction measures the gain predicted by the
**parities**. The machine itself returns to its start.

Let $h_i$ count odd inputs up to time $i$, omitting the
endpoint. Cut at a maximum of $ih-ph_i$. Read from the
cut, repeating the lap as many times as necessary.
Then the new counts satisfy $ph_i\ge ih$ for **every**
$i$ (`Quiet.tilt`). This is the opposite choice of cut
from [the period search](Chapter01A.html).

An exact path with those parities satisfies
$2^i T^i x\ge3^{h_i}x$ (`TwoSided.backward`).
Raising this inequality to the $p$-th power yields
the growth bound used next (`Quiet.steep`).
-/

namespace Collatz.Quiet

open Wrap Digit Overflow

variable {b w p i x r h q : Nat}

theorem tilt (lap : orbit (step w) p r = r) (pos : 0<p) :
    ∃ j ≤ p, ∀ i, odds w p r*i ≤ p*odds w i (orbit (step w) j r) := by
  let f (t : Nat) := (↑(odds w p r*t) : Int)-↑(p*odds w t r)
  have per (t : Nat) : f (p+t) = f t := by
    unfold f
    rw [odds_add,lap,Nat.mul_add,Nat.mul_add,Nat.mul_comm p]
    omega
  obtain ⟨j,hj,a⟩ := GridCut.peak f p per
  refine ⟨j,hj,fun i => ?_⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases s : i ≤ p
    · have u := a i s
      unfold f at u
      rw [odds_add,Nat.mul_add,Nat.mul_add] at u
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p≤i)
    have e := odds_add w p j r
    rw [lap,Nat.add_comm p j,odds_add] at e
    have l : odds w p (orbit (step w) j r)=odds w p r := by omega
    rw [odds_add,l,orbit_comm,lap,Nat.mul_add,Nat.mul_add,Nat.mul_comm p]
    exact Nat.add_le_add_left (ih k (by omega)) _

theorem steep (rise : 11^q*2^p < 10^q*3^h) (above : h*i ≤ p*oddCount i x)
    (pos : 0<x) (atime : 0<i) :
    11^(q*i)*x^p < 10^(q*i)*(walk i x)^p := by
  have a := Nat.pow_lt_pow_left rise (Nat.ne_of_gt atime)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at a
  have z := Nat.pow_le_pow_left (TwoSided.backward i x) p
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (oddCount i x),
    Nat.mul_comm i p] at z
  have h1 := Nat.le_trans (Nat.mul_le_mul_right (x^p)
    (Nat.pow_le_pow_right (by decide : 0<3) above)) z
  have m := Nat.mul_lt_mul_of_pos_right a (Nat.pow_pos (n:=p) pos)
  rw [Nat.mul_right_comm,Nat.mul_assoc (10^(q*i))] at m
  have l := Nat.lt_of_lt_of_le m (Nat.mul_le_mul_left _ h1)
  rw [Nat.mul_left_comm (10^(q*i)),Nat.mul_comm (2^(p*i))] at l
  exact Nat.lt_of_mul_lt_mul_right l

end Collatz.Quiet
