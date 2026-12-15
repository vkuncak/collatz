import Collatz.LapColumns
import Collatz.FiveSharp

/-!
# Two concrete witnesses

Here are small checks of how to read these results.

* On exact integers use the 522-bit start
  $64(2^{525}-1)/601-1$. After 455 steps the gain
  is at least $2^{130}$. The only missing positions
  below 64 over the 456 values are our five
  (`Five.example_exact`).
* The **64-bit** start $1019290753913287583$ has
  value $7293838489981773965$ at time 246. The
  following numerator overflows, so both local
  tests apply. At time 506 the state is one
  (`Five.example64`). This particular trajectory
  demonstrates that a late overflow can be followed
  by an exit. The check is by kernel reduction.
-/

namespace Collatz.Five

open Width Digit Wrap

abbrev sample64 := 1019290753913287583

set_option maxRecDepth 4096 in
theorem example64 :
    orbit (step 64) 246 sample64=7293838489981773965 ∧
    2^63≤T (orbit (step 64) 246 sample64) ∧
    orbit (step 64) 506 sample64=1 := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option exponentiation.threshold 600 in
theorem example_exact :
    let x := start 21
    0<x ∧ 2^130*x≤walk 455 x ∧ holes 455 x=pattern := by
  obtain ⟨p,a,z⟩ := family (by decide : 0<21)
  have g : 2^130*start 21≤walk 455 (start 21) :=
    seven_gain (k:=65) (x:=start 21) (a (7*65) (by decide))
  have high : large 455 (start 21) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 2^128<2^130) p) g
  refine ⟨p,g,Five.realize p high ?_⟩
  intro b q l h
  exact z b q h 455 (by omega)

end Collatz.Five
