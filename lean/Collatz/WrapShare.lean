import Collatz.WrapBudget
import Collatz.WrapCut
import Collatz.BinaryWords

/-!
# The first 32 inputs of a 64-bit path

Parity is much more stable under overflow than height.
The first $w$ parities of a width-$w$ machine trajectory
agree with the corresponding exact parities (`Wrap.early`).
Indeed after the first division the low $w-1$ bits are
still correct. Each later step can consume only one
more bit. So the odd count in the next 32 steps depends
only on the low 32 bits of the current 64-bit state.

Suppose the unsigned 64-bit program never exits. Take
an input below $2^{63}$. If fewer than 20 of the next
32 inputs are odd, the endpoint is at most $11/40$ of the
input (`Wrap.light`). This follows from the earlier
inequality `Wrap.expense`, since at most 19 steps can
be genuine rises. What can happen at the remaining
inputs is the subject of the next calculation.
-/

namespace Collatz.Wrap

theorem early {w t x : Nat} (lim : t ≤ w) :
    odds w t x = oddCount t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [odds_succ,oddCount,ih (by omega),← Modification.binary_odd_mod (step w x) t,
      ← Modification.binary_odd_mod (T x) t]
    unfold step
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show t ≤ w-1 by omega))]

theorem light {x : Nat} (size : x < 2^63) (bad : ¬ Stops 64 x)
    (few : oddCount 32 x < 20) :
    40*orbit (step 64) 32 x ≤ 11*x := by
  have p := expense size bad 32 (Nat.le_refl budget)
  have a : rises 32 x ≤ odds 64 32 x := (weight size).1
  rw [early (by decide)] at a
  have b := Nat.pow_le_pow_right (n:=3) (by decide)
    (show rises 32 x ≤ 19 by omega)
  have c := Nat.le_trans p (Nat.mul_le_mul_left budget (Nat.mul_le_mul_right x b))
  unfold budget at c
  omega

end Collatz.Wrap