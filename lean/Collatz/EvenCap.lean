import Collatz.ScaleCost

/-!
# An upper bound of twelve even steps from the scale estimate

Take $M=1000$ in the preceding estimate. Each even input contributes a factor
$4000/3003$ to the left after dividing out the right-hand power. If
$3(x+1)\le128(m+1)$, the resulting inequality forces $(4000/3003)^e<1024/27$.
Already the thirteenth power exceeds this threshold, so $e\le12$
(`LandingBalance.even_cap`).

This numerical implication needs both inequalities. We still have to construct
a visitor and justify the lower bound on its size.
-/

namespace Collatz.LandingBalance

theorem even_cap {m e x : Nat}
    (bound : 9 * (m+1) * (4*1000)^e < 8 * (x+1) * (3*(1000+1))^e)
    (minimal : 3*(x+1) ≤ 128*(m+1)) : e ≤ 12 := by
  refine Nat.le_of_not_gt ?_
  intro large
  have powers : 1024 * 3003^e ≤ 27 * 4000^e := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 13 ≤ e by omega)
    rw [hd, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) d)
  apply Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left bound (show 0 < 3 by decide))
  calc
    _ = 8 * (3*(x+1)) * 3003^e := by change 3*(8*(x+1)*3003^e) = _; ac_rfl
    _ ≤ 8 * (128*(m+1)) * 3003^e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 minimal)
    _ = (m+1) * (1024 * 3003^e) := by rw [show 1024 = 8 * 128 by decide]; ac_rfl
    _ ≤ (m+1) * (27 * 4000^e) := Nat.mul_le_mul_left _ powers
    _ = _ := by
      change _ = 3 * (9 * (m+1) * 4000^e)
      rw [show 27 = 3 * 9 by decide]
      ac_rfl

end Collatz.LandingBalance
