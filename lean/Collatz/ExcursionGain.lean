import Collatz.Gain

/-!
# A contraction estimate on a finite shortcut segment

From an unmarked input $x>32$, take a nonempty prefix witnessing failure of
the mark test. At most three fifths of its inputs are odd. If all $t$ inputs
exceed 32, then at each odd input $v$ we have $3v+1\le(97/32)v$. Multiplying
the step bounds gives

$$
2^t (T^t(x))^{32}\le x^{32}
$$

(`Excursion.contract`). In particular a stretch without marks or a visit to
the base consumes the logarithmic budget (`Excursion.budget`). That is how the
previous section bounds time away from the marks.
-/

namespace Collatz.Excursion

private theorem one {x : Nat} (big : 32 < x) :
    2^96 * (T x)^96 ≤ 2^(155*(x%2)) * x^96 := by
  by_cases e : x%2 = 0
  · have eq : 2*T x = x := by rw [T,ite_eq_left e]; omega
    rw [← Nat.mul_pow,eq,e,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_refl _
  · have bound : 32*(2*T x) ≤ 97*x := by rw [T,ite_eq_right e]; omega
    have b := Nat.pow_le_pow_left bound 96
    rw [Nat.mul_pow,Nat.mul_pow 2,Nat.mul_pow 97] at b
    rw [show x%2 = 1 by omega,Nat.mul_one]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 32) (n := 96) (by decide))
    apply Nat.le_trans b
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)

private theorem block {x t : Nat} (big : ∀ i, i < t → 32 < walk i x) :
    2^(96*t) * (walk t x)^96 ≤ 2^(155*oddCount t x) * x^96 := by
  induction t generalizing x with
  | zero => simp [walk,orbit,oddCount]
  | succ t ih =>
    have b := ih (x := T x) (fun i hi => big (i+1) (Nat.succ_lt_succ hi))
    have a := one (x := x) (big 0 (Nat.succ_pos _))
    rw [Nat.mul_succ,Nat.pow_add,oddCount,Nat.mul_add,Nat.pow_add,
      show walk (t+1) x = walk t (T x) from rfl]
    calc
      _ = 2^96 * (2^(96*t) * (walk t (T x))^96) := by ac_rfl
      _ ≤ 2^96 * (2^(155*oddCount t (T x)) * (T x)^96) := Nat.mul_le_mul_left _ b
      _ = 2^(155*oddCount t (T x)) * (2^96 * (T x)^96) := by ac_rfl
      _ ≤ 2^(155*oddCount t (T x)) * (2^(155*(x%2)) * x^96) := Nat.mul_le_mul_left _ a
      _ = _ := by ac_rfl

theorem contract {x t : Nat} (big : ∀ i, i < t → 32 < walk i x)
    (few : 5 * oddCount t x ≤ 3 * t) : 2^t * (walk t x)^32 ≤ x^32 := by
  have b := Nat.le_trans (block big) (Nat.mul_le_mul_right (x^96)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 155*oddCount t x ≤ 93*t by omega)))
  rw [show 96*t = 93*t + t*3 by omega,Nat.pow_add,Nat.mul_assoc] at b
  have h := Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide))
  apply Nat.le_of_not_gt
  intro gt
  have bad := Nat.pow_lt_pow_left gt (by decide : 3 ≠ 0)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at bad
  exact (Nat.not_lt_of_ge h) bad

end Collatz.Excursion
