import Collatz.Basic

/-!
# Multiplicity of three

Just as `twos` counts factors of two, `threes` counts factors of three
by repeated exact division. The input $4f+3$ in the inverse calculation
is always positive. For example $f=6$ gives 27 and hence depth three.
-/

namespace Collatz

/-- The exponent of three in a positive integer, extended by zero at zero. -/
def threes (n : Nat) : Nat :=
  if n = 0 then 0 else if n%3 = 0 then threes (n/3) + 1 else 0
termination_by n
decreasing_by omega

theorem threes_mul {x : Nat} (hx : 0 < x) : threes (3*x) = threes x + 1 := by
  rw [threes, ite_eq_right (by omega), ite_eq_left (by omega),
      show 3*x/3 = x by omega]

theorem threes_zero {x : Nat} (h : x%3 ≠ 0) : threes x = 0 := by
  rw [threes,ite_eq_right (by omega),ite_eq_right h]

theorem threes_pos {x : Nat} (hp : 0 < x) (h : x%3 = 0) : 0 < threes x := by
  rw [threes,ite_eq_right (by omega),ite_eq_left h]
  exact Nat.succ_pos _

theorem threes_double (x : Nat) : threes (2*x) = threes x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x = 0
    · subst x; rfl
    by_cases h : x%3 = 0
    · obtain ⟨u,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr h
      rw [Nat.mul_left_comm 2 3,threes_mul (by omega),threes_mul (by omega),
          ih u (by omega)]
    · rw [threes_zero (by omega),threes_zero h]

theorem threes_ge {x d : Nat} (hp : 0 < x) : d ≤ threes x ↔ 3^d ∣ x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ']
    by_cases h : x%3 = 0
    · obtain ⟨u,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr h
      rw [threes_mul (by omega),Nat.succ_le_succ_iff,
          Nat.mul_dvd_mul_iff_left (by decide : 0 < 3),ih (by omega)]
    · rw [threes_zero h]
      constructor
      · intro le; omega
      · intro dv
        exact False.elim (h (Nat.dvd_iff_mod_eq_zero.mp
          (Nat.dvd_trans (Nat.dvd_mul_right 3 (3^d)) dv)))

end Collatz
