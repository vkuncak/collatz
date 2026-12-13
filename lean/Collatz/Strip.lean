import Collatz.Ternary

/-!
# Arithmetic of backwards blocks in the record clock

Inverting an actual record path introduces congruence and positivity
requirements at each stage. For example, `strip_exit` solves
$3V+2^{L+w}=4Y$ with $V+2^L$ divisible by 9, for large enough $Y$
coprime to three. Varying $w$ below 18 adjusts the residue while the
lower bound on $Y$ keeps the solution positive.
-/

namespace Collatz.Record

/-- At a surplus of sixteen, a single further inverse odd step can
prepare the starting section. The unused inverse halvings then
supply the required total balance L. -/
theorem strip_exit (L Y : Nat) (hu : Y % 3 ≠ 0)
    (high : 5*2^(L+16) ≤ Y) :
    ∃ w < 18, ∃ V : Nat, 0 < V ∧ 3*V+2^(L+w) = 4*Y ∧
      (V + 2^L) % 9 = 0 := by
  have u := Ternary.unit L 1 (by decide)
  rw [Nat.mul_one] at u
  obtain ⟨w,hw,h⟩ := Ternary.log_exists 2 (4*Y+3*2^L) (2^L) (by omega) u
  rw [Nat.mul_comm,← Nat.pow_add] at h
  change w < 18 at hw
  change 2^(L+w) % 27 = (4*Y+3*2^L) % 27 at h
  have le : 2^(L+w) ≤ 2^(L+16)*2 := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.pow_pos (a := 2) (n := L+16) (by decide)
  refine ⟨w,hw,(4*Y-2^(L+w))/3,?_⟩
  omega

/-- A backwards block cannot shrink the normalized coordinate.
Two more blocks cost strictly more than any single block. -/
theorem strip_growth {b c x V : Nat} (large : 5 ≤ x)
    (lim : c ≤ b+1) (eq : 3*V+2^c = 4*(2^b*x)) :
    6*(2^b*x) ≤ 5*V ∧ 3*V < 4*(2^b*x) := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) lim
  rw [Nat.pow_succ] at e
  have := Nat.mul_le_mul_left (2^b) large
  have := Nat.pow_pos (a := 2) (n := c) (by decide)
  omega

theorem strip_compare {Y A B C : Nat} (one : 3*A < 4*Y)
    (first : 6*Y ≤ 5*B) (second : 6*B ≤ 5*C) : A < C := by
  omega

end Collatz.Record
