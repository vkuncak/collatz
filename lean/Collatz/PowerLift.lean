import Std

/-!
# Lifting powers of three through binary digits

To prescribe a second climb we need to control low bits of powers.
Start with $3^2=9=1+2^3$. Squaring $1+2^a u$ with $u$ odd and
$a\ge3$ gives $1+2^{a+1}u(1+2^{a-1}u)$. The new coefficient is odd
again. Each squaring gives exactly one additional factor of two in
the difference from 1. This is the mechanism behind `PowerLift.period`.

A shift of 2^(l-2) in the exponent fixes the residue modulo 2^l
and toggles the next bit. This works from any starting exponent.
-/

namespace Collatz.PowerLift

/-- The coefficient of the new bit is odd at every depth. -/
theorem period (n : Nat) :
    ∃ u : Nat, u%2 = 1 ∧ 3^(2^(n+1)) = 1 + 2^(n+3)*u := by
  induction n with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,odd,eq⟩ := ih
    refine ⟨u+2^(n+2)*u*u,?_,?_⟩
    · rw [Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_assoc 2]
      omega
    · rw [Nat.pow_succ 2 (n+1),Nat.pow_mul,eq,Nat.pow_succ 2 (n+3),
          Nat.pow_succ 2 (n+2)]
      grind

private theorem same_digit {a b p r : Nat} (h : a%2 = b%2) :
    (r+p*a)%(p*2) = (r+p*b)%(p*2) := by
  conv => lhs; arg 1; arg 2; arg 2; rw [← Nat.mod_add_div a 2]
  conv => rhs; arg 1; arg 2; arg 2; rw [← Nat.mod_add_div b 2]
  rw [Nat.mul_add,Nat.mul_add p (b%2),← Nat.add_assoc,← Nat.add_assoc,
    ← Nat.mul_assoc,← Nat.mul_assoc,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,h]

private theorem lift (n z C : Nat) (hz : z%8 = 3) :
    ∃ A, C ≤ A ∧ A < C + 2^(n+1) ∧ 3^A % 2^(n+3) = z % 2^(n+3) := by
  induction n with
  | zero =>
    refine ⟨2*(C/2)+1,by omega,by omega,?_⟩
    change 3^(2*(C/2)+1)%8 = z%8
    rw [hz,Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod,
      show 3^2%8 = 1 from rfl,Nat.one_pow]
  | succ n ih =>
    obtain ⟨A,lo,hi,eq⟩ := ih
    obtain ⟨u,odd,per⟩ := period n
    let p := 2^(n+3)
    let a := 3^A/p
    have e : 3^A = z%p + p*a := by
      unfold a p
      rw [← eq,Nat.mod_add_div]
    have next : 3^(A+2^(n+1)) = z%p + p*(a+3^A*u) := by
      rw [Nat.pow_add,per]
      change 3^A*(1+p*u) = _
      grind
    have toggles : (3^A*u)%2 = 1 := by
      rw [Nat.mul_mod,odd,Nat.pow_mod,show 3%2 = 1 from rfl,Nat.one_pow]
    have finish (w b : Nat) (hw : 3^w = z%p + p*b) (bit : b%2 = z/p%2) :
        3^w % 2^(n+1+3) = z % 2^(n+1+3) := by
      rw [Nat.pow_succ 2 (n+3),hw]
      change (z%p+p*b)%(p*2) = z%(p*2)
      rw [same_digit bit,Nat.mod_add_div]
    rw [Nat.pow_succ 2 (n+1)]
    by_cases hit : a%2 = z/p%2
    · exact ⟨A,lo,by omega,finish _ _ e hit⟩
    · exact ⟨A+2^(n+1),Nat.le_trans lo (Nat.le_add_right _ _),by omega,
        finish _ _ next (by omega)⟩

/-- Every interval of the specified length contains a solution.
The target residue condition already implies oddness. -/
theorem exists_pow {l z : Nat} (hl : 3 ≤ l) (hz : z%8 = 3) (C : Nat) :
    ∃ A, C ≤ A ∧ A < C + 2^(l-2) ∧ 3^A % 2^l = z % 2^l := by
  have h := lift (l-3) z C hz
  rw [show l-3+1 = l-2 by omega,show l-3+3 = l by omega] at h
  exact h

end Collatz.PowerLift
