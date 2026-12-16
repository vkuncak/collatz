import Collatz.StreamThreshold

/-!
# How long until a cut repeats?

The level of a positive cut is the number of factors of three
it contains. A cut $3^j a$ in $3^{j+d+1}$ states, with $a$
prime to three, has period $2\cdot3^d$. It visits every cut
of that level. We give a construction, lifting one trit at a time.
Moving through one full period modulo $3^{d+1}$ preserves the
lower trits and lets us adjust the next one. This uses exactly
the [return to one](Chapter11.html) arithmetic that already appeared
in the study of long climbs (`Extremal.four_block`).
-/

namespace Collatz.Cuts

theorem unit_mul {a b : Nat} (u : a%3≠0) (v : b%3≠0) : (a*b)%3≠0 := by
  rw [Nat.mul_mod]
  rcases (show a%3=1 ∨ a%3=2 by omega) with e|e <;>
    rcases (show b%3=1 ∨ b%3=2 by omega) with f|f <;> rw [e,f] <;> decide

theorem binary_unit (n : Nat) : 2^n%3≠0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; exact unit_mul ih (by decide)

private theorem adjust {x : Nat} (u : x%3≠0) (b : Nat) :
    ∃ j, ∀ w, w%3=j%3 → (b+w*x)%3=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with e|e
  · refine ⟨3-b%3,fun w h => ?_⟩
    rw [Nat.add_mod,Nat.mul_mod,e]
    omega
  · refine ⟨b%3,fun w h => ?_⟩
    rw [Nat.add_mod,Nat.mul_mod,e]
    omega

theorem rotate {a b : Nat} (u : a%3≠0) (v : b%3≠0) (d N : Nat) :
    ∃ n w, N≤n ∧ 2^n*a=b+3^(d+1)*w := by
  induction d with
  | zero =>
    let p := b+N
    have high : b ≤ 2^p*a := Nat.le_trans
      (Nat.le_trans (Nat.le_add_right b N) (Nat.le_of_lt Nat.lt_two_pow_self))
      (Nat.le_mul_of_pos_right _ (by omega : 0<a))
    have e := unit_mul (binary_unit p) u
    by_cases l : (2^p*a)%3=b%3
    · exact ⟨p,(2^p*a-b)/3,by unfold p; omega,by omega⟩
    · refine ⟨p+1,(2*(2^p*a)-b)/3,by unfold p; omega,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc]
      rcases (show (2^p*a)%3=1 ∨ (2^p*a)%3=2 by omega) with t|t <;> omega
  | succ d ih =>
    obtain ⟨n,w,ge,eq⟩ := ih
    obtain ⟨j,t⟩ := adjust (unit_mul (binary_unit n) u) w
    obtain ⟨i,e,r⟩ := Extremal.four_block d j
    obtain ⟨z,f⟩ := Nat.dvd_iff_mod_eq_zero.mpr (t i r)
    refine ⟨2*3^d*j+n,z,by omega,?_⟩
    have m : 2^n*a+3^(d+1)*(i*(2^n*a))=b+3^(d+1)*(3*z) := by
      rw [← f,Nat.mul_add,← Nat.add_assoc,← eq]
    rw [Nat.pow_add,Nat.mul_assoc,e,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,
      Nat.pow_succ 3 (d+1),Nat.mul_assoc]
    exact m

theorem same_level {a b : Nat} (u : a%3≠0) (v : b%3≠0) (d j N : Nat)
    (l : 3^j*b<3^(j+(d+1))) :
    ∃ n, N≤n ∧ (2^n*(3^j*a))%3^(j+(d+1))=3^j*b := by
  obtain ⟨n,w,ge,e⟩ := rotate u v d N
  refine ⟨n,ge,?_⟩
  rw [Nat.mul_left_comm,e,Nat.mul_add,← Nat.mul_assoc (3^j),← Nat.pow_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

end Collatz.Cuts
