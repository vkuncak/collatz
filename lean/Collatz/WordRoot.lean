import Collatz.WordCredit
import Collatz.InverseProfile

/-!
# Which destinations admit a given word?

Fix a word $w$ with $h$ rises in $t$ steps. To arrive at $y$ we
need $2^t y\equiv C(w)\pmod{3^h}$ (`ResidueProduct.Root`).
Multiplication by two is invertible, so this singles out
**one** residue class (`ResidueProduct.residue`). Here $w$
is written in forward order. To go backwards we first read
its **last** letter.

As a check, $110$ has $C=5$. Its endpoints satisfy
$8y\equiv5\pmod9$, or $y\equiv4\pmod9$. The start 3 reaches
4 via 5 and 8. The suffix $10$ must work too. Its condition
is $4y\equiv1\pmod3$.
-/

namespace Collatz.ResidueProduct

open Collatz.FirstRows

abbrev Root (w : Word) (y : Nat) := 2^w.length * y % 3^ones w = C w % 3^ones w

def residue (w : Word) : Nat :=
  ((3^ones w / 2 + 1)^w.length * C w) % 3^ones w

theorem residue_lt (w : Word) : residue w < 3^ones w :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem odd3 (h : Nat) : (3^h)%2=1 := by
  rw [Nat.pow_mod]
  simp

private theorem invert {m : Nat} (odd : m%2=1) (n a : Nat) :
    (m/2+1)^n * (2^n * a) % m = a % m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (m/2+1)*2=m+1 := by omega
    rw [Nat.pow_succ',Nat.pow_succ',
      show (m/2+1)*(m/2+1)^n*(2*2^n*a)=(m/2+1)*2*((m/2+1)^n*(2^n*a)) by ac_rfl,
      e,Nat.succ_mul,Nat.add_comm,Nat.add_mul_mod_self_left,ih]

theorem root_iff (w : Word) (y : Nat) : Root w y ↔ y%3^ones w = residue w := by
  unfold Root residue
  constructor
  · intro e
    rw [← invert (odd3 (ones w)) w.length y, ← Nat.mul_mod_mod,e,Nat.mul_mod_mod]
  intro e
  rw [← Nat.mul_mod_mod,e,Nat.mul_mod_mod,Nat.mul_left_comm,invert (odd3 _)]

theorem root_residue (w : Word) : Root w (residue w) :=
  (root_iff w _).mpr (Nat.mod_eq_of_lt (residue_lt w))

theorem Root.suffix {u v : Word} {y : Nat} (h : Root (u++v) y) : Root v y := by
  unfold Root at *
  rw [ones_append] at h
  have d : 3^ones v ∣ 3^(ones u+ones v) := Nat.pow_dvd_pow _ (by omega)
  have e := congrArg (· % 3^ones v) h
  rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d,List.length_append,Nat.pow_add,
    Nat.mul_assoc,C_append,Nat.add_comm (3^ones v * C u),Nat.add_mul_mod_self_left] at e
  rw [← invert (odd3 (ones v)) u.length (2^v.length*y),← Nat.mul_mod_mod,e,
    Nat.mul_mod_mod,invert (odd3 _)]

/-!
## Strip off the last step

If the word ends in a rise, reducing the congruence modulo
three ensures the odd predecessor really exists. Cancelling
a factor of three leaves the root condition for the shorter
word. Each successful strip contributes its multiplier to
`FirstRows.profile`, where the common denominator $2^t$
has been cleared.
-/

theorem Root.even {w : Word} {y : Nat} (h : Root (w++[false]) y) : Root w (2*y) := by
  simpa [Root,ones_append,C_append,C,ones,Nat.pow_succ,Nat.mul_assoc] using h

private theorem add_cancel {a b c M : Nat} (e : (a+c)%M = (b+c)%M) : a%M = b%M := by
  have lift : a + M*((b+c)/M) = b + M*((a+c)/M) := by
    have := Nat.mod_add_div (a+c) M
    have := Nat.mod_add_div (b+c) M
    omega
  simpa only [Nat.add_mul_mod_self_left] using congrArg (·%M) lift

theorem Root.odd {w : Word} {y : Nat} (h : Root (w++[true]) y) :
    y%3=2 ∧ Root w (prior y) := by
  have e : (2^w.length * (2*y)) % (3*3^ones w) =
      (3*C w + 2^w.length) % (3*3^ones w) := by
    simpa [Root,ones_append,C_append,C,ones,Nat.pow_succ,Nat.mul_assoc,
      Nat.mul_comm (3^(List.count true w)) 3] using h
  have d : 3 ∣ 3*3^ones w := Nat.dvd_mul_right _ _
  have m := congrArg (· % 3) e
  rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d,Nat.add_comm,Nat.add_mul_mod_self_left] at m
  have r : (2*y)%3=1 := by
    rw [← invert (m:=3) (by decide) w.length (2*y),← Nat.mul_mod_mod,m,Nat.mul_mod_mod]
    simpa using invert (m:=3) (by decide) w.length 1
  refine ⟨by omega,?_⟩
  rw [show 2*y=3*prior y+1 by unfold prior; omega,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm] at e
  have eq : (3*(2^w.length*prior y)) % (3*3^ones w) = 3*C w % (3*3^ones w) := by
    exact add_cancel e
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at eq
  exact Nat.mul_left_cancel (by decide : 0 < 3) eq

theorem Root.profile_le {w : Word} {y : Nat} (h : Root w y) :
    3^ones w ≤ profile w.length y := by
  revert h
  rw [← List.reverse_reverse w]
  generalize w.reverse = v
  induction v generalizing y with
  | nil => simp [profile,ones]
  | cons b t ih =>
    rw [List.reverse_cons]
    intro h
    cases b
    · have := ih h.even
      rw [List.length_append,ones_append]
      simp only [List.length_cons,List.length_nil,Nat.zero_add,ones_fall,show ones []=0 by decide,
        Nat.add_zero,profile]
      omega
    have := Nat.mul_le_mul_left 3 (ih h.odd.2)
    rw [List.length_append,ones_append]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,ones_rise,show ones []=0 by decide,
      Nat.pow_succ,profile,h.odd.1,ite_true]
    omega

end Collatz.ResidueProduct
