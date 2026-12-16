import Collatz.StreamWires

/-!
# Can we count the states of a large machine?

The carry changes by a multiplication as well as a shift.
For counting states it helps to order all the carries with
a given $h$ by another coordinate. Let $r$ bits still matter.
Divide by $3^h$ modulo $2^r$ and keep the least residue
$$
                     a=3^{-h}c\pmod{2^r}.
$$
Division here means multiplying by the modular inverse. It
exists because $3^h$ is odd. The new coordinate
(`Survival.offset`) distinguishes exactly the same states as
the low $r$ bits of $c$. For example at $r=4$ and $h=2$,
the inverse is 9, so carry 7 has coordinate 15.

Since the state still represents $3^h u+c$, its parity is
the parity of $u+a$. We can therefore label the two branches
by which parity they produce. This will put **both** successor
lists into sorted order up to a cyclic rotation.
-/

namespace Collatz.Survival

open WordGrowth

def inverse (r h : Nat) := binaryRoot (3^h) (2^r-1) r

def offset (r h c : Nat) := inverse r h*c%2^r

variable {r h a b c x y t : Nat}

theorem inv (r h : Nat) : 3^h*inverse r h%2^r=1%2^r := by
  obtain ⟨j,e⟩ := binaryRoot_dvd (odd_three_pow h) (2^r-1) r
  change 3^h*inverse r h+(2^r-1)=2^r*j at e
  have p := Nat.two_pow_pos r
  cases r with
  | zero => rw [Nat.pow_zero]; omega
  | succ r =>
    have big : 1<2^(r+1) := Nat.one_lt_two_pow (by omega)
    cases j with
    | zero => rw [Nat.mul_zero] at e; omega
    | succ j =>
      rw [Nat.mul_succ] at e
      rw [show 3^h*inverse (r+1) h=1+2^(r+1)*j by omega,Nat.add_mul_mod_self_left]

theorem congr_times (p : x%t=y%t) (a : Nat) : a*x%t=a*y%t := by
  rw [← Nat.mul_mod_mod,p,Nat.mul_mod_mod]

theorem unscale (r h c : Nat) : 3^h*offset r h c%2^r=c%2^r := by
  rw [offset,Nat.mul_mod_mod,← Nat.mul_assoc,← Nat.mod_mul_mod,inv,
    Nat.mod_mul_mod,Nat.one_mul]

theorem offset_eq : offset r h c=a%2^r ↔ 3^h*a%2^r=c%2^r := by
  constructor
  · intro e
    have p := unscale r h c
    rwa [e,Nat.mul_mod_mod] at p
  · intro e
    have p := congr_times e (inverse r h)
    rw [← Nat.mul_assoc,Nat.mul_comm _ (3^h),← Nat.mod_mul_mod,inv,
      Nat.mod_mul_mod,Nat.one_mul] at p
    exact p.symm

theorem same_offset : offset r h x=offset r h y ↔ x%2^r=y%2^r := by
  constructor
  · intro e
    rw [← unscale r h x,e,unscale]
  · exact fun e => congr_times e _

theorem parity (p : 3^h*a%2^(r+1)=c%2^(r+1)) : c%2=a%2 := by
  have e := congrArg (·%2) p
  rw [Nat.pow_succ',Nat.mod_mul_right_mod,Nat.mod_mul_right_mod,Nat.mul_mod,
    odd_three_pow,Nat.one_mul,Nat.mod_mod] at e
  exact e.symm

end Collatz.Survival
