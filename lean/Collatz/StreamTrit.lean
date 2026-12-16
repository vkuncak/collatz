import Collatz.StreamOrders
import Collatz.InverseCertificate
import Collatz.WordAddress

/-!
# Chapter overview

Think of an integer $0\le x<2^k$ as the $k$ successive
parities of its orbit. This is a bijection by the
[address theorem](Chapter50.html) (`DropScan.address_iff`).
There are no arbitrary extra bits. A step now **reads**
the parity that a machine on ordinary digits would have
to compute. Recovering $x$ or a later height still takes
arithmetic.

One bit per step and a running count suffice to check for
a coefficient contraction. We can ask a stronger question
on the very same diagram. At each height, could a smaller
start have come here by a better route? The test of
[Chapter 56](Chapter56.html) (`Competitor.Safe`) uses a few
ternary digits of the height. We show how to obtain these
digits from the parity inputs alone (`Obdd.move_correct`).

The diagram therefore represents a set sufficient for
a convergence proof by induction. We will distinguish
its node count, its number of accepted starts and the
additional obligation of settling those starts.
-/

/-!
# How an odd step buys one more ternary digit

Suppose the known residue is $r=y\bmod M$, where $M=3^a$.
Given the next parity $b$, exactly one of $r$ and $r+M$
has that parity. It is $y\bmod 2M$ (`Obdd.lifted`).
An even step gives $T(y)$ modulo $M$. An odd step gives
it modulo **$3M$**, because the difference between two
possible heights is multiplied by $3/2$.

Start with $M=1$ and use at most $j$ ternary digits.
After $h$ odd steps we know $T^d(x)$ modulo
$3^{\min(j,h)}$. These are exactly the digits required
by the comparison with at most $\min(j,h)$ odd steps on
the other route.
-/

namespace Collatz.Obdd

open WordGrowth

def liftBit (m r b : Nat) := if r%2=b then r else r+m

theorem lifted (y a : Nat) : liftBit (3^a) (y%3^a) (y%2)=y%(2*3^a) := by
  have odd := odd_three_pow a
  have p := Nat.mod_mul_right_div_self y (3^a) 2
  have d := Nat.mod_add_div (y%(3^a*2)) (3^a)
  rw [Nat.mod_mul_right_mod,p] at d
  have b := Nat.mod_mod_of_dvd y (show 2∣3^a*2 from Nat.dvd_mul_left _ _)
  rw [Nat.mul_comm 2 (3^a)]
  rcases Nat.mod_two_eq_zero_or_one (y/3^a) with eq|eq
  · rw [eq,Nat.mul_zero,Nat.add_zero] at d
    rw [liftBit,ite_eq_left (d ▸ b : y%3^a%2=y%2)]
    exact d
  rw [eq,Nat.mul_one] at d
  rw [← d] at b
  rw [liftBit,ite_eq_right (by omega)]
  exact d

theorem lifted_step (y a : Nat) :
    T (y%(2*3^a)) % 3^(a+y%2)=T y % 3^(a+y%2) := by
  have b := Nat.mod_mul_right_mod y 2 (3^a)
  rcases Nat.mod_two_eq_zero_or_one y with h|h
  · rw [T,T,b,h,ite_eq_left rfl,ite_eq_left rfl,Nat.add_zero,Nat.mod_mul_right_div_self,
      Nat.mod_mod]
  rw [T,T,b,h,ite_eq_right (by decide),ite_eq_right (by decide),Nat.pow_succ]
  have e : (3*(y%(2*3^a))+1)%(2*(3^a*3))=(3*y+1)%(2*(3^a*3)) := by
    rw [show 2*(3^a*3)=3*(2*3^a) by omega,Nat.add_mod,Nat.mul_mod_mul_left,
      Nat.mod_mod,← Nat.mul_mod_mul_left,← Nat.add_mod]
  rw [← Nat.mod_mul_right_div_self,e,Nat.mod_mul_right_div_self]

structure Memory where
  rises : Nat
  residue : Nat
  deriving DecidableEq, Repr

def record (j h y : Nat) : Memory := ⟨h,y%3^(min j h)⟩

def move (j : Nat) (s : Memory) (b : Nat) : Memory :=
  record j (s.rises+b) (T (liftBit (3^(min j s.rises)) s.residue b))

theorem move_correct (j h y : Nat) :
    move j (record j h y) (y%2)=record j (h+y%2) (T y) := by
  simp only [move,record,lifted]
  have m := Nat.pow_dvd_pow 3 (show min j (h+y%2)≤min j h+y%2 by omega)
  rw [← Nat.mod_mod_of_dvd _ m,lifted_step,Nat.mod_mod_of_dvd _ m]

end Collatz.Obdd
