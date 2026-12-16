import Collatz.StreamCreditGap

/-!
# One instruction for every positive copy

A proposed instruction consists of two natural numbers,
the rival time $s$ and the rival start $v$ at the base $x$.
Compute the increments
$$
             P=2^d3^r,\qquad D=2^s3^{h+r-a}.
$$
Check the time and rise allowances, the meeting at the
base, the order by multiplier and the single inequality
$v+D<x+P$ (`Credit.Ticket`). The order implies $D\le P$,
so for **every** $u\ge1$ we have
$$
    0<v+Du<x+Pu,\qquad T^s(v+Du)=T^d(x+Pu).
$$
No loop through the high parts is necessary. This is the
useful output of a symbolic procedure. A Boolean answer
alone need not tell us how to construct the smaller start.
-/

namespace Collatz.Credit

open Multiplier

def Ticket (d c r x s v : Nat) :=
  s≤d+c ∧ oddCount s v≤oddCount d x+r ∧ walk s v=walk d x ∧
  Wins v s x d ∧ v+shift d r x s v<x+stride d r

def Meeting (d c x : Nat) :=
  ∃ v s, 0<v ∧ v<x ∧ s≤d+c ∧ walk s v=walk d x

variable {s d c v x r u : Nat}

theorem scale_price (p : oddCount s v≤oddCount d x+r) :
    3^oddCount s v*shift d r x s v=3^oddCount d x*2^s*3^r := by
  rw [shift,Nat.mul_comm (2^s),← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le p,
    Nat.pow_add,Nat.mul_right_comm]

theorem increment_order (p : oddCount s v≤oddCount d x+r) :
    Wins v s x d ↔ shift d r x s v<stride d r ∨
      shift d r x s v=stride d r ∧ v<x := by
  have h : 0<3^oddCount s v := Nat.pow_pos (by decide)
  have b : 0<3^r := Nat.pow_pos (by decide)
  conv =>
    rhs
    rw [← Nat.mul_lt_mul_left h,← Nat.mul_right_inj (Nat.ne_of_gt h),scale_price p,
      stride,← Nat.mul_assoc (3^oddCount s v), Nat.mul_lt_mul_right b,
      Nat.mul_left_inj (Nat.ne_of_gt b)]
  rfl

theorem extend_order (p : oddCount s v≤oddCount d x+r) (w : Wins v s x d)
    (e : v+shift d r x s v<x+stride d r) (high : 0<u) :
    v+shift d r x s v*u<x+stride d r*u := by
  have g := (increment_order p).mp w
  cases u with
  | zero => omega
  | succ u =>
    have := Nat.mul_le_mul_right u (show shift d r x s v≤stride d r by omega)
    rw [Nat.mul_succ,Nat.mul_succ (stride d r)]
    omega

theorem Ticket.run (a : Ticket d c r x s v) (p : 0<u) :
    0<v+shift d r x s v*u ∧ v+shift d r x s v*u<x+stride d r*u ∧
    walk s (v+shift d r x s v*u)=walk d (x+stride d r*u) := by
  obtain ⟨_,b,e,w,h⟩ := a
  refine ⟨?_,extend_order b w h p,?_⟩
  · have k : 0<shift d r x s v :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
    have := Nat.mul_pos k p
    omega
  rw [shift,stride,Nat.mul_assoc,Nat.mul_assoc (2^d),(walk_lift ..).1,(walk_lift d ..).1,
    e,← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le b,Nat.pow_add,Nat.mul_assoc]

theorem Ticket.meet (a : Ticket d c r x s v) (p : 0<u) :
    Meeting d c (x+stride d r*u) := by
  obtain ⟨q,b,e⟩ := a.run p
  exact ⟨_,s,q,b,a.1,e⟩

end Collatz.Credit
