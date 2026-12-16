import Collatz.Lift

/-!
# Chapter overview

Suppose a computer has to read a positive integer in binary, one
bit at a time from the right. It must write the answer in the same
order. Give it a fixed number $k$ of Collatz steps. Can we describe
the smallest machine for **every** $k$?

We start with a machine that may wait before writing. An input bit
is either 0 or 1. An edge (`Stream.Edge`) tells us which low bits to write
and which state to use next. At the end each state has a final word
to write. This is called a subsequential transducer. We count states,
including the start, and require correctness on canonical positive
inputs. We keep iterating through 1.

The number of states grows exponentially, but three integers
(`Stream.State`) suffice to name a state. One counts the remaining steps.
The other two come from the [lifting formula](Chapter02.html).
They describe a multiplication and a carry. We will see exactly
which parts of this cost come from choosing parities and which
remain even after the entire parity word is known.
-/

/-!
# Reading a bit

When the unread high part is $u$, a state $(r,h,c)$ still owes us
$$
                       H^r(3^h u+c).
$$
Here $H$ (`Stream.rule`) is the shortcut $T$ when the flag is false and
the ordinary map when it is true. The number $h$ counts the rises
already processed. The carry satisfies $0\le c<3^h$ (`Stream.State.valid`).

Take $k=3$ and read 13, written 1101. In reading order the first
three bits are 1, 0, 1. The successive calculations left to do are
$$
 T^3(u),\quad T^2(3u+2),\quad T(3u+1),\quad 3u+2.
$$
The final input bit is 1. We write 1 and keep carry 2. Writing
that 2 gives two more bits, 0 and 1, so the result is 5. Indeed
$13\to20\to10\to5$.
-/

namespace Collatz.Stream

def rule (slow : Bool) : Nat → Nat := if slow then ordinary else T

structure State where
  r : Nat
  h : Nat
  c : Nat
deriving DecidableEq, Repr

def start (k : Nat) : State := ⟨k,0,0⟩

def State.valid (s : State) : Prop := s.c < 3^s.h

def State.value (s : State) (slow : Bool) (u : Nat) :=
  orbit (rule slow) s.r (3^s.h * u + s.c)

/-- Low bits are specified by a width and a value. Width one with
value zero emits a zero. Width zero emits nothing. -/
structure Edge where
  width : Nat
  low : Nat
  dest : State
deriving Repr

def Edge.valid (e : Edge) : Prop := e.low < 2^e.width ∧ e.dest.valid

def Edge.value (e : Edge) (slow : Bool) (u : Nat) :=
  e.low + 2^e.width * e.dest.value slow u

/-- A clock with one ordinary step left may end just before
the halving of an even numerator. In that case write its zero. -/
def read (slow : Bool) (s : State) (b : Nat) : Edge :=
  let z := 3^s.h * b + s.c
  if s.r = 0 then ⟨1,z%2,⟨0,s.h,z/2⟩⟩
  else if z%2 = 0 then ⟨0,0,⟨s.r-1,s.h,z/2⟩⟩
  else if slow then ⟨if s.r=1 then 1 else 0,0,⟨s.r-2,s.h+1,(3*z+1)/2⟩⟩
  else ⟨0,0,⟨s.r-1,s.h+1,(3*z+1)/2⟩⟩

theorem read_valid {s : State} (slow : Bool) (v : s.valid) {b : Nat} (bit : b<2) :
    (read slow s b).valid := by
  have z : 3^s.h*b+s.c < 2*3^s.h := by
    unfold State.valid at v
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> simp <;> omega
  simp only [read,Edge.valid,State.valid]
  split
  · simp; omega
  split
  · simp; omega
  split
  · simp only [Nat.pow_succ]
    exact ⟨Nat.two_pow_pos _,by omega⟩
  · simp [Nat.pow_succ]; omega

/-!
## Why the same rule works for both clocks

Put $u=b+2v$ and $z=3^h b+c$. The argument is $2\cdot3^h v+z$.
An odd $z$ uses two ordinary steps to get the same result as
one shortcut step. If time is up, the next bit is exactly $z\bmod2$.
No choice depends on a bit that has not yet been read.
-/

theorem read_value (slow : Bool) (s : State) (b u : Nat) :
    s.value slow (b+2*u) = (read slow s b).value slow u := by
  obtain ⟨r,h,c⟩ := s
  let z := 3^h*b+c
  have eq : 3^h*(b+2*u)+c = 2*(3^h*u)+z := by
    rw [Nat.mul_add, Nat.mul_left_comm (3^h) 2]; unfold z; omega
  simp only [Edge.value,State.value,read,eq]
  change orbit (rule slow) r (2*(3^h*u)+z) = _
  cases r with
  | zero => simp [orbit]; unfold z; omega
  | succ r =>
    by_cases e : z%2=0
    · have t : rule slow (2*(3^h*u)+z) = 3^h*u+z/2 := by
        cases slow <;> simp [rule,T,ordinary] <;> split <;> omega
      rw [orbit,t]
      simp [show (3^h*b+c)%2=0 from e,z]
    · have e' : (3^h*b+c)%2≠0 := e
      have t : T (2*(3^h*u)+z) = 3^(h+1)*u+(3*z+1)/2 := by
        rw [Nat.pow_succ',Nat.mul_assoc]
        unfold T; split <;> omega
      cases slow with
      | false =>
        rw [orbit, show rule false=T from rfl,t]
        simp [e',z]
      | true =>
        have t' : ordinary (2*(3^h*u)+z) = 2*(3^(h+1)*u+(3*z+1)/2) := by
          rw [← t]; unfold T ordinary; split <;> omega
        have even (x : Nat) : ordinary (2*x)=x := by unfold ordinary; split <;> omega
        rw [orbit,show rule true=ordinary from rfl,t']
        cases r <;> simp [e',z,orbit,even]

end Collatz.Stream
