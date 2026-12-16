import Collatz.StreamCarry

/-!
# Chapter overview

A verifier reads two padded binary words of the same length in
lockstep, low bits first. Does the second word name the result
of applying $k$ shortcut steps to the first? Zero is allowed, the
empty pair represents $(0,0)$, and the clock runs through 1.
This is exactly the transition relation used in
[Chapter 66](Chapter66.html). We count a rejecting sink.

After reading $d<k$ pairs with low parts $x,y$, the verifier has
to test the following equation on the remaining high parts $u,v$
(`Pairs.Row.accepts`):
$$
 T^{k-d}(3^h u+c)=y+2^d v,
 \qquad c=T^d(x),\quad h=\#\text{ rises in these }d\text{ steps}.
$$
The machine of [Chapter 64](Chapter64.html) could wait before
writing any output. Here the verifier must remember **all** $d$
bits of $y$ even if the input has a very simple parity pattern.

After $k$ pairs a simpler test takes over. The variable $r$ is
zero, $d$ stays at $k$, and only the difference $c-y$ matters.
We will recover the indispensable data from the accepted pairs
alone, by varying $u$ in steps of $2^k$ (`Pairs.Row.gain`).
-/

/-!
# Building a continuation

First solve $3^h u+c=a$ modulo $2^r$ for any desired low
part $a$. This works because the multiplier is odd. So we
can prescribe how many rises remain. Next vary the high part
again to fit any low output $y$. Each variation by $2^r$
changes the answer by an odd power-of-three multiplier, and
again every requested bit pattern is possible.
-/

namespace Collatz.Pairs

open WordGrowth

structure Row where
  r : Nat
  h : Nat
  c : Nat
  d : Nat
  y : Nat
deriving DecidableEq, Repr

def Row.accepts (s : Row) (u v : Nat) :=
  walk s.r (3^s.h*u+s.c)=s.y+2^s.d*v

def Row.gain (s : Row) (u : Nat) :=
  s.h + oddCount s.r (3^s.h*u+s.c)

theorem solve {d y : Nat} (h c : Nat) (small : y<2^d) :
    ∃ u, u<2^d ∧ ∃ v, 3^h*u+c = y+2^d*v := by
  let u := binaryRoot (3^h) (c+(2^d-y)) d
  obtain ⟨t,eq⟩ := binaryRoot_dvd (odd_three_pow h) (c+(2^d-y)) d
  refine ⟨u,binaryRoot_lt _ _ _,?_⟩
  change 3^h*u+(c+(2^d-y)) = 2^d*t at eq
  cases t with
  | zero => rw [Nat.mul_zero] at eq; omega
  | succ v => exact ⟨v,by rw [Nat.mul_succ] at eq; omega⟩

theorem move (s : Row) (u t : Nat) :
    walk s.r (3^s.h*(u+2^s.r*t)+s.c) =
      walk s.r (3^s.h*u+s.c) + 3^(s.gain u)*t ∧
    s.gain (u+2^s.r*t)=s.gain u := by
  have eq : 3^s.h*(u+2^s.r*t)+s.c=3^s.h*u+s.c+2^s.r*(3^s.h*t) := by
    rw [Nat.mul_add,Nat.mul_left_comm (3^s.h) (2^s.r)]; omega
  unfold Row.gain
  obtain ⟨out,ct⟩ := walk_lift s.r (3^s.h*u+s.c) (3^s.h*t)
  rw [eq,out,ct,Nat.add_comm s.h (oddCount _ _),Nat.pow_add,Nat.mul_assoc]
  simp [Nat.add_comm]

theorem realize {s : Row} (valid : s.y<2^s.d) {a : Nat} (fit : a<2^s.r) :
    ∃ u v, s.accepts u v ∧ s.gain u = s.h + oddCount s.r a := by
  obtain ⟨u,_,w,eq⟩ := solve s.h s.c fit
  have e : s.gain u=s.h+oddCount s.r a := by
    rw [Row.gain,eq,(walk_lift _ _ _).2]
  obtain ⟨t,_,v,ev⟩ := solve (s.gain u) (walk s.r (3^s.h*u+s.c)) valid
  refine ⟨u+2^s.r*t,v,?_,(move s u t).2.trans e⟩
  rw [Row.accepts,(move s u t).1,Nat.add_comm _ (3^(s.gain u)*t)]
  exact ev

theorem shift {s : Row} {u v k : Nat} (clock : s.r+s.d=k) (e : s.accepts u v) :
    s.accepts (u+2^k) (v+3^(s.gain u)) := by
  unfold Row.accepts at *
  rw [← clock,Nat.pow_add,(move s u (2^s.d)).1,e,Nat.mul_add,
    Nat.mul_comm (3^(s.gain u)),Nat.add_assoc]

end Collatz.Pairs
