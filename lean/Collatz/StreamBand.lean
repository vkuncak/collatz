import Collatz.StreamWindows

/-!
# Chapter overview

A computer may need a single yes/no answer about a trajectory.
Fix $k$ shortcut steps and read $k$ bits of $x$, low first.
Put a leading one in front, so the **actual start** is $2^k+x$.
Does its value at time $k$ reach $3^B$? For $B=k-f$ this asks
whether the final value attains the fraction $1/(2\cdot3^f)$
of the shifted maximum $M(k+1,k)+1$ in
[Chapter 17](Chapter17.html).

In [Chapter 69](Chapter69.html) the multiplier was already fixed.
Here the machine must still discover how many rises the input
causes. The surprising simplification is that we can keep cutting
away high bits of the carry. We determine exactly how much of
the state can be forgotten, for this observation and at this depth.
The key question about a continuation (`Bands.test`) is whether
it supplies enough rises. It has a useful observable of its own:
how many low bits can force a yes, independently of all later
bits (`Bands.CanForce`)?
-/

/-!
# From a high value to a Boolean test

The first $d$ bits determine a rise count $h$ and a carry $c$.
At $d=k$ the actual value is exactly $3^h+c$, with $0\le c<3^h$.
It lies in the requested band exactly when $h\ge B$.

At an earlier depth $d$, the unseen word is an $r$-bit number
$u$, where $k=d+r$. In the remaining test we can let $u$ range
over all natural numbers, since the answer depends only on its
low $r$ bits.
-/

namespace Collatz.Bands

def test (r h c B u : Nat) := B ≤ h+oddCount r (3^h*u+c)

def CanForce (r h c B d : Nat) :=
  ∃ u, ∀ v, test r h c B (u+2^d*v)

variable {x y r d h c B : Nat}

theorem height {k : Nat} (l : x<2^k) :
    3^B ≤ walk k (2^k+x) ↔ B≤oddCount k x := by
  have a : walk k x<3^oddCount k x :=
    Stream.available_valid (Stream.low_state false x k 0 l)
  have eq := (walk_lift k x 1).1
  simp only [Nat.mul_one] at eq
  rw [Nat.add_comm,eq]
  constructor
  · intro high
    apply Nat.le_of_not_lt
    intro no
    have m := Nat.pow_le_pow_right (by decide : 0<3) no
    rw [Nat.pow_succ] at m
    omega
  · exact fun le => Nat.le_trans (Nat.pow_le_pow_right (by decide) le) (Nat.le_add_left _ _)

theorem split (d r x u : Nat) :
    oddCount (d+r) (x+2^d*u)=
      oddCount d x+oddCount r (3^oddCount d x*u+walk d x) := by
  rw [oddCount_add,(walk_lift d x u).1,(walk_lift d x u).2,Nat.add_comm (walk d x)]

theorem observes (l : x<2^d) {u : Nat} (fit : u<2^r) :
    3^B ≤ walk (d+r) (2^(d+r)+(x+2^d*u)) ↔
      test r (oddCount d x) (walk d x) B u := by
  rw [height (Pairs.extend l fit),split,test]

theorem reduce (r x : Nat) : oddCount r (x%2^r)=oddCount r x := by
  have e := (walk_lift r (x%2^r) (x/2^r)).2
  rw [Nat.mod_add_div] at e
  exact e.symm

theorem same_low (e : x%2^r=y%2^r) : oddCount r x=oddCount r y := by
  rw [← reduce r x,← reduce r y,e]

theorem suffix (r h c B u : Nat) : test r h c B (u%2^r) ↔ test r h c B u := by
  unfold test
  have e := (walk_lift r (3^h*(u%2^r)+c) (3^h*(u/2^r))).2
  rw [Nat.mul_left_comm (2^r) (3^h),Nat.add_right_comm,← Nat.mul_add,
    Nat.mod_add_div] at e
  rw [e]

theorem same_carry (e : x%2^r=y%2^r) (h B : Nat) :
    test r h x B=test r h y B := by
  funext u
  unfold test
  have m : (3^h*u+x)%2^r=(3^h*u+y)%2^r := by rw [Nat.add_mod,e,← Nat.add_mod]
  rw [same_low m]

end Collatz.Bands
