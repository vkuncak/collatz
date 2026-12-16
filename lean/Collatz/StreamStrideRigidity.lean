import Collatz.StreamStrideConstant

/-!
# Returning to arbitrary positive starts

We have proved that every value of $g$ equals $h(0)$.
In particular $S(1)=S(2)$. Every odd start $x$ has the
answer at $3x+1$, which is $g(x)$. For even starts apply
the same theorem inductively to the question of $2x$
on the smaller input $x$.

The result (`Basin.Stride.rigid`) allows *any* fixed
positive number of steps per block. As one application,
a regular question that is periodic in time along every
orbit with the same period must give the same answer on
all positive inputs.
-/

namespace Collatz.Basin

open TwoBases

variable {S : Question} {m : Nat}

theorem Stride.link (a : Stride S m) (r : Regular S) (x : Nat) :
    S (3*x+1) ↔ S 2 := by
  have g := good a r
  have h := good a.twice r.twice
  have k := agreement g h (bridge a g h) x
  rw [Nat.add_comm]
  exact k

theorem Stride.rigid (a : Stride S m) (r : Regular S) (x : Nat) (p : 0<x) :
    S x ↔ S 1 := by
  induction x using Nat.strongRecOn generalizing S with
  | ind x ih =>
    have e : S 1 ↔ S 2 := a.link r 0
    by_cases b : x%2=0
    · have t := ih (x/2) (by omega) a.twice r.twice (by omega)
      change S (2*(x/2)) ↔ S 2 at t
      rw [show 2*(x/2)=x by omega] at t
      exact t.trans e.symm
    exact (a.odd b).trans ((a.link r x).trans e.symm)

end Collatz.Basin
