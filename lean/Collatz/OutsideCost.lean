import Collatz.ClockError

/-!
# Chapter overview

In a table of starts $0,\ldots,N-1$ we want to find the
largest value seen by time $n$. Can we get it without
following every row? [Chapter 27](Chapter27.html) uses
the inverse test (`Multiplier.Predicted`) plus one extra starting
row per permitted fall, a step that halves an even input
(`WordGrowth.falls`). The corrected test here
(`Multiplier.repaired`) reduces that list to at
most **one row per eight falls**, rounding up. There
is also a shorter list for recovering every discovery
when the only budget we know is the number of steps.

Here is a reason to look back at first visits. The
height 71 first appears at step five in the table
with 28 rows. Start at 27 and the path is
$$
             27,41,62,31,47,71 .
$$
The fall from 62 reaches 31, still outside the
starting table. If it came back inside, we could
restart there and reach 71 sooner. How much of the
error in the inverse calculation can that fall cause?
-/

/-!
# Halving without coming back inside

Write $z_i=T^i(x)$ and $p_i=3^{h_i}/2^i$, the
multiplier for the first $i$ steps, with $h_i$ odd
inputs (rises). The inverse test for $y$ by time $n$
uses the largest multiplier $p$ over **all** visits
of length at most $n$. It predicts membership when
$D_n(y)=\lfloor y/p\rfloor<N$ (`Multiplier.Predicted`).
To show a height is predicted, it is enough to exhibit
one visit with $z_i/p_i<N$.

Shift the height by one. The quantity $C_i=(z_i+1)/p_i$
starts at $x+1$ and stays constant on a rise.
On a fall it increases by $1/p_i$, where $i$ is
the time **before** the fall. Suppose all positive
steps have stayed outside the table (`Multiplier.StaysOut`).
Then $z_i\ge 2N$ just before each fall. So if
$C_i\le N+1/2$ then
$$
       1/p_i=C_i/(z_i+1)\le (N+1/2)/(2N+1)=1/2.
$$

Induction now gives $C_t\le x+1+f/2$ for $f$ falls,
provided the right side is at most $N+1$
(`Multiplier.outside_credit`). At every fall we have
at least half a unit left in that allowance. The formal
proof clears the denominators.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {N x v t i n b y : Nat}

def StaysOut (N t x : Nat) := ∀ i, 0<i → i≤t → N≤walk i x

theorem first_stays (p : First T N t x) : StaysOut N t x :=
  fun _ a l => (p.prefix l).outside a

private theorem half_step {Q R A z : Nat} (outside : N≤z)
    (h : 2*(R*(2*z+1)) ≤ A*Q) (cap : A≤2*N+1) :
    2*(2*R*(z+1)) ≤ (A+1)*Q := by
  have r : 2*R≤Q := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*z+1)
    rw [Nat.mul_assoc,Nat.mul_comm Q]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
  rw [Nat.mul_add R,Nat.mul_one,Nat.mul_left_comm R] at h
  rw [Nat.mul_assoc 2 R,Nat.mul_add R,Nat.mul_one,Nat.add_mul,Nat.one_mul]
  omega

theorem outside_credit (p : StaysOut N t x) (cap : 2*(x+1)+falls t x≤2*(N+1)) :
    2*(2^t*(walk t x+1))≤(2*(x+1)+falls t x)*3^oddCount t x := by
  induction t with
  | zero => simp [walk,orbit,falls,oddCount]
  | succ t ih =>
    have f := split_count (t+1) x
    rw [InverseTime.last_count] at f
    have := split_count t x
    have a := ih (fun i r l => p i r (by omega)) (by omega)
    have m : walk (t+1) x = T (walk t x) := orbit_succ ..
    rw [InverseTime.last_count]
    by_cases g : walk t x%2=0
    · have e : walk t x=2*walk (t+1) x := by rw [m,T,ite_eq_left g];omega
      have u := half_step (p (t+1) (by omega) (by omega)) (e ▸ a)
        (show 2*(x+1)+falls t x≤2*N+1 by omega)
      rw [g,Nat.add_zero,Nat.pow_succ',show falls (t+1) x=falls t x+1 by omega,
        ← Nat.add_assoc]
      exact u
    · have e : 2*(walk (t+1) x+1)=3*(walk t x+1) := by rw [m,T,ite_eq_right g];omega
      rw [show walk t x%2=1 by omega,Nat.pow_succ,show falls (t+1) x=falls t x by omega,
        Nat.pow_succ,Nat.mul_assoc (2^t),e,Nat.mul_left_comm (2^t),Nat.mul_left_comm 2,
        ← Nat.mul_assoc (2*(x+1)+_),Nat.mul_comm _ 3]
      exact Nat.mul_le_mul_left _ a

/-!
# What a miss costs

Suppose $x+1+f/2\le N$. The **unshifted** quotient
is strictly below $N$ so even this path predicts
its endpoint. The same holds at any later deadline.
Thus a miss requires $2(N-x)\le f+1$.

Also $x$ is odd since the path has to leave at once.
It must take at least two steps to have a fall without
returning. An initial rise followed by a fall would
end at $(3x+1)/4\le x$ for positive $x$. Two initial
rises mean $x\equiv3\bmod4$ (`Multiplier.outside_miss`).
-/

theorem outside_predict (p : StaysOut N t x) (l : t≤n)
    (cap : 2*(x+1)+falls t x≤2*N) : Predicted N n (walk t x) := by
  apply prediction_iff.mpr
  refine ⟨x,t,by omega,l,rfl,?_⟩
  have h := Nat.le_trans (outside_credit p (by omega)) (Nat.mul_le_mul_right _ cap)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 2 N] at h
  have := Nat.two_pow_pos t
  omega

theorem outside_miss (p : StaysOut N t x) (h : x<N) (l : t≤n)
    (a : ¬Predicted N n (walk t x)) :
    2*(N-x)≤falls t x+1 ∧ x%4=3 ∧ 2*N≤3*x+1 := by
  have q : ¬2*(x+1)+falls t x≤2*N := fun e => a (outside_predict p l e)
  have d : 2≤t := by
    apply Nat.le_of_not_gt
    intro b
    have : t=0 ∨ t=1 := by omega
    rcases this with rfl | rfl
    · simp [falls] at q
      omega
    have u : N≤T x := p 1 (by decide) (by decide)
    by_cases g : x%2=0
    · rw [T,ite_eq_left g] at u;omega
    simp [falls,oddCount,show x%2=1 by omega] at q
    omega
  have u : N≤T x := p 1 (by decide) (by omega)
  have w : N≤T (T x) := p 2 (by decide) d
  unfold T at u w
  split at u <;> split at w <;> split at w <;> omega

end Collatz.Multiplier
