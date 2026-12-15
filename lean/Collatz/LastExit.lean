import Collatz.OutsideCost

/-!
# Start at the last exit

What if an arbitrary visit took some steps inside
the table? Keep the suffix beginning at the **last**
state below $N$ (`Multiplier.last_exit`). Its length
and number of falls can only decrease. The new
starting row can change. The deadline and target do
not change. At a first appearance the switch is
unnecessary.

Let $d=N-x$ for this new start, so the last row
has $d=1$. A missed height needs $2d\le f+1$ and
$x\equiv3\bmod4$ by the previous argument. There is a
second restriction from counting the $h$ rises. Each
rise can cost at most a third of a row in the units
of the best inverse multiplier. The first two steps
here are rises. On the second step the previous
multiplier is already $3/2$, so this bound is strict.
The [old estimate](results.html#r-last-rows) becomes $3d<h$.

Thus a miss from distance $d$ needs at least $2d-1$
falls and $3d+1$ rises. Adding gives at least $5d$
steps (`Multiplier.missed_counts`). The example
of 71 from 27 realizes all three equalities on the
integer counts. These inequalities concern a visit
which stays out after leaving. They make no such
claim about a longer history before the last exit.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {N x v t i n b y : Nat}

theorem last_exit (h : v<N) (s : Nat) :
    ∃ x t, x<N ∧ t≤s ∧ walk t x=walk s v ∧ StaysOut N t x ∧ falls t x≤falls s v := by
  induction s using Nat.strongRecOn generalizing v with
  | ind s ih =>
    by_cases a : StaysOut N s v
    · exact ⟨v,s,h,Nat.le_refl _,rfl,a,Nat.le_refl _⟩
    unfold StaysOut at a
    obtain ⟨i,p⟩ := Classical.not_forall.mp a
    obtain ⟨r,p⟩ := Classical.not_imp.mp p
    obtain ⟨u,p⟩ := Classical.not_imp.mp p
    obtain ⟨x,t,b,l,g,q,c⟩ := ih (s-i) (by omega) (Nat.lt_of_not_ge p)
    have m : walk (s-i) (walk i v)=walk s v := by
      unfold walk
      rw [← orbit_add,Nat.add_sub_of_le u]
    have f := falls_add i (s-i) v
    rw [Nat.add_sub_of_le u] at f
    exact ⟨x,t,b,by omega,g.trans m,q,by omega⟩

private theorem rise_strict (hx : x%4=3) (h : 2≤t) :
    3*(2^t*walk t x)<profile t (walk t x)*(3*x+oddCount t x) := by
  induction h with
  | refl =>
    have r : T x%2=1 := by unfold T;split <;> omega
    have a : oddCount 2 x=2 := by simp [oddCount,show x%2=1 by omega,r]
    have e : 4*walk 2 x=9*x+5 := by
      change 4*T (T x)=9*x+5
      unfold T at *
      split <;> split <;> omega
    have q := profile_ge x 2
    rw [a] at q ⊢
    have y := Nat.mul_le_mul_right (3*x+2) q
    exact Nat.lt_of_lt_of_le (by omega) y
  | @step i _ ih =>
    have b := (profile_bounds i (walk i x)).1
    have a := next_profile x i
    rw [InverseTime.last_count]
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right _ a)
    rw [Nat.pow_succ,Nat.mul_assoc,show walk (i+1) x=T (walk i x) from orbit_succ ..]
    rcases Nat.mod_two_eq_zero_or_one (walk i x) with e|e
    · have q : 2*T (walk i x)=walk i x := by unfold T;split <;> omega
      rw [q,e,Nat.pow_zero,Nat.one_mul,Nat.add_zero]
      exact ih
    have q : 2*T (walk i x)=3*walk i x+1 := by unfold T;split <;> omega
    rw [q,e,Nat.pow_one,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^i),← Nat.add_assoc,
      Nat.mul_succ,Nat.mul_assoc 3 (profile ..)]
    omega

theorem missed_counts (p : StaysOut N t x) (h : x<N) (l : t≤n)
    (a : ¬Predicted N n (walk t x)) :
    3*(N-x)<oddCount t x ∧ 2*(N-x)≤falls t x+1 ∧ 5*(N-x)≤t := by
  obtain ⟨b,d,_⟩ := outside_miss p h l a
  have k := (missed_sources a l rfl).1
  have := split_count t x
  have q := rise_strict d (by omega : 2≤t)
  have m : 3*N<3*x+oddCount t x := by
    apply Nat.lt_of_not_ge
    intro g
    have z := Nat.lt_of_lt_of_le q (Nat.mul_le_mul_left _ g)
    exact a (predicted_later (Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_lt_of_eq z (by ac_rfl)) : Predicted N t (walk t x)) l)
  omega

end Collatz.Multiplier
