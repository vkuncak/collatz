import Collatz.OutsideCost
import Collatz.RecordEdge

/-!
# When is the first visitor also a multiplier winner?

Think of an arrival at time $t$ which no row below
$N$ could make earlier (`Multiplier.UnseenBefore`).
It may tie with other rows at that date. Suppose the
number of falls $f$ is at most twice the distance
$d=N-x$ from the cutoff. Our half-unit estimate gives
$$
               (T^t(x)+1)/p_t\le N+1 .
$$
A visit with a strictly larger multiplier would have
to start at $v<N$. Indeed its shifted initial value
$v+1$ is at most the same shifted endpoint divided
by that larger multiplier, strictly below $N+1$.

[Chapter 19](Chapter19.html) shows we may trim such
a rival to have at most as many rises while keeping
the strict advantage. It must then arrive earlier.
This contradiction proves that the actual path
attains the best multiplier (`Multiplier.short_pass`).
With ties settled by the least start (`FirstRows.First`),
it also wins the comparison with ties (`Multiplier.short_winner`).
The criterion works at partial as well as complete
binary blocks.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {N x v t i n b y : Nat}

theorem UnseenBefore.stays (a : UnseenBefore N t (walk t x)) : StaysOut N t x := by
  intro i p l
  apply Nat.le_of_not_gt
  intro q
  apply a (t-i) (by omega) _ q
  unfold walk
  rw [← orbit_add,Nat.add_sub_of_le l]

theorem TableRecord.early (p : TableRecord N t y) : UnseenBefore N t y := by
  intro i l v h e
  exact Nat.lt_irrefl _ (p.2.2 i l y (all_seen.mpr ⟨v,i,h,Nat.le_refl _,e⟩))

theorem near_cost (p : StaysOut N t x) (b : 2*x+falls t x≤2*N) :
    2^t*(walk t x+1)≤(N+1)*3^oddCount t x := by
  have a := outside_credit p (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  rw [← Nat.mul_assoc 2 (N+1)]
  exact Nat.le_trans a (Nat.mul_le_mul_right _ (by omega))

theorem short_pass (p : UnseenBefore N t (walk t x))
    (b : 2*x+falls t x≤2*N) : passes x t := by
  apply Classical.byContradiction
  intro u
  obtain ⟨v,i,l,r,e,g⟩ := (strict_iff ..).mpr u
  have d : i<t := by
    by_cases q : i=t
    · subst i
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (by decide : 0<3) r)) g).elim
    omega
  have c := near_cost p.stays b
  have a := shifted_lower i v
  have h : 3^oddCount i v*(v+1)≤2^i*(walk t x+1) := by rw [e] at a;omega
  have m := Nat.le_of_not_gt (p i d v · e)
  have w : 3^oddCount t x*2^i*(N+1)<3^oddCount t x*2^i*(N+1) := by
    calc
      _ < 3^oddCount i v*2^t*(N+1) := Nat.mul_lt_mul_of_pos_right g (by omega)
      _ ≤ 3^oddCount i v*2^t*(v+1) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^t*(3^oddCount i v*(v+1)) := by ac_rfl
      _ ≤ 2^t*(2^i*(walk t x+1)) := Nat.mul_le_mul_left _ h
      _ = 2^i*(2^t*(walk t x+1)) := by ac_rfl
      _ ≤ 2^i*((N+1)*3^oddCount t x) := Nat.mul_le_mul_left _ c
      _ = _ := by ac_rfl
  exact Nat.lt_irrefl _ w

theorem short_winner (a : First T N t x) (b : 2*x+falls t x≤2*N) : ¬Loss x t := by
  rintro ⟨v,i,l,r,e,g⟩
  rcases g with w|⟨c,d⟩
  · exact (strict_iff ..).mp ⟨v,i,l,r,e,w⟩ (short_pass (first_unseen a) b)
  have u := a.1
  exact Nat.not_lt_of_ge (a.2 i l v (by omega) e).2 d

theorem short_estimate (p : StaysOut N t x) (b : 2*x+falls t x≤2*N) :
    profileStart t (walk t x)≤N := by
  have r := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _)
    (Nat.two_pow_pos t)) (near_cost p b)
  have u := Nat.lt_of_lt_of_le r (Nat.mul_le_mul_left _ (profile_ge x t))
  exact Nat.le_of_lt_succ (predicted_start.mp (show Predicted (N+1) t (walk t x) from u))

end Collatz.Multiplier
