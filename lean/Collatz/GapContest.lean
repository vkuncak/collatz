import Collatz.RowWinner

/-!
# Could a better multiplier need a larger start?

Assume $x$ is the least start for its endpoint at
deadline $n$. Every prefix has the same property
(`Multiplier.least_prefix`), because a smaller start
for a prefix could follow the rest of the path.

Suppose the word loses for the first time at step $n$.
The earlier prefixes won, so at those steps the profile
agreed with the actual multiplier. Charging at most
$1/3$ per odd step, including the last step, gives
$$
     3\cdot2^n T^n(x)\le 3^h(3x+h).
$$
A better rival starts at $v\ge x$ and arrives in
$s\le n$ steps with $a\le h$ odd inputs. Put
$A=3^h2^s$ and $B=3^a2^n$. A tie cannot defeat us.
With a strictly better multiplier $A<B$, comparison
at the endpoint gives
$$
            3x(B-A)\le hA\le nA.
$$

Suppose $3^k<C(2^d-3^k)$ whenever $3^k<2^d$ and
$1\le d\le n$ (`LastSource.GapThrough`).
Use $k=h-a$ and $d=n-s$. Then $A<C(B-A)$, so the
first loss would require $3x<Cn$. Induction now
rules out **every** loss if $3x\ge Cn$.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {n s x v y : Nat}

theorem prefix_cost (p : ∀ i<n, ¬Loss x i) :
    3*(2^n*walk n x)≤3^oddCount n x*(3*x+oddCount n x) := by
  cases n with
  | zero => simp [walk,orbit,oddCount,Nat.mul_comm]
  | succ n =>
    have q := profile_cost n x
    have k := p n (Nat.lt_succ_self _)
    rw [passes_of_survives k] at q
    rw [InverseTime.last_count,Nat.pow_succ,Nat.mul_assoc,
      show walk (n+1) x=T (walk n x) from orbit_succ ..,Nat.pow_add]
    rcases Nat.mod_two_eq_zero_or_one (walk n x) with e|e
    · have f : 2*T (walk n x)=walk n x := by unfold T;split <;> omega
      rw [e,f,Nat.add_zero,Nat.pow_zero,Nat.mul_one]
      exact q
    have f : 2*T (walk n x)=3*walk n x+1 := by unfold T;split <;> omega
    rw [e,f,Nat.pow_one,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^n),← Nat.add_assoc,
      Nat.mul_comm (3^oddCount n x) 3]
    exact cost_step _ _ _ _ q (test_bound k)

theorem no_small_defeat (p : ∀ i<n, ¬Loss x i)
    (e : walk s v=walk n x) (b : x≤v) :
    3^oddCount s v*2^n*(3*x) ≤ 3^oddCount n x*2^s*(3*x+oddCount n x) := by
  have a := Nat.le_trans (Nat.mul_le_mul_left _ b) (TwoSided.backward s v)
  rw [e] at a
  calc
    _ = (2^n*3)*(3^oddCount s v*x) := by ac_rfl
    _ ≤ (2^n*3)*(2^s*walk n x) := Nat.mul_le_mul_left _ a
    _ = 2^s*(3*(2^n*walk n x)) := by ac_rfl
    _ ≤ 2^s*(3^oddCount n x*(3*x+oddCount n x)) := Nat.mul_le_mul_left _ (prefix_cost p)
    _ = _ := by ac_rfl

open LastSource

variable {C h a : Nat}

theorem inverse_gap (gap : GapThrough n C) (l : s≤n) (u : a≤h)
    (b : 3^h*2^s<3^a*2^n) :
    3^h*2^s<C*(3^a*2^n-3^h*2^s) := by
  have j : 3^h*2^s=3^a*2^s*3^(h-a) := by
    rw [Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_of_le u]
  have i : 3^a*2^n=3^a*2^s*2^(n-s) := by
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le l]
  rw [j,i] at b ⊢
  have m := Nat.lt_of_mul_lt_mul_left b
  have q : h-a<n-s :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2≤3) _) m)
  have z := gap (n-s) (h-a) (by omega) (by omega) (by omega) m
  rw [← Nat.mul_sub,Nat.mul_left_comm C]
  exact Nat.mul_lt_mul_of_pos_left z (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))

theorem defeats_need_room {A B : Nat} (c : A<C*(B-A))
    (d : B*(3*x)≤A*(3*x+h)) (b : 0<h) : 3*x<C*h := by
  have u := Nat.mul_lt_mul_of_pos_right c b
  rw [Nat.mul_add] at d
  have i : (B-A)*(3*x)≤A*h := by rw [Nat.sub_mul];omega
  rw [Nat.mul_comm C, Nat.mul_assoc] at u
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt i u)

theorem least_wins (gap : GapThrough n C) (big : C*n≤3*x)
    (v0 : LeastBy n (walk n x) x) : ¬Loss x n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have p : ∀ i<n, ¬Loss x i := by
      intro i h
      exact ih i h (fun t b g u => gap _ _ g (by omega))
        (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt h)) big)
        (least_prefix v0 (Nat.le_of_lt h))
    rintro ⟨v,s,l,u,e,g|⟨_,b⟩⟩
    · have z := inverse_gap gap l u g
      have f := no_small_defeat p e (v0.2 v s l e)
      have h := WordGrowth.split_count n x
      have j : 0<n := by
        apply Nat.lt_of_not_ge
        intro d
        exact Nat.not_lt_of_ge (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) u)
          (Nat.pow_le_pow_right (by decide) (by omega))) g
      exact Nat.not_lt_of_ge big (defeats_need_room z
        (Nat.le_trans f (Nat.mul_le_mul_left _ (by omega))) j)
    exact Nat.not_lt_of_ge (v0.2 v s l e) b

/-!
# How small can the table be?

The first direction used $x\ge2^n$. To test smaller
starts, supply an estimate on gaps in the opposite
direction as well. Write $M$ for a number such that
$3^k\le M(3^k-2^d)$ if $2^d<3^k$ and $1\le d,k\le n$
(`Multiplier.CoversGaps`). The letter $M$ here is a
constant in the inequality.

For a winning word let $H=3^h$ and let $B$ be the best
**earlier** multiplier in the same units
(`Multiplier.previous`). Then $B<H\le M(H-B)$.
An earlier visit from $v\le x$ would force
$3xH\le B(3v+n)$ and hence $3x<Mn$.
If the true minimum $v$ arrives at time $n$ itself,
we know $v\ge x-\lfloor n/3\rfloor$. Under
$3x\ge (C+1)n$ the previous argument shows its
word wins too. Winners for the same time and endpoint
are unique. This proves $x=v$.

We have reduced the comparison to integer inequalities.
[The last step](results.html#r-one-binary) in the Mathlib
project verifies the bounds for $x\ge2^n$ unconditionally.
-/

variable {M : Nat}

theorem earlier_cost (l : s<n) (e : walk s v=y) :
    3*(2^n*y)≤previous n y*(3*v+n) := by
  cases n with
  | zero => omega
  | succ t =>
    have f := profile_cost s v
    rw [e] at f
    have dh := WordGrowth.split_count s v
    have j : 3*(2^t*y)≤profile t y*(3*v+oddCount s v) := by
      have u : s≤t := by omega
      induction u with
      | refl => exact f
      | @step i w h =>
        rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm]
        refine Nat.le_trans (Nat.mul_le_mul_left _ (h (Nat.lt_succ_of_le w))) ?_
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (profile_next ..)
    rw [previous,Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans j (Nat.mul_le_mul_left _ (by omega)))

theorem earlier_defeat (c : CoversGaps n M) (big : M*n≤3*x)
    (p : ¬Loss x n) (l : s<n) (e : walk s v=walk n x) : x<v := by
  apply Nat.lt_of_not_ge
  intro b
  have h := Nat.lt_of_le_of_lt (Nat.zero_le _) l
  have z : previous n (walk n x)< M*(3^oddCount n x-previous n (walk n x)) := by
    apply Nat.lt_of_lt_of_le (previous_lt p)
    obtain ⟨r,d,k,u,w,a,f,g,j,i⟩ := gap_data p h
    rw [g,j,← Nat.mul_sub,Nat.mul_left_comm M]
    exact Nat.mul_le_mul_left _ (c.2 _ _ u w a f i)
  have t : 3^oddCount n x*(3*x)≤previous n (walk n x)*(3*x+n) := by
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (TwoSided.backward ..))
      (Nat.le_trans (earlier_cost l e) (Nat.mul_le_mul_left _ (by omega)))
  exact Nat.not_lt_of_ge big (defeats_need_room z t h)

theorem winner_with_gaps (g : GapThrough n C) (c : CoversGaps n M)
    (bg : (C+1)*n≤3*x) (bc : M*n≤3*x) (p : ¬Loss x n) : OwnRow x n := by
  have z := least_spec n (walk n x)
  obtain ⟨s,l,e⟩ := z.1
  have j := input_le (Nat.le_refl n) (show walk n x=walk n x from rfl)
  have k : s=n := Nat.le_antisymm l
    (Nat.le_of_not_gt fun f => Nat.not_lt_of_ge j (earlier_defeat c bc p f e))
  subst s
  have u := (winner_profile p).le_start
  have r := estimate_le (Nat.le_refl n) e
  have w : ¬Loss (leastInput n (walk n x)) n := by
    refine least_wins g ?_ ?_
    · rw [Nat.add_mul,Nat.one_mul] at bg
      omega
    rw [e]
    exact z
  have f := one_per_height w p e
  refine ⟨Nat.lt_succ_self _,?_⟩
  intro i a v d b
  have h := z.2 v i a b
  exact ⟨Nat.le_antisymm a (Nat.le_of_not_gt fun k => Nat.not_lt_of_ge
    (Nat.le_of_lt_succ d) (earlier_defeat c bc p k b)),by omega⟩

theorem least_own_iff (g : GapThrough n C) (c : CoversGaps n M)
    (bg : (C+1)*n≤3*x) (bc : M*n≤3*x) :
    (LeastBy n (walk n x) x ↔ ¬Loss x n) ∧ (OwnRow x n ↔ ¬Loss x n) := by
  have h := @least_wins n x C g (by rw [Nat.add_mul] at bg;omega)
  have d := winner_with_gaps g c bg bc
  exact ⟨⟨h,fun f => (d f).least⟩,⟨fun f => h f.least,d⟩⟩

theorem least_at_size (g : GapThrough n C) (b : C*n≤3*2^n)
    (high : 2^n≤x) :
    (LeastBy n (walk n x) x ↔ ¬Loss x n) ∧ (OwnRow x n ↔ ¬Loss x n) := by
  have h := @least_wins n x C g (by omega)
  exact ⟨⟨h,fun f => (winner_large high f).least⟩,
    ⟨fun f => h f.least,winner_large high⟩⟩

end Collatz.Multiplier
