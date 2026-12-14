import Collatz.GapContest

/-!
# What if the least start arrives early?

Suppose $x$ is the least start for $y$ by time $n$.
It gets there at time $s$, perhaps **before** $n$.
This makes it the least start by time $s$ as well.
If $x\ge 2^n$ we already know that it wins the
comparison up to $s$.

What about a rival with a larger multiplier and
**more time** $t$, where $s<t\le n$? Its odd count
$a$ must exceed our $h$. Set $A=3^h2^t$, $B=3^a2^s$.
Then $B-A$ is a positive multiple of $3^h2^s$,
so $A\le2^{t-s}(B-A)$. Since the rival starts no
lower than $x$, we also have
$$
        3x(B-A)\le sA .
$$
This is impossible when $x\ge2^n$ since
$s 2^{t-s}\le2^t\le2^n$. Thus every visit from
the minimum still maximizes the multiplier up to
the full deadline. When $s=0$ use $x>0$ directly.

This gives a second sufficient condition complementing
[the target threshold](results.html#r-one-shift).
The target may lie below $3^n$. Here the restriction
is on the *least start*. We supply the elementary step
below and [combine it with the number-theoretic bound](results.html#r-early-minimum)
in the Mathlib project.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {x s n y v t C : Nat}

theorem at_profile_of_bounds (l : s≤n) (e : walk s x=y)
    (b : ∀ v t, t≤n → walk t v=y → 3^oddCount t v*2^s≤3^oddCount s x*2^t) :
    AtProfile n y x s := by
  refine ⟨l,e,Nat.le_antisymm ?_ ?_⟩
  · rw [← e,Nat.mul_comm,Nat.mul_comm (2^s)]
    exact profile_dom l
  obtain ⟨v,t,u,f,g⟩ := profile_attained n y
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  calc
    _ = 2^s*(2^t*profile n y) := by ac_rfl
    _ = 2^n*(3^oddCount t v*2^s) := by rw [← g];ac_rfl
    _ ≤ 2^n*(3^oddCount s x*2^t) := Nat.mul_le_mul_left _ (b v t u f)
    _ = _ := by ac_rfl

theorem late_divisor {h a : Nat} (l : s<t) (b : 3^h*2^t<3^a*2^s) :
    3^h*2^t < (2^(t-s)+1)*(3^a*2^s-3^h*2^t) := by
  have m : h<a := by
    apply Nat.lt_of_not_ge
    intro q
    exact Nat.not_lt_of_ge (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) q)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l))) b
  have d : 3^h*2^s ∣ 3^a*2^s-3^h*2^t := Nat.dvd_sub
    (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.le_of_lt m)) (Nat.dvd_refl _))
    (Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.pow_dvd_pow _ (Nat.le_of_lt l)))
  have u := Nat.le_of_dvd (Nat.sub_pos_of_lt b) d
  calc
    _ = 2^(t-s)*(3^h*2^s) := by
      rw [Nat.mul_left_comm,← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt l)]
    _ ≤ _ := Nat.mul_le_mul_left (2^(t-s)) u
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.sub_pos_of_lt b)

theorem later_power (b : 2^n≤x) (l : s≤t) (u : t≤n) :
    (2^(t-s)+1)*s≤3*x := by
  have := Nat.two_pow_pos (t-s)
  calc
    _ ≤ (3*2^(t-s))*2^s := Nat.mul_le_mul (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 3*2^t := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel l]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_right (by decide) u) b)

theorem late_gap {h a : Nat} (c : CoversGaps n C) (l : s<t) (u : t≤n)
    (k : a≤t) (b : 3^h*2^t<3^a*2^s) :
    3^h*2^t<C*(3^a*2^s-3^h*2^t) := by
  have m : h<a := by
    apply Nat.lt_of_not_ge
    intro q
    exact Nat.not_lt_of_ge (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) q)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l))) b
  have j : 3^h*2^t=3^h*2^s*2^(t-s) := by
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt l)]
  have i : 3^a*2^s=3^h*2^s*3^(a-h) := by
    rw [Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt m)]
  rw [j,i] at b ⊢
  have p := c.2 (t-s) (a-h) (by omega) (by omega) (by omega) (by omega)
    (Nat.lt_of_mul_lt_mul_left b)
  rw [← Nat.mul_sub,Nat.mul_left_comm C]
  exact Nat.lt_of_lt_of_le b (Nat.mul_le_mul_left _ p)

theorem visit_max (h : LeastBy n y x) (l : s≤n) (e : walk s x=y)
    (p : ¬Loss x s) (px : 0<x) (q : 2^n≤x ∨ (CoversGaps n C ∧ C*n≤3*x)) :
    AtProfile n y x s := by
  apply at_profile_of_bounds l e
  intro v t u f
  apply Nat.le_of_not_gt
  intro z
  have j := f.trans e.symm
  rcases Nat.lt_or_ge s t with b|b
  case inr => exact p ((loss_iff_deadline ..).mpr ⟨v,t,b,j,Or.inl z⟩)
  have a := no_small_defeat (fun i k => no_loss_prefix p (Nat.le_of_lt k)) j (h.2 v t u f)
  have d := WordGrowth.split_count s x
  by_cases r : 0<s
  · have m := Nat.le_trans a (Nat.mul_le_mul_left _ (show 3*x+oddCount s x≤3*x+s by omega))
    rcases q with g|⟨g,w⟩
    · exact Nat.not_lt_of_ge (later_power g (Nat.le_of_lt b) u)
        (defeats_need_room (late_divisor b z) m r)
    have k := WordGrowth.split_count t v
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left C l) w)
      (defeats_need_room (late_gap g b u (by omega) z) m r)
  rw [show oddCount s x=0 by omega,Nat.add_zero] at a
  rw [show oddCount s x=0 by omega] at z
  exact Nat.not_lt_of_ge a (Nat.mul_lt_mul_of_pos_right z (by omega))

theorem LeastBy.at_visit (h : LeastBy n y x) (l : s≤n) (e : walk s x=y) :
    LeastBy s (walk s x) x :=
  ⟨⟨s,Nat.le_refl _,rfl⟩,fun v t b f => h.2 v t (Nat.le_trans b l) (f.trans e)⟩

theorem visit_with_gaps {M : Nat} (g : LastSource.GapThrough n C) (c : CoversGaps n M)
    (bg : C*n≤3*x) (bc : M*n≤3*x) (px : 0<x)
    (h : LeastBy n y x) (l : s≤n) (e : walk s x=y) : AtProfile n y x s := by
  have a := least_wins (C:=C) (fun t b p u => g t b p (by omega))
    (Nat.le_trans (Nat.mul_le_mul_left _ l) bg) (h.at_visit l e)
  exact visit_max h l e a px (Or.inr ⟨c,bc⟩)

/-!
## All maximizing visits agree on time

Equality of multipliers implies the same number of
steps and the same number of odd inputs. This is
exactly `Multiplier.tie_counts`. Once all visits
from the least start maximize the multiplier, we get
a unique date for that start and target by this deadline.

This does not give the first date among *more* rows.
A larger start might arrive earlier with a smaller
multiplier. We will keep the number of rows in every
statement.
-/

theorem unique_profile_time {w : Nat} (a : AtProfile n y x s)
    (b : AtProfile n y w t) : s=t := by
  have u : 3^oddCount t w*2^s=3^oddCount s x*2^t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n)
    rw [← Nat.mul_assoc,b.2.2,← Nat.mul_assoc,a.2.2]
    ac_rfl
  rcases Nat.le_total s t with f|f
  · exact (tie_counts f u).1
  exact (tie_counts f u.symm).1.symm

theorem first_from_profile (h : LeastBy n y x)
    (g : ∀ s≤n, walk s x=y → AtProfile n y x s) (l : s≤n) (e : walk s x=y) :
    OwnRow x s := by
  refine ⟨Nat.lt_succ_self _,?_⟩
  intro t r v b f
  have k := h.2 v t (Nat.le_trans r l) (f.trans e)
  have z : v=x := by omega
  subst v
  exact ⟨unique_profile_time (g _ (Nat.le_trans r l) (f.trans e)) (g _ l e),k⟩

end Collatz.Multiplier
