import Collatz.MachineRaceBase

/-!
# A test after any number of wraps

Through $t\le125742$ the least nonterminating start
must satisfy
$$
                  R_j(y)\le75235r-47468t
                 \quad\text{if }2^d y<2^{63}.
$$
Here $y=W_{64}^t(x)$, $r$ counts unwrapped odd steps,
and $d=\lfloor27767j/47468\rfloor$ as before.
For example $j=8$ works whenever $y<2^{59}$
(`Competitor.Least.eight`).

Why can the rival have more than $r$ odd inputs?
Every machine state on this path exceeds $2^{32}$.
The space requirement then keeps $j$ small. If $r<j$,
a nonnegative score for the machine forces $t$ to
be small too (`Competitor.Least.base`).
We can afford the power gap in the other direction
(`Competitor.Least.extra`). Together these comparisons
give the stated bound (`Competitor.Least.protect`).

This is a necessary condition on the **least** bad
input, not on every point of a hypothetical machine
cycle. The compiled exact check through $2^{32}$ is
used to obtain the lower bound on its path.
-/

namespace Collatz.Competitor

open Wrap WordGrowth

variable {x t v s j : Nat}

theorem Least.base (m : Least x) (time : t ≤ 125742) :
    47468*t ≤ 75235*rises t x := by
  simpa [oddCount] using m.inequality time (s:=0) (v:=orbit (step 64) t x) rfl
    (m.first t) (Nat.zero_le _)

theorem Least.extra (m : Least x) (short : t ≤ 64424) (len : s ≤ 125742)
    (e : walk s v=orbit (step 64) t x) (p : x≤v)
    (a : rises t x < oddCount s v) :
    75235*oddCount s v + 47468*t ≤ 75235*rises t x + 47468*s := by
  apply Nat.le_of_not_gt
  intro high
  let r := rises t x
  let h := oddCount s v
  let y := orbit (step 64) t x
  have d : 3^h*x ≤ 2^(s-t)*(2^t*y) := by
    have u : 3^h*x ≤ 2^s*y :=
      Nat.le_trans (Nat.mul_le_mul_left _ p) (by unfold y; rw [← e]; exact TwoSided.backward s v)
    rw [← Nat.mul_assoc,← Nat.pow_add]
    exact Nat.le_trans u (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have q : (budget-t)*3^(h-r)*(3^r*x) ≤ budget*2^(s-t)*(3^r*x) := by
    rw [Nat.mul_assoc,← Nat.mul_assoc (3^(h-r)),← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt a)]
    refine Nat.le_trans (Nat.mul_le_mul_left _ d) ?_
    rw [Nat.mul_left_comm (budget-t),Nat.mul_comm budget,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (expense m.size m.1 t (Nat.le_refl _))
  have z : 2^32<x := lower_limit m.1 0
  have b := Nat.le_of_mul_le_mul_right q (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
  have f := Nat.le_trans (Nat.mul_le_mul_right (3^(h-r))
    (show budget-64424 ≤ budget-t by omega)) b
  have w : 200000*2^(s-t) ≤ 199999*3^(h-r) := by
    by_cases l : t<s
    · rcases DropScan.local_pair (h:=oddCount s v-rises t x) (t:=s-t) (by omega) (by omega)
        with g|g
      · exact g.2
      omega
    have o : 3 ≤ 3^(h-r) :=
      Nat.pow_le_pow_right (by decide : 0<3) (by unfold r h;omega : 1≤h-r)
    rw [show s-t=0 by omega,Nat.pow_zero]
    omega
  have u := Nat.two_pow_pos (s-t)
  unfold budget at f
  omega

theorem Least.protect (m : Least x) (time : t ≤ 125742)
    (fit : room j (orbit (step 64) t x)) :
    reward j (orbit (step 64) t x) + 47468*t ≤ 75235*rises t x := by
  obtain ⟨v,s,e,u,w,d⟩ := reward_path j (orbit (step 64) t x)
  have p := m.minimal (agrees e d fit)
  rcases Nat.lt_or_ge (rises t x) (oddCount s v) with b|b
  · have z := lower_limit m.1 t
    have q := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt z)) fit
    rw [← Nat.pow_add] at q
    have n := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp q
    have k := m.base time
    have := m.extra (by omega) (by omega) e p b
    omega
  have := m.inequality time e p b
  omega

theorem Least.eight (m : Least x) (time : t ≤ 125742)
    (fit : orbit (step 64) t x < 2^59) :
    reward 8 (orbit (step 64) t x) + 47468*t ≤ 75235*rises t x :=
  m.protect time (by unfold room;omega)

end Collatz.Competitor
