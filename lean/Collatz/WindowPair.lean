import Collatz.WindowTest

/-!
# Put two permanent winners side by side

A component which escapes has a unique row $z$ that
is always first in the table below $N$ (`FirstRows.Permanent`).
It also has a row $v$ that always wins the multiplier test
against all visits within its own deadline
(`Multiplier.AlwaysWins`). These are different contests.
We can choose a pair (`Multiplier.WindowPair`) with
$$
               m\le z<N,\qquad z\le v\le5m/3.
$$
Here $N=\lfloor3m/2\rfloor$ again.

Either the two rows coincide or the second row starts
outside the table and meets the first with a strict
lead in time. On the latter alternative the two rows
are close to each other **and to the edge** of the
table. This gives more than a count of possible rows.
The trajectories have to meet.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x z m v q i s N : Nat}

structure WindowPair (x m z v : Nat) : Prop where
  meet : Meet T x z
  first : Permanent T (edge m) z
  lower : m≤z
  order : z≤v
  interval : Window m v
  wins : AlwaysWins v
  witness : ∃ i s, 0<i ∧ Preferred i (walk i z) v ∧ AtProfile i (walk i z) v s

theorem WindowPair.common (h : WindowPair x m z v) : Meet T x v := by
  obtain ⟨i,s,_,_,a⟩ := h.witness
  exact h.meet.trans ⟨i,s,a.2.1.symm⟩

theorem WindowPair.split (h : WindowPair x m z v) (b : highStart<edge m) :
    (v=z ∧ AlwaysWins z) ∨
    (edge m≤v ∧ ¬AlwaysWins z ∧ ∃ i s, s<i ∧ walk s v=walk i z) := by
  obtain ⟨i,s,_,p,a⟩ := h.witness
  rcases same_or_above b (h.first i) p a with ⟨r,_⟩|⟨r,l⟩
  · exact Or.inl ⟨r,r ▸ h.wins⟩
  refine Or.inr ⟨r,fun g => ?_,i,s,l,a.2.1⟩
  have e := p.unique (winner_preferred (g i))
  have := (h.first i).1
  omega

set_option exponentiation.threshold 512

theorem window_pair (b : 2^500≤m) (c : x<edge m) (esc : Escapes T x) :
    ∃ z v, WindowPair x m z v := by
  obtain ⟨z,h,e,_⟩ := representative c esc
  obtain ⟨B,t⟩ := large_winners (5*m+1)
  obtain ⟨n,l⟩ := h.escapes B
  have r : B<walk (n+1) z := l (n+1) (by omega)
  obtain ⟨v,g⟩ := preferred_exists (n+1) (walk (n+1) z)
  obtain ⟨s,a⟩ := g.1
  have p := Nat.succ_pos n
  have w := window_bounds b (h _) p a
  have d := w.2
  have u := first_leaves (h _) p
  unfold edge at u
  exact ⟨z,v,e,h,by omega,first_lower (h _) a.1 a.2.1,w,
    t v (by omega) s (a.2.1.symm ▸ r) (g.survives a),n+1,s,p,g,a⟩

/-!
# How close are the two starting values?

Use the first row's own deadline $i$. It is the least
source at this deadline, since any smaller source would
also be in the table. Therefore the [relative bound](results.html#r-least-relative)
applies. For any fixed $q>0$, once $m$ is sufficiently
large we have
$$
                      q(v-z)\le z .
$$
Consequently every escaping component with a row below $N$
has a permanent multiplier winner in **every** interval
$[m,(a/b)m)$ of fixed ratio $a/b>3/2$ once $m$ is large
enough (`Multiplier.in_every_interval`). The threshold
depends on $a/b$, and the same threshold works for all
the components represented in the lower table.
-/

theorem first_least_at (h : First T N i z) : LeastBy i (walk i z) z :=
  ⟨⟨i,Nat.le_refl _,rfl⟩,fun _ _ l e => first_lower h l e⟩

theorem close_pair (q : Nat) :
    ∃ L, ∀ {x m z v}, L≤m → WindowPair x m z v → q*(v-z)≤z := by
  obtain ⟨L,h⟩ := relative_approx q
  refine ⟨L,fun {x m z v} b p => ?_⟩
  obtain ⟨i,s,_,_,a⟩ := p.witness
  exact Nat.le_trans (Nat.mul_le_mul_left q (Nat.sub_le_sub_right a.le_start z))
    (h (Nat.le_trans b p.lower) (first_least_at (p.first i))).2

theorem pair_fraction {a b : Nat} (p : 0<b) (g : 3*b<2*a)
    (h : WindowPair x m z v) (u : 3*b*(v-z)≤z) : b*v<a*m := by
  have t := (h.first 0).1
  unfold edge at t
  have l := Nat.mul_le_mul_right m (show 3*b+1≤2*a from g)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at l
  have r := Nat.mul_lt_mul_of_pos_left (show 2*z<3*m by omega) p
  rw [Nat.mul_left_comm,Nat.mul_left_comm b] at r
  rw [Nat.mul_assoc,Nat.mul_sub] at u
  omega

theorem in_every_interval {a b : Nat} (p : 0<b) (g : 3*b<2*a) :
    ∃ L, ∀ {x m}, L≤m → x<edge m → Escapes T x →
      ∃ v, m≤v ∧ b*v<a*m ∧ Meet T x v ∧ AlwaysWins v := by
  obtain ⟨L,u⟩ := close_pair (3*b)
  refine ⟨max L (2^500),fun {x m} h c esc => ?_⟩
  obtain ⟨z,v,t⟩ := window_pair (by omega) c esc
  exact ⟨v,t.interval.1,pair_fraction p g t (u (by omega) t),t.common,t.wins⟩

end Collatz.Multiplier
