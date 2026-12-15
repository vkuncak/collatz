import Collatz.PeriodLink

/-!
# Chapter overview

Start with a finite table of rows $0,\ldots,N-1$.
Follow all those rows for any number of shortcut steps.
How narrow a range of rows could reproduce every visit
to a height $y\ge N$, at least as soon as we saw it?
This asks about **time of arrival**. A reproduction
can be on a different trajectory and at another time.

[Chapter 24](Chapter24.html) bounds competitors from
above. An elementary first step bounds them from
below. Use both to ask where a winner at *every*
deadline (`Multiplier.AlwaysWins`) would have to live.
We will keep the same escaping component throughout.
Rows in a component (`FirstRows.Meet`) have a common
future, possibly with different arrival times. No numerical input
from [Chapter 33](Chapter33.html) is needed.

-/

/-!
# From a first arrival to a winning path

Take the earliest visit from below $N$, breaking ties
in favor of the least row $z$ (`FirstRows.First`).
Say the time is $i$. The first step must leave the
table, since otherwise one could start again inside
it. Thus $3z+1\ge2N$.

Now use the greatest multiplier among **all** visits
by $i$, again taking the smallest start $v$ on a tie
(`Multiplier.Preferred`). It wins at its own time $s$.
If $v<N$, first arrival forces $s=i$ and $z\le v$.
If $v\ge N$ the inequality $z\le v$ is automatic.
We show below that for large $N$ only two cases
remain. Either the path is unchanged or a row beyond
the table arrives strictly earlier.
-/

namespace Collatz.Multiplier

open FirstRows

variable {m N n i z x v y s L : Nat}

theorem first_leaves (h : First T N i z) (a : 0<i) : 2*N≤3*z+1 := by
  have c : N≤T z := (h.prefix a).outside (by decide)
  unfold T at c
  split at c <;> omega

theorem first_lower (h : First T N i z) (l : s≤i)
    (e : walk s v=walk i z) : z≤v := by
  by_cases a : v<N
  · exact (h.2 s l v a e).2
  have := h.1
  omega

theorem first_bounds (h : First T N i z) (l : s≤i)
    (e : walk s v=walk i z) (b : 0<i)
    (a : 3*m≤2*N+1) : m≤v := by
  have := first_leaves h b
  have := first_lower h l e
  omega

/-!
# A finite interval for all heights and times

Take $m$ as the lower end of the interval. Choose
$N=\lfloor 3m/2\rfloor$, so that $z\ge m$. Use
[the fixed list](results.html#r-rival-range) to
bound $v$ from above. For $m\ge2^{500}$ we have
$$
             m\le z\le v,\qquad 3v\le5m.
$$
Thus every high value from the whole lower table is
also visited in time by a winning path from this one
interval (`Multiplier.window_visit`). For $m=2^k$,
every such row has exactly $k+1$ bits. There is no
time limit. The large threshold comes from the proof
for simple high paths.
-/

set_option exponentiation.threshold 512

def edge (m : Nat) := 3*m/2

def Window (m v : Nat) := m≤v ∧ 3*v≤5*m

theorem window_bounds (b : 2^500≤m) (h : First T (edge m) i z)
    (d : 0<i) (a : AtProfile i (walk i z) v s) : Window m v := by
  have lo := first_bounds h a.1 a.2.1 d (show 3*m≤2*edge m+1 by unfold edge;omega)
  have u := a.small
  have t := h.1
  unfold rowCap fixedCap highStart at u
  unfold edge at t
  unfold Window
  rw [show 2^500=2^499*2 by rw [Nat.pow_succ]] at b
  omega

theorem window_visit (b : 2^500≤m) (h : x<edge m) (d : edge m≤walk n x) :
    ∃ v s, Window m v ∧ s≤n ∧ walk s v=walk n x ∧ ¬Loss v s := by
  obtain ⟨i,z,l,f,e⟩ := first_of h T n
  change walk i z=walk n x at e
  have p : 0<i := by
    apply Classical.byContradiction
    intro w
    rw [show i=0 by omega] at e
    change z=walk n x at e
    have := f.1
    omega
  obtain ⟨v,g⟩ := preferred_exists i (walk i z)
  obtain ⟨s,a⟩ := g.1
  exact ⟨v,s,window_bounds b f p a,Nat.le_trans a.1 l,a.2.1.trans e,g.survives a⟩

/-!
# An earlier replacement must cross the edge

Assume $N>3\cdot2^{499}$. If a different row $v$
were preferred at **the same time**, then $v>z$.
To beat $z$ it must have at least one more rise,
a factor of three in the multiplier. This is impossible.
The [estimate for the first path](results.html#r-first-cost)
allows a factor of only $10/9$, even ignoring the
larger starting value.

Thus the preferred visit either is exactly the original
one or starts at $v\ge N$ and arrives **strictly earlier**
(`Multiplier.same_or_above`). The second case would
separate the tests compared in [Chapter 33](Chapter33.html).
We still do not know whether it occurs.
-/

theorem equal_date (b : highStart<N) (h : First T N i z)
    (g : Preferred i (walk i z) v) (a : AtProfile i (walk i z) v i) : v=z := by
  have l := first_lower h a.1 a.2.1
  apply Nat.le_antisymm _ l
  by_cases c : oddCount i v≤oddCount i z
  · exact g.2 z i (a.of_reverse (Nat.le_refl _) rfl
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c)))
  apply Nat.le_of_not_gt
  intro hv
  have w : 3*(3^oddCount i z*z)≤2^i*walk i z := by
    have u := Nat.pow_le_pow_right (by decide : 0<3)
      (show oddCount i z+1≤oddCount i v by omega)
    rw [Nat.pow_succ'] at u
    rw [← Nat.mul_assoc,← a.2.1]
    exact Nat.le_trans (Nat.mul_le_mul u l) (TwoSided.backward _ _)
  have f := first_arc BandRecord.arc_at_500 (highStart_cut b) h
  have p := TwoSided.backward i v
  rw [a.2.1] at p
  have t : 0<3^oddCount i v*v := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  omega

theorem same_or_above (b : highStart<N) (h : First T N i z)
    (g : Preferred i (walk i z) v) (a : AtProfile i (walk i z) v s) :
    (v=z ∧ s=i) ∨ (N≤v ∧ s<i) := by
  rcases Nat.eq_or_lt_of_le a.1 with l|l
  · subst s
    exact Or.inl ⟨equal_date b h g a,rfl⟩
  apply Or.inr
  exact ⟨Nat.le_of_not_gt fun f => (Nat.ne_of_lt l) (h.2 s a.1 v f a.2.1).1,l⟩

end Collatz.Multiplier
