import Collatz.CloseLead

/-!
# When the two contests give opposite answers

For a single row $z$, ask that every visit be both
first among starts at most $z$ and a multiplier winner
at its date (`Multiplier.JointWinner`). The competitors
in the second test may start anywhere. The [agreement
theorem](results.html#r-agree-clocks) through 1,024
steps does not imply agreement at every time.

Consider instead the distinct pair from
[Chapter 34](results.html#r-relative-pair). The row
$z$ passes the first test forever and loses the second
one at some date $i$. The larger start $v$ wins the
second test forever. At their meeting it must also
arrive earlier. The difference in arrival times stays
the same at every common height, since an escaping
path cannot repeat. We call this situation a reversal
(`Multiplier.Reversal`). We make no assumption about
whether $v$ is always first among starts at most $v$.
-/

namespace Collatz.Multiplier

open FirstRows LastSource

variable {x m z v i s k d L C : Nat}

def JointWinner (z : Nat) := (∀ i, OwnRow z i) ∧ AlwaysWins z

structure Reversal (x z v L : Nat) : Prop where
  meet : Meet T x z
  order : z<v
  first : ∀ i, OwnRow z i
  wins : AlwaysWins v
  date : ∃ i s, L<i-s ∧ Loss z i ∧ Preferred i (walk i z) v ∧ AtProfile i (walk i z) v s

theorem Reversal.common (r : Reversal x z v L) : Meet T x v := by
  obtain ⟨i,s,_,_,_,a⟩ := r.date
  exact r.meet.trans ⟨i,s,a.2.1.symm⟩

theorem Reversal.fixed (r : Reversal x z v L) (esc : Escapes T x)
    (e : walk s v=walk i z) : L<i-s := by
  obtain ⟨j,t,b,_,_,a⟩ := r.date
  have h := r.meet.symm.escapes esc
  have g := equal_dates h (m:=i+t) (n:=j+s) (by
    rw [orbit_add,orbit_add T j]
    change orbit T t (walk i z)=orbit T s (walk j z)
    rw [← e,← a.2.1]
    exact orbit_comm ..)
  omega

theorem WindowPair.own (h : WindowPair x m z v) (i : Nat) : OwnRow z i := by
  refine ⟨Nat.lt_succ_self _,fun t l u b e => ?_⟩
  have := (h.first i).1
  exact (h.first i).2 t l u (by omega) e

theorem WindowPair.close (h : WindowPair x m z v) (p : 2^k≤m) (b : 40*d+642≤k) :
    2^(d+5)*(v-z)≤v := by
  obtain ⟨i,s,_,_,a⟩ := h.witness
  have u := Nat.le_trans p h.lower
  have f := scale_at_bits (h.own i) u b
  exact (f.near (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) u) a h.order).1

set_option exponentiation.threshold 512

theorem WindowPair.choice (h : WindowPair x m z v) (p : 2^k≤m) (b : 40*d+642≤k)
    (g : GapThrough L C) (c : C<2^(d+5)) :
    JointWinner z ∨ (z<edge m ∧ edge m≤v ∧ Reversal x z v L) := by
  obtain ⟨i,s,_,r,a⟩ := h.witness
  have l := (h.first i).1
  have u := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 501≤k)) p
  have t : highStart<edge m := by
    unfold highStart edge
    rw [show 2^501=2^499*4 by decide +kernel] at u
    omega
  rcases same_or_above t (h.first i) r a with ⟨f,_⟩|⟨w,j⟩
  · exact Or.inl ⟨h.own,f ▸ h.wins⟩
  have y := Nat.le_trans p h.lower
  have f := scale_at_bits (h.own i) y b
  refine Or.inr ⟨l,w,h.meet,by omega,h.own,h.wins,i,s,
    f.lead (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) y) a h.order j g c,?_,r,a⟩
  apply Classical.byContradiction
  intro n
  have := r.unique (winner_preferred n)
  omega

/-!
# Common future, comparable dates

Use the fixed small start $x$ as a reference. Write
`Multiplier.Leads` for a saving of exactly $a$ steps
at some common height. On an escaping component this
is an intrinsic difference in dates. Any number of
these comparisons can be read at a sufficiently late
common height by appending the same suffix.

A row that is always first among starts no larger than
itself has a strict lead over every smaller start in
the component. For a reversal the second row gains
more than $L$ additional steps. For two pairs ordered
$z_1<v_1<z_2<v_2$, the second first row $z_2$ must
even beat $v_1$ on time. The time intervals do not
overlap, though the trajectories can share long
segments (`Multiplier.before_leads`).
-/

def Leads (x v a : Nat) := ∃ i, walk i v=walk (i+a) x

variable {a b u : Nat}

theorem earlier_own (c : u<z) (f : OwnRow z i) (e : walk s u=walk i z) :
    i<s :=
  Nat.lt_of_not_ge fun h => Nat.not_le_of_gt c (f.2 s h u (by omega) e).2

theorem before_leads (c : u<z) (f : ∀ i, OwnRow z i)
    (g : Leads x u a) (h : Leads x z b) : a<b := by
  obtain ⟨i,p⟩ := g
  obtain ⟨j,q⟩ := h
  have e : walk (i+(j+b)) u=walk (j+(i+a)) z := by
    unfold walk at *
    rw [orbit_add,orbit_add T j (i+a),p,q,← orbit_add,← orbit_add,Nat.add_comm (i+a)]
  have := earlier_own c (f _) e
  omega

theorem Leads.later (g : Leads x z a) (h : Leads z v b) : Leads x v (a+b) := by
  obtain ⟨i,p⟩ := g
  obtain ⟨j,q⟩ := h
  refine ⟨j+i,?_⟩
  unfold walk at *
  rw [orbit_add T j,q,← orbit_add,Nat.add_comm (j+b),orbit_add T i,p,← orbit_add]
  rw [show i+a+(j+b)=j+i+(a+b) by omega]

theorem Leads.after (g : Leads x v a) :
    ∃ n, ∀ t, n≤t → ∃ i, i+a=t ∧ walk i v=walk t x := by
  obtain ⟨i,e⟩ := g
  refine ⟨i+a,fun t h => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨i+d,by omega,?_⟩
  unfold walk at *
  rw [orbit_add,e,← orbit_add]

theorem Reversal.leads (r : Reversal x z v L) (p : x<z) :
    ∃ a b, Leads x z a ∧ Leads x v b ∧ 0<a ∧ a+L<b := by
  obtain ⟨n,m,e⟩ := r.meet
  have l := earlier_own p (r.first _) e
  have f : Leads x z (n-m) := ⟨m,by rw [Nat.add_sub_of_le (by omega : m≤n)];exact e.symm⟩
  obtain ⟨i,s,d,_,_,a⟩ := r.date
  have g : Leads z v (i-s) := ⟨s,by rw [Nat.add_sub_of_le (by omega : s≤i)];exact a.2.1⟩
  exact ⟨_,_,f,f.later g,by omega,by omega⟩

end Collatz.Multiplier
