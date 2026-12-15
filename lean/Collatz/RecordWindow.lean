import Collatz.RecordRivals

/-!
# What if a rival came back inside?

Take any entry at least $y$ by $t$. Restart the row
at its last visit below $N$, as in
[Chapter 43](Chapter43.html). This gives the same
height in at most as much time. The restarted visit
satisfies the hypotheses of the linear bound. The
earlier inequalities exclude everything except a tie
at exactly $t$ with $b$ falls (`Multiplier.surviving_visit`).
For the equal count we use the sharper half-unit
bound (`Multiplier.outside_credit`) when the rival
starts far enough below $D$.

A restart would have given an earlier date. Therefore
the original path already stayed outside. Every visit
at least $y$ has exactly our height, date and fall
count (`Multiplier.visit_key`).

Now suppose $x<N$ attains $y$ with $b>0$ falls at
$t$. For $D\le N$, $2(N+b)\le3D$ and $8(N+b-1)\le9D$,
the comparisons are **equivalent** to a strict record
in the large table missed by the inverse estimate at
the smaller cutoff (`Multiplier.test_rivals`).
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {D N x v t i a b y z k L : Nat}

theorem surviving_visit (l : 2^k≤N) (h : N<2^(k+1)) (nd : D≤N)
    (d : 2*(N+b)≤3*D)
    (m : 8*(N+(b-1))≤9*D) (w : clearRivals D N k t b y) (e : v<N)
    (u : i≤t) (p : StaysOut N i v) (a : y≤walk i v) :
    i=t ∧ falls i v=b ∧ walk i v=y := by
  obtain ⟨_,q,f,g,r⟩ := w
  have s : k+2≤i := by
    apply Nat.le_of_not_gt
    intro c
    have z := (first_incomplete l h).2 _ (all_seen.mpr ⟨v,i,e,by omega,rfl⟩)
    rw [(first_incomplete l h).1] at z
    have := Nat.pow_pos (n:=k) (by decide : 0<3)
    change walk i v≤3^k-1 at z
    omega
  have c : b≤falls i v := by
    apply Nat.le_of_not_gt
    intro j
    by_cases cut : i+3*(b-falls i v)≤t
    · exact Nat.not_lt_of_ge a (f.excludes (few_lag p e rfl j nd m cut))
    obtain ⟨y1,y2⟩ := edge_source p e (by omega)
    exact Nat.not_lt_of_ge a (g v e y1 y2 i s u j (by omega))
  have eq : i=t := Nat.le_antisymm u (Nat.le_of_not_gt (fun z =>
    Nat.not_lt_of_ge a (f.excludes (more_lag p e c nd d z))))
  subst i
  have lift : floorTest D t b (walk t v) := Nat.le_trans f (Nat.mul_le_mul_left _ a)
  have eq : falls t v=b := Nat.le_antisymm (Nat.le_of_not_gt (fun z =>
    Nat.not_lt_of_ge a (f.excludes (lower_rate p e z (by omega) (by omega))))) c
  obtain ⟨y1,y2⟩ := edge_source p e (by omega)
  exact ⟨rfl,eq,Nat.le_antisymm (r v e y1 y2 (floor_edge p nd eq lift) eq) a⟩

theorem visit_key (l : 2^k≤N) (h : N<2^(k+1)) (nd : D≤N)
    (d : 2*(N+b)≤3*D)
    (m : 8*(N+(b-1))≤9*D) (w : clearRivals D N k t b y)
    (e : v<N) (u : i≤t) (a : y≤walk i v) :
    i=t ∧ falls i v=b ∧ walk i v=y := by
  obtain ⟨x,j,q,s,g,p,c⟩ := last_exit e i
  obtain ⟨j1,_,j3⟩ := surviving_visit l h nd d m w q (by omega) p (g.symm ▸ a)
  have z : i=t := by omega
  subst i
  have r : UnseenBefore N t (walk t v) := by
    intro a ha u hu b
    obtain ⟨x',j',q',s',g',p',_⟩ := last_exit hu a
    have nz : y≤walk j' x' := by rwa [g',b]
    have := (surviving_visit l h nd d m w q' (by omega) p' nz).1
    omega
  exact surviving_visit l h nd d m w e (Nat.le_refl _) r.stays a

theorem clear_missed (l : 2^k≤N) (h : N<2^(k+1)) (nd : D≤N)
    (d : 2*(N+b)≤3*D)
    (m : 8*(N+(b-1))≤9*D) (w : clearRivals D N k t b y) (e : x<N) (z : walk t x=y) :
    TableRecord N t y ∧ ¬Predicted D t y := by
  have r := fun {v i : Nat} (p : v<N) (s : i≤t) (a : y≤walk i v) =>
    visit_key l h nd d m w p s a
  refine ⟨⟨all_seen.mpr ⟨x,t,e,Nat.le_refl _,z⟩,?_,?_⟩,?_⟩
  · intro z g
    obtain ⟨v,i,p,s,rfl⟩ := all_seen.mp g
    exact Nat.le_of_not_gt (fun c => Nat.ne_of_gt c (r p s (Nat.le_of_lt c)).2.2)
  · intro j f z g
    obtain ⟨v,i,p,s,rfl⟩ := all_seen.mp g
    apply Nat.lt_of_not_ge
    intro a
    have := (r p (by omega) a).1
    omega
  intro u
  obtain ⟨v,i,p,s,g,a⟩ := prediction_iff.mp u
  obtain ⟨rfl,c,_⟩ := r (Nat.lt_of_lt_of_le p nd) s (Nat.le_of_eq g.symm)
  have := split_count i v
  rw [show oddCount i v=i-b by omega,Nat.mul_comm D] at a
  exact Nat.not_lt_of_ge w.2.2.1 a

theorem test_rivals (l : 2^k≤N) (h : N<2^(k+1)) (nd : D≤N)
    (d : 2*(N+b)≤3*D)
    (m : 8*(N+(b-1))≤9*D) (e : x<N) (c : falls t x=b) (pos : 0<b) :
    TableRecord N t (walk t x) ∧ ¬Predicted D t (walk t x) ↔
    clearRivals D N k t b (walk t x) :=
  ⟨fun ⟨p,u⟩ => missed_clear l h e c pos nd d p u,
    fun w => clear_missed l h nd d m w e rfl⟩

end Collatz.Multiplier
