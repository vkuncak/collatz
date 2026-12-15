import Collatz.MovingRow
import Collatz.SharedDates
import Collatz.WorstRow
import Collatz.FixedRivals

/-!
# Chapter overview

An estimate may be off by many starting rows if we can
choose a different target at every deadline. The [worst
error](Chapter29.html) (`Multiplier.worstError`) asks
how large this number can be. Now fix $x$ once. At each
date $n$ estimate the least source for $y_n=T^n(x)$
by date $n$, as in [Chapter 36](Chapter36.html).

We will prove that the errors (`Multiplier.errorAt`)
eventually repeat for **every** starting value. There
are two cases. If the orbit itself repeats, we can work
with a finite set of target heights. If $x$ escapes we
must instead work with a finite set of possible starts.
On escape the error even becomes a positive constant.
This does not presuppose which orbits actually exist.
-/

/-!
# Which starts can still compete?

Every maximizing visit (`Multiplier.AtProfile`)
has a source no larger than the rounded estimate.
[Chapter 29](results.html#r-worst-row) bounds this
estimate on the path from $x$ by a constant $K(x)$
(`Multiplier.fixedCap`) at **every** deadline.

A source $v$ is eligible at date $n$ if it reaches
$y_n$ within $n$ steps (`Multiplier.ByDate`). It
can then follow the same steps as $x$, so it stays
eligible. Among the finitely many sources up to $K(x)$
that ever become eligible, take the last date of first
eligibility. We call this or any later date ready
(`Multiplier.Ready`). We have no way to tell by that
date that all the eventual arrivals are present.
The least source has already settled by then.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x v n s t d : Nat}

def ByDate (x v n : Nat) := ∃ s, s≤n ∧ walk s v=walk n x

def Ready (x n : Nat) :=
  ∀ v, v≤fixedCap x → (∃ i, ByDate x v i) → ByDate x v n

theorem extend_visit (e : walk s v=walk n x) (d : Nat) :
    walk (s+d) v=walk (n+d) x := by
  unfold walk at *
  rw [orbit_add,orbit_add,e]

theorem ByDate.later (h : ByDate x v n) (l : n≤t) : ByDate x v t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨s,b,e⟩ := h
  exact ⟨s+d,by omega,extend_visit e d⟩

theorem Ready.later (h : Ready x n) (l : n≤t) : Ready x t :=
  fun v b w => (h v b w).later l

theorem ready_exists (x : Nat) : ∃ N, Ready x N := by
  let P := fun (v : Fin (fixedCap x+1)) n => (∃ i, ByDate x v.val i) → ByDate x v.val n
  have h (v) : ∃ N, ∀ n, N≤n → P v n := by
    by_cases g : ∃ i, ByDate x v.val i
    · obtain ⟨i,b⟩ := g
      exact ⟨i,fun _ l _ => b.later l⟩
    exact ⟨0,fun _ _ z => (g z).elim⟩
  obtain ⟨N,u⟩ := common_date P h
  exact ⟨N,fun v b => u N (Nat.le_refl _) ⟨v,by omega⟩⟩

theorem Ready.row (h : Ready x n) (d : Nat) : rowAt x (n+d)=rowAt x n := by
  apply Nat.le_antisymm (row_later x (by omega))
  obtain ⟨s,l,e⟩ := (least_spec (n+d) (walk (n+d) x)).1
  have b : rowAt x (n+d)≤fixedCap x := Nat.le_trans
    ((input_bounds (n+d) (walk (n+d) x)).1) (cap_prediction (Nat.le_refl _) rfl)
  obtain ⟨t,m,u⟩ := h _ b ⟨_,s,l,e⟩
  exact input_le m u

/-!
# On escape all the winners extend together

If the trajectory escapes (`Escapes`), it never repeats
a height. Nor can any trajectory meeting it repeat a
height. Thus if $v$ arrives at $y_n$ at time $s$, it
can only reach $y_{n+d}$ at time $s+d$.

At a ready date every later maximizer has already
arrived. Every current maximizer can extend along the
same suffix. The common multiplier on this suffix
preserves all comparisons. In the integer profile
(`FirstRows.profile`), which has already cleared the
denominator $2^n$, the ratio is just $3^h$ for the
$h$ rises in the suffix.
-/

theorem Ready.pull (h : Ready x n) (e : Escapes T x)
    (p : AtProfile (n+d) (walk (n+d) x) v t) :
    ∃ s, s≤n ∧ walk s v=walk n x ∧ t=s+d := by
  have a := p.small
  unfold rowCap at a
  obtain ⟨s,l,u⟩ := h v (by omega) ⟨n+d,t,p.1,p.2.1⟩
  exact ⟨s,l,u,fixed_offset e u p.2.1⟩

theorem profile_suffix (x n d : Nat) :
    profile n (walk n x)*3^oddCount d (walk n x) ≤ profile (n+d) (walk (n+d) x) := by
  obtain ⟨v,s,l,u,a⟩ := profile_attained n (walk n x)
  have g := profile_dom (x:=v) (show s+d≤n+d by omega)
  rw [extend_visit u d,oddCount_add,u,Nat.pow_add,Nat.pow_add,Nat.pow_add] at g
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (s+d))
  rw [Nat.pow_add]
  calc
    _ = (2^s*profile n (walk n x))*3^oddCount d (walk n x)*2^d := by ac_rfl
    _ = 3^oddCount s v*3^oddCount d (walk n x)*(2^n*2^d) := by rw [← a];ac_rfl
    _ ≤ _ := Nat.le_trans g (Nat.le_of_eq (Nat.mul_comm ..))

theorem Ready.score (h : Ready x n) (e : Escapes T x) (d : Nat) :
    profile (n+d) (walk (n+d) x)=profile n (walk n x)*3^oddCount d (walk n x) := by
  apply Nat.le_antisymm _ (profile_suffix ..)
  obtain ⟨v,t,p⟩ := profile_attained (n+d) (walk (n+d) x)
  obtain ⟨s,l,u,rfl⟩ := h.pull e p
  have g := profile_dom (x:=v) l
  rw [u,Nat.mul_comm (3^_),Nat.mul_comm (profile ..)] at g
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
  rw [← carry_equation (d:=d) u p.2.2,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ g

theorem Ready.carry (h : Ready x n) (e : Escapes T x)
    (p : AtProfile n (walk n x) v s) (d : Nat) :
    AtProfile (n+d) (walk (n+d) x) v (s+d) := by
  refine ⟨Nat.add_le_add_right p.1 d,extend_visit p.2.1 d,?_⟩
  rw [h.score e d,oddCount_add,p.2.1,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  calc
    _ = (2^n*3^oddCount s v)*2^d*3^oddCount d (walk n x) := by ac_rfl
    _ = _ := by rw [p.2.2];ac_rfl

theorem Ready.winners (h : Ready x n) (e : Escapes T x) (v t d : Nat) :
    AtProfile (n+d) (walk (n+d) x) v t ↔
      ∃ s, AtProfile n (walk n x) v s ∧ t=s+d := by
  constructor
  · intro p
    obtain ⟨s,l,u,rfl⟩ := h.pull e p
    have g := carry_equation (d:=d) u p.2.2
    rw [h.score e d,← Nat.mul_assoc (2^s)] at g
    exact ⟨s,⟨l,u,Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) g⟩,rfl⟩
  rintro ⟨s,q,rfl⟩
  exact h.carry e q d

theorem Ready.preferred (h : Ready x n) (e : Escapes T x)
    (q : Preferred n (walk n x) v) (d : Nat) :
    Preferred (n+d) (walk (n+d) x) v := by
  obtain ⟨s,p⟩ := q.1
  refine ⟨⟨s+d,h.carry e p d⟩,fun w t a => ?_⟩
  obtain ⟨i,g,_⟩ := (h.winners e w t d).mp a
  exact q.2 w i g

/-!
# The winning source becomes a permanent winner

Breaking ties by the smallest starting value
(`Multiplier.Preferred`) now selects a single source
$v$ for all later dates. If its visit at the ready
date takes $s$ steps, we obtain a maximizing visit
from $v$ for every length $s+d$. So $v$ never loses
a comparison at **any** length on its own path
(`Multiplier.AlwaysWins`). A loss at a shorter length
would persist. The time saved, $n-s$, stays fixed.
-/

theorem Ready.permanent (h : Ready x n) (e : Escapes T x)
    (q : Preferred n (walk n x) v) : AlwaysWins v := by
  obtain ⟨s,p⟩ := q.1
  intro t loss
  exact (h.preferred e q t).survives (h.carry e p t) (loss.later_date (by omega))

theorem fixed_winner (e : Escapes T x) :
    ∃ n v s, Ready x n ∧ AlwaysWins v ∧ s≤n ∧ walk s v=walk n x ∧
      ∀ d, Preferred (n+d) (walk (n+d) x) v ∧ AtProfile (n+d) (walk (n+d) x) v (s+d) := by
  obtain ⟨n,h⟩ := ready_exists x
  obtain ⟨v,q⟩ := preferred_exists n (walk n x)
  obtain ⟨s,p⟩ := q.1
  exact ⟨n,v,s,h,h.permanent e q,p.1,p.2.1,fun d => ⟨h.preferred e q d,h.carry e p d⟩⟩

end Collatz.Multiplier
