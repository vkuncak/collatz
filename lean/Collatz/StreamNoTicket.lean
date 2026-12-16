import Collatz.StreamIssue

/-!
# Can the arithmetic test miss a real meeting?

If a visitor to $T^d(x+P)$ has too many rises, trimming
it proves a loss there, hence also at $x$ by periodicity.
Otherwise translate it back, to a start $v$ at the base.

Suppose $x$ has not lost. Its multiplier is maximal by
time $d+c$ and therefore $x\le v+s/3$ by the
[inverse estimate](Chapter25.html). The visitor cannot
have a smaller increment than $P$. If it has a larger
one, its disadvantage exceeds $s/3$. If the increments
agree, $v$ was already at least $x$ by the tie rule.
In either case this visitor cannot be smaller at $x+P$.
-/

namespace Collatz.Credit

open Multiplier

variable {s d c v x r : Nat}

theorem on_top (p : ¬byTime d c x) : AtProfile (d+c) (walk d x) x d := by
  apply at_profile_of_bounds (Nat.le_add_right ..) rfl
  exact fun v s l e => Nat.le_of_not_gt fun g => p ⟨v,s,l,e,Or.inl g⟩

theorem lower_cost (p : ¬byTime d c x) (l : s≤d+c) (e : walk s v=walk d x) :
    x≤v+s/3 := Nat.le_trans (on_top p).le_start (estimate_le l e)

theorem no_first (gap : PowerGap.Separation) (l : Matched c r)
    (p : ¬byTime d c x) : ¬Meeting d c (x+stride d r) := by
  rintro ⟨v,s,_,low,b,e⟩
  have a : oddCount s v≤oddCount d (x+stride d r)+r := by
    apply Nat.le_of_not_gt
    intro g
    exact p ((period l ..).mp ((time_cap l ..).mpr (trim_price l b g e)))
  obtain ⟨i,j⟩ := move_target x d r
  rw [j] at a
  rw [i] at e
  obtain ⟨u,k,m,q⟩ := rival_down a e
  rw [← q] at k a
  change v=u+shift d r x s u at k
  have f : ¬(shift d r x s u<stride d r ∨ shift d r x s u=stride d r ∧ u<x) :=
    fun h => p ⟨u,s,b,m,(increment_order a).mpr h⟩
  have g : stride d r<shift d r x s u := by omega
  have z := margin gap g
  change s<3*(shift d r x s u-stride d r) at z
  have := lower_cost p b m
  omega

theorem exact_meeting (gap : PowerGap.Separation) (l : Matched c r) (d x : Nat) {u : Nat}
    (big : 0<u) : Meeting d c (x+stride d r*u) ↔ byTime d c x := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro p
    cases u with
    | zero => omega
    | succ u =>
      rw [Nat.mul_succ,← Nat.add_assoc] at a
      exact no_first gap l (fun q => p ((copies l ..).mp q)) a
  intro h
  obtain ⟨s,v,t⟩ := issue gap l h
  exact t.meet big

theorem compile (gap : PowerGap.Separation) (l : Matched c r) (d x : Nat) :
    (∃ s v, Ticket d c r x s v) ↔ ∃ u, 0<u ∧ Meeting d c (x+stride d r*u) := by
  constructor
  · rintro ⟨_,_,t⟩
    exact ⟨1,by decide,t.meet (by decide)⟩
  rintro ⟨u,b,e⟩
  exact issue gap l ((exact_meeting gap l d x b).mp e)

theorem uniform (gap : PowerGap.Separation) (l : Matched c r) (d x : Nat) :
    (∃ s v, Ticket d c r x s v) ↔ ∀ u, 0<u → Meeting d c (x+stride d r*u) := by
  constructor
  · rintro ⟨_,_,t⟩ u b
    exact t.meet b
  intro h
  exact (compile gap l ..).mpr ⟨1,by decide,h 1 (by decide)⟩

end Collatz.Credit
