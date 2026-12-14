import Collatz.ReturnTrace
import Collatz.CycleMarks
import Collatz.Index
import Collatz.Loops

/-!
# What does a visit bound say about actual evaluators?

Suppose we have proved that every closed shortcut path starting
at its minimum $x\ge M$ has at least $n$ visits. What exactly
does this mean for the original program `jumps`, for `landing`
and for the index map $F$ (`indexStep`)?

The separate input `Below M` says that every positive start
strictly below $M$ reaches one. It lets us move to the minimum
on the cycle without the risk of finding a smaller value than
the proof covers. We then transfer *the same number* $n$ to
each of the three programs. A lower bound on the elapsed number
of shortcut steps alone would give no such conclusion.
-/

namespace Collatz.LapPeriod

open VisitPieces FloorRank

def Below (M : Nat) : Prop := ∀ x, 0<x → x<M → Reaches T x 1

/-- The hypothesis for one chosen minimum, with no claim about
inputs below the given threshold. -/
def AtMinimum (M n : Nat) : Prop :=
  ∀ {x P : Nat}, MinCycle x P → M≤x → n≤arrivals P x

/-- All periods are positive. The trivial states of the total
maps are excluded. A repeated traversal is allowed. -/
structure Periods (n : Nat) : Prop where
  shortcut : ∀ {x P}, NontrivialCycle x → 0<P → walk P x=x → n≤arrivals P x
  landingMap : ∀ {x i}, 1<x → 0<i → orbit landing i x=x → n≤i
  evaluator : ∀ {x i}, 0<i → jumps i x=some x → n≤i
  indices : ∀ {k i}, 0<k → 0<i → orbit indexStep i k=k → n≤i

/-!
## Moving to the minimum

Every infinite sequence of naturals has a least value in its
range. Here it suffices to find a point with no smaller value
in its future. If the starting point fails this test, repeat
from a strictly smaller one. On a closed path this covers the
entire lap. Rotation preserves the number of arrivals
(`Anchor.rotate`).
-/

theorem minimum (x : Nat) : ∃ t, ∀ i, walk t x≤walk i (walk t x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : ∀ i, x≤walk i x
    · exact ⟨0,h⟩
    obtain ⟨i,lt⟩ := Classical.not_forall.mp h
    obtain ⟨t,a⟩ := ih (walk i x) (by omega)
    exact ⟨i+t,by rw [show walk (i+t) x=walk t (walk i x) from orbit_add T _ _ _]; exact a⟩

theorem rotate {x P M n : Nat} (big : 32<M) (verified : Below M)
    (bound : AtMinimum M n) (c : NontrivialCycle x) (pos : 0<P)
    (loop : walk P x=x) : n≤arrivals P x := by
  obtain ⟨t,least⟩ := minimum x
  obtain ⟨back,_,vis,_⟩ := Anchor.rotate loop t
  have hi : M≤walk t x := by
    apply Nat.le_of_not_gt
    intro lt
    exact c.avoids_one (Reaches.trans ⟨t,rfl⟩ (verified _ (walk_pos c.1 t) lt))
  have lap : MinCycle (walk t x) P := ⟨by omega,pos,back,fun i _ => least i⟩
  rw [← vis]
  exact bound lap hi

/-!
## Reading the period in each representation

A successful optional evaluation follows the total map.
A positive loop of the index map cannot use the zero reached
on exit. Finally `landing_sample` recovers the shortcut path,
and `landing_count` shows that it saw at most one new visit
for each application of `landing`.
-/

theorem evaluated {x y i : Nat} (h : jumps i x=some y) :
    orbit landing i x=y := by
  induction i generalizing x with
  | zero => simpa [jumps,orbit] using h
  | succ i ih =>
    cases e : next? x with
    | none => simp [jumps,e] at h
    | some z =>
      rw [orbit,(next_some_iff.mp e).2.2]
      exact ih (by simpa [jumps,e] using h)

theorem transfer {M n : Nat} (big : 32<M) (verified : Below M)
    (bound : AtMinimum M n) : Periods n := by
  have core : ∀ {x P}, NontrivialCycle x → 0<P → walk P x=x → n≤arrivals P x :=
    fun c pos loop => rotate big verified bound c pos loop
  have land : ∀ {x i}, 1<x → 0<i → orbit landing i x=x → n≤i := by
    intro x i hx pos e
    have a : 0<x := by omega
    have c := (landing_periodic_iff a).mp ⟨i,pos,e⟩
    have nc : NontrivialCycle x := (c.resolve_left (by omega)).2
    rw [landing_sample] at e
    exact Nat.le_trans (core nc (Nat.lt_of_lt_of_le pos (landingTime_ge x i)) e)
      (landing_count a i)
  refine ⟨core,land,?_,?_⟩
  · intro x i pos e
    have hx : InS x := by
      cases i with
      | zero => omega
      | succ i =>
        cases g : next? x with
        | none => simp [jumps,g] at e
        | some _ => exact (next_some_iff.mp g).1
    exact land (by unfold InS at hx; omega) pos (evaluated e)
  · intro k i pk pos e
    rw [index_orbit] at e
    have h : 1<point k := by unfold point; omega
    have s := landing_stop (by omega : 0<point k) pos
    exact land h pos (by unfold Stop InS at s; unfold point at *; omega)

end Collatz.LapPeriod
