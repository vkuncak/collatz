import Collatz.FloorRank

/-!
# Chapter overview

Two questions meet here. How many times would a hypothetical
cycle have to pass a difficult state? How many visits are
needed for a positive trajectory to climb unusually high?
Both require us to say **what** we count and **when**.

**Sections 1–8.** Start with a cycle at its minimum
(`FloorRank.MinCycle`). A mark can signal a failure to find a
smaller value in the allotted time (`FloorRank.Hard`). We count
occurrences, so going round the same cycle twice counts each
mark twice. The cycle is an assumption in these arguments.

**Sections 9–28.** Return to $S=27\mathbb N+20$ (`InS`).
Now count visits after the start, including the endpoint
(`VisitPieces.arrivals`). A single landing (`landing`) may take
many shortcut steps. We ask how high it can go, and how the
digits of the starting number and the arrangement of falls
limit a succession of climbs.

**From Section 29.** Construct many paths that climb high, then
ask which other starts could reach the same endpoint. Two
rises before each fall (`Spread.Spaced`) give a useful family
for testing this question. Prescribing shortcut time, the
number of rises, the balance (`Record.excess`), or the number
of visits gives different answers. We finish by asking when
a competing path can start in $S$ too.
-/

/-!
# Mark counts and missed rank decreases on cycles

## What a failed rank decrease would mean on a cycle

Assume a cycle above 32. Start at its smallest value $x$, and let $p>0$ be a
period, possibly covering several laps (`FloorRank.MinCycle`). If the deadline
$D$ is nondecreasing and $D(x)\ge p-1$, every value other than $x$ can see a
smaller one by its deadline. Only $x$ is hard (`FloorRank.MinCycle.hard_iff`).
If $D$ also dominates the binary logarithm, the rank misses a decrease on a
marked jump exactly at a visit to $x$ (`FloorRank.MinCycle.miss_iff`).

Counts refer to visits, so the minimum may occur more than once. If $h$ is the
number of odd inputs and $v$ the number of marks during the period, then
$5p<8h$ and $5h\le3p+2v$. In particular $p+5\le16v$
(`FloorRank.MinCycle.counts`). These are necessary conditions on a
hypothetical cycle.
-/

namespace Collatz.FloorRank

open Excursion TupleBound

/-- A positive lap of length $p$ from $x>32$, with $x$ a minimum. The lap need not
have least period. -/
structure MinCycle (x p : Nat) : Prop where
  big : 32 < x
  pos : 0 < p
  loop : walk p x = x
  least : ∀ i, i < p → x ≤ walk i x

namespace MinCycle

variable {x p : Nat} {D : Nat → Nat}

private theorem representative (c : MinCycle x p) (i : Nat) :
    ∃ j < p, walk i x = walk j x := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases lt : i < p
    · exact ⟨i,lt,rfl⟩
    have pos := c.pos
    obtain ⟨j,jp,eq⟩ := ih (i-p) (by omega)
    refine ⟨j,jp,?_⟩
    have e : walk (p+(i-p)) x = walk (i-p) (walk p x) := orbit_add T _ _ _
    rw [Nat.add_sub_of_le (by omega),c.loop] at e
    exact e.trans eq

theorem lower (c : MinCycle x p) (i : Nat) : x ≤ walk i x := by
  obtain ⟨j,lt,e⟩ := c.representative i
  rw [e]
  exact c.least j lt

theorem hard (c : MinCycle x p) (D : Nat → Nat) : Hard D x := by
  refine ⟨c.big,?_⟩
  rintro ⟨i,_,lt⟩
  exact Nat.not_lt_of_ge (c.lower i) lt

theorem marked (c : MinCycle x p) : Exceptional x :=
  FloorRank.marked (D := Nat.log2) (fun _ => Nat.le_refl _) (c.hard _)

theorem miss (c : MinCycle x p) (mon : Mono D) (long : Long D) :
    ¬ Lex (rank D (jump x)) (rank D x) :=
  (FloorRank.miss_iff mon long c.marked).mpr
    ⟨c.hard D,c.lower (clock D (T x) + 1)⟩

/-- Count inputs over [0,p), omitting the return at p. -/
theorem counts (c : MinCycle x p) :
    5 * p < 8 * oddCount p x ∧
    5 * oddCount p x ≤ 3 * p + 2 * visits p x ∧
    p + 5 ≤ 16 * visits p x := by
  have above (i : Nat) (lt : i < p) : 32 < walk i x :=
    Nat.lt_of_lt_of_le c.big (c.least i lt)
  have endpt : Exceptional (walk p x) := by rw [c.loop]; exact c.marked
  have low := growth_score c.pos above (Nat.le_of_eq c.loop.symm)
  have high := score_bound endpt above
  exact ⟨low,high,by omega⟩

/-- Every other value sees the minimum within its deadline. -/
theorem hard_iff (c : MinCycle x p) (mon : Mono D) (span : p-1 ≤ D x) (i : Nat) :
    Hard D (walk i x) ↔ walk i x = x := by
  refine ⟨?_,fun e => e.symm ▸ c.hard D⟩
  obtain ⟨j,lt,e⟩ := c.representative i
  rw [e]
  intro h
  have le := c.least j lt
  by_cases z : j = 0
  · subst j
    rfl
  apply Nat.le_antisymm _ le
  apply Nat.le_of_not_gt
  intro strict
  have bound := mon le
  apply h.2
  refine ⟨p-j,by omega,?_⟩
  rw [show walk (p-j) (walk j x) = walk (j+(p-j)) x from (orbit_add T _ _ _).symm,
    Nat.add_sub_of_le (Nat.le_of_lt lt),c.loop]
  exact strict

theorem miss_iff (c : MinCycle x p) (mon : Mono D) (long : Long D)
    (span : p-1 ≤ D x) (i : Nat) (ex : Exceptional (walk i x)) :
    ¬ Lex (rank D (jump (walk i x))) (rank D (walk i x)) ↔ walk i x = x := by
  constructor
  · intro h
    exact (c.hard_iff mon span i).mp ((FloorRank.miss_iff mon long ex).mp h).1
  · intro e
    rw [e]
    exact c.miss mon long

end MinCycle
end Collatz.FloorRank
