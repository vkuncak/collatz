import Collatz.Hit

/-!
# The first-return map on visits to S

A point in $S$ already passes the test. To make progress force one step,
then use `hitTime`. Write $g(x)=1+\mathrm{hitTime}(T(x))$ for the delay
and $L(x)=T^{g(x)}(x)$ for the landing. The theorem `gap_spec` rules out
an intervening stop at any strictly positive earlier time.

| Time | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Value | 47 | 71 | 107 | 161 | 242 | 121 | 182 |
| Remainder modulo 27 | 20 | 17 | 26 | 26 | 26 | 13 | 20 |

Thus $g(47)=6$ and $L(47)=182$. By contrast $L(20)=1$. For callers
interested only in moves within $S$, `next?` reports `some y` for a
return to $y$ and `none` for an exit or an input outside $S$.

The algorithm consumes no period witness. Starting one step later avoids
the vacuous time-zero return. On general inputs it also allows reaching
one. On a nontrivial cycle reaching one is impossible.
-/

namespace Collatz

/-- Time to the first positive visit to {1} ∪ S. -/
def gap (x : Nat) : Nat := hitTime (T x) + 1

/-- Take at least one shortcut step, then stop at the first 1 or the next value
congruent to 20 modulo 27. For example, 47 lands at 182. -/
def landing (x : Nat) : Nat := walk (gap x) x

theorem gap_spec {x : Nat} (hx : 0 < x) :
    0 < gap x ∧ gap x ≤ rank (T x) + 1 ∧ Stop (landing x) ∧
    ∀ t, 0 < t → t < gap x → ¬ Stop (walk t x) := by
  obtain ⟨le,hit,first⟩ := first_hit (T_pos hx)
  refine ⟨Nat.succ_pos _,Nat.succ_le_succ le,hit,?_⟩
  intro t ht lt
  cases t with
  | zero => omega
  | succ t => exact first t (Nat.lt_of_succ_lt_succ lt)

theorem gap_le {x t : Nat} (hx : 0 < x) (ht : 0 < t) (visit : InS (walk t x)) :
    gap x ≤ t := by
  by_cases h : t < gap x
  · exact False.elim ((gap_spec hx).2.2.2 t ht h (.inr visit))
  · omega

/-- A total evaluator for arbitrary natural numbers. A point outside S
is rejected. From S, none means we encountered one before another visit. -/
def next? (x : Nat) : Option Nat :=
  if InS x ∧ InS (landing x) then some (landing x) else none

theorem next_some_iff {x y : Nat} :
    next? x = some y ↔ InS x ∧ InS y ∧ landing x = y := by
  unfold next?
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨fun e => ⟨h.1,e ▸ h.2,e⟩,fun h => h.2.2⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hx,hy,rfl⟩
    exact h ⟨hx,hy⟩

theorem next_none_iff {x : Nat} (hx : InS x) : next? x = none ↔ landing x = 1 := by
  have pos : 0 < x := by unfold InS at hx; omega
  rcases (gap_spec pos).2.2.1 with e | e
  · simp [next?,e,InS]
  · have ne : landing x ≠ 1 := by unfold InS at e; omega
    simp [next?,hx,e,ne]

/-!
For a hypothetical cycle we can use a more precise type. A `CycleVisit`
packages a value with proofs that it lies in the section and on a
nontrivial cycle. `cycleStep` stays in this type. Neither computing
`landing` nor checking one return requires us to decide whether such a
cycle exists.
-/

/-- An actual visit on a nontrivial positive shortcut cycle. Existence
of an inhabitant would already give a counterexample to Collatz. -/
def CycleVisit := {x : Nat // NontrivialCycle x ∧ InS x}

/-- Enter the class from any point of a nontrivial cycle, possibly at time zero. -/
def enter (x : Nat) (h : NontrivialCycle x) : CycleVisit :=
  ⟨walk (hitTime x) x,h.forward _,nonconvergent_hits h.1 h.avoids_one⟩

theorem cycle_landing {x : Nat} (h : NontrivialCycle x) : InS (landing x) :=
  (gap_spec h.1).2.2.1.resolve_left (fun e => h.avoids_one ⟨gap x,e⟩)

/-- The desired executable self-map. All proof fields are erased. -/
def cycleStep (x : CycleVisit) : CycleVisit :=
  ⟨landing x.val,x.property.1.forward _,cycle_landing x.property.1⟩

theorem cycleStep_eval (x : CycleVisit) : next? x.val = some (cycleStep x).val :=
  next_some_iff.mpr ⟨x.property.2,(cycleStep x).property.2,rfl⟩

/-- It returns to the same cycle, at the first strictly positive visit,
within every supplied positive period. -/
theorem first_return (x : CycleVisit) {p : Nat} (hp : 0 < p) (loop : walk p x.val = x.val) :
    0 < gap x.val ∧ gap x.val ≤ p ∧
    (cycleStep x).val = walk (gap x.val) x.val ∧
    InS (cycleStep x).val ∧ Reaches T (cycleStep x).val x.val ∧
    ∀ j, 0 < j → j < gap x.val → ¬ InS (walk j x.val) := by
  have spec := gap_spec x.property.1.1
  exact ⟨spec.1, gap_le x.property.1.1 hp (by rw [loop]; exact x.property.2),
    rfl, (cycleStep x).property.2, x.property.1.2.1.back _,
    fun j hj lt mem => spec.2.2.2 j hj lt (.inr mem)⟩

/-- Apply the first-return map $i$ times to a marked point on a nontrivial cycle. -/
def returns : Nat → CycleVisit → CycleVisit
  | 0, x => x
  | i+1, x => returns i (cycleStep x)

/-- Taking first returns keeps every visit, including the final one
at the end of a period. -/
theorem all_visits (x : CycleVisit) (t : Nat) (h : InS (walk t x.val)) :
    ∃ i ≤ t, (0 < t → 0 < i) ∧ (returns i x).val = walk t x.val := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    by_cases ht : t = 0
    · subst t
      exact ⟨0,Nat.le_refl _,fun h => h,rfl⟩
    have le := gap_le x.property.1.1 (show 0 < t by omega) h
    have pos := (gap_spec x.property.1.1).1
    have eq : walk (t - gap x.val) (cycleStep x).val = walk t x.val := by
      change orbit T (t - gap x.val) (orbit T (gap x.val) x.val) = orbit T t x.val
      rw [← orbit_add, Nat.add_sub_of_le le]
    obtain ⟨i,hi,_,e⟩ := ih (t-gap x.val) (by omega) (cycleStep x) (by rw [eq]; exact h)
    exact ⟨i+1,by omega,fun _ => Nat.succ_pos _,e.trans eq⟩

/-- A period in shortcut time induces a positive period in return time. -/
theorem returns_periodic (x : CycleVisit) {p : Nat} (hp : 0 < p)
    (loop : walk p x.val = x.val) : ∃ i, 0 < i ∧ i ≤ p ∧ returns i x = x := by
  obtain ⟨i,le,pos,e⟩ := all_visits x p (by rw [loop]; exact x.property.2)
  exact ⟨i,pos hp,le,Subtype.ext (e.trans loop)⟩

end Collatz
