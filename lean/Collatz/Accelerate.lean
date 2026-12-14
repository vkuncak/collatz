import Collatz.Basic

/-!
# Chapter overview

Suppose we want fewer starting values to check. Erasing a
line in a diary of a trajectory leaves the trajectory itself
unchanged. Replacing that line with a different value can
change everything that comes next. Both operations occur here.

First, skip visits while a specified test holds. The test is
called a **guard**. A decreasing integer guarantees that the
skipping procedure (`Acceleration.skip`) finishes. Second, if
two starting points give the same landing, we may choose one
to represent that outgoing edge (`Deletion`). We have to prove
which convergence and cycle questions survive each change.

In particular, it suffices to check [one class of landing
indices](results.html#r-single). Compare this with [all
possible outputs after two landings](results.html#r-two-landings)
from Chapter 6. Having fewer starts to check does not mean
that their later outputs stay in a small set.

We also study a rule that changes the next value on selected
inputs (`Modification.step`). Its convergence theorem concerns
the changed rule. For an actual Collatz trajectory we must
still justify every original step (`T`). The [same selection of
starts](results.html#r-record-tree) also serves an independent
purpose in the original map, the search for records. Finally,
writing $X=x+1$ makes it easier to see exactly what remains
unchanged when we abbreviate a string of steps.
-/

/-!
# First returns past a decreasing guard

There are three different ways to simplify a walk. We can skip some
values along the same walk, choose a different source for a known
edge, or change a step of the rule itself. Each requires its own
correctness argument.

Start with skipping. A **guard** is a test for which states to skip. A
natural-number rank must drop at every guarded step (`Acceleration`). It may
rise elsewhere. The decreasing steps ensure that we eventually reach an
unguarded state.

From an unguarded state the skip operation (`Acceleration.skip`) takes zero
steps. The accelerated map (`Acceleration.step`) first advances once, then
skips. This distinction matters on a cycle. The number of unguarded inputs in
a segment (`Acceleration.count`) gives the length on the accelerated clock.
-/

namespace Collatz

/-- Data for skipping a decidable set of states along the orbit of `f`. -/
structure Acceleration (f : Nat → Nat) where
  guard : Nat → Prop
  test : DecidablePred guard
  rank : Nat → Nat
  zero : f 0 = 0
  drop : ∀ {k}, guard k → rank (f k) < rank k

namespace Acceleration

variable {f : Nat → Nat} (a : Acceleration f)

instance : DecidablePred a.guard := a.test

/-- First unguarded point, including the initial point. -/
def skip {f : Nat → Nat} (a : Acceleration f) (k : Nat) : Nat :=
  if _h : a.guard k then a.skip (f k) else k
termination_by a.rank k
decreasing_by exact a.drop _h

/-- First unguarded point at a strictly positive time. -/
def step (k : Nat) : Nat := a.skip (f k)

/-- Number of unguarded states at times `0 ≤ i < t` from `k`. -/
def count {f : Nat → Nat} (a : Acceleration f) (k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if a.guard k then a.count (f k) t else a.count (f k) t + 1

theorem skip_guard {k : Nat} (h : a.guard k) : a.skip k = a.skip (f k) := by
  rw [skip,dite_eq_left h]

theorem skip_fixed {k : Nat} (h : ¬ a.guard k) : a.skip k = k := by
  rw [skip,dite_eq_right h]

theorem not_guard_zero : ¬ a.guard 0 := by
  intro h
  have lt := a.drop h
  rw [a.zero] at lt
  exact Nat.lt_irrefl _ lt

theorem skip_zero : a.skip 0 = 0 := a.skip_fixed a.not_guard_zero

theorem step_zero : a.step 0 = 0 := by rw [step,a.zero,a.skip_zero]

theorem count_le (k t : Nat) : a.count k t ≤ t := by
  induction t generalizing k with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [count]
    have := ih (f k)
    split <;> omega

theorem count_add (k t u : Nat) :
    a.count k (t+u) = a.count k t + a.count (orbit f t k) u := by
  induction t generalizing k with
  | zero => simp [count,orbit]
  | succ t ih =>
    rw [Nat.succ_add,count,count,orbit,ih]
    split <;> omega

theorem count_mono (k : Nat) {t u : Nat} (h : t ≤ u) : a.count k t ≤ a.count k u := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [a.count_add]
  exact Nat.le_add_right _ _

/-- A block counted as zero consists entirely of guarded states. -/
theorem count_zero_iff (k t : Nat) :
    a.count k t = 0 ↔ ∀ i, i < t → a.guard (orbit f i k) := by
  induction t generalizing k with
  | zero => simp [count]
  | succ t ih =>
    rw [count]
    by_cases h : a.guard k
    · rw [ite_eq_left h,ih]
      constructor
      · rintro all (_ | i) lt
        · exact h
        · exact all i (Nat.lt_of_succ_lt_succ lt)
      · exact fun all i hi => all (i+1) (Nat.succ_lt_succ hi)
    · rw [ite_eq_right h]
      exact ⟨fun e => by omega,fun all => (h (all 0 (Nat.succ_pos _))).elim⟩

/-- Rank loss over each skipped block bounds the length of the block. -/
theorem count_zero_rank {k t : Nat} (h : a.count k t = 0) :
    a.rank (orbit f t k) + t ≤ a.rank k := by
  induction t generalizing k with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [count] at h
    rw [orbit]
    split at h
    · rename_i g
      have := a.drop g
      have := ih h
      omega
    · omega

theorem skip_spec (k : Nat) :
    ∃ i ≤ a.rank k, orbit f i k = a.skip k ∧ a.count k i = 0 ∧ ¬ a.guard (a.skip k) := by
  induction k using skip.induct a with
  | case1 k h ih =>
    obtain ⟨i,le,e,n,stop⟩ := ih
    rw [a.skip_guard h]
    exact ⟨i+1,Nat.lt_of_le_of_lt le (a.drop h),e,by rw [count,ite_eq_left h,n],stop⟩
  | case2 k h =>
    rw [a.skip_fixed h]
    exact ⟨0,Nat.zero_le _,rfl,rfl,h⟩

theorem skip_mem (k : Nat) : ¬ a.guard (a.skip k) := by
  obtain ⟨_,_,_,_,h⟩ := a.skip_spec k
  exact h

theorem skip_idem (k : Nat) : a.skip (a.skip k) = a.skip k := a.skip_fixed (a.skip_mem k)

theorem step_mem (k : Nat) : ¬ a.guard (a.step k) := a.skip_mem _

theorem step_spec (k : Nat) :
    ∃ i, 0 < i ∧ i ≤ a.rank (f k) + 1 ∧ orbit f i k = a.step k ∧
      (∀ j, 0 < j → j < i → a.guard (orbit f j k)) := by
  obtain ⟨i,le,e,n,_⟩ := a.skip_spec (f k)
  refine ⟨i+1,Nat.succ_pos _,Nat.succ_le_succ le,e,?_⟩
  rintro (_ | j) hj lt
  · omega
  · exact (a.count_zero_iff _ _).mp n j (Nat.lt_of_succ_lt_succ lt)

/-- Projecting an original orbit segment pays one accelerated step at
each unguarded source state and zero at each guarded one. -/
theorem simulate (k t : Nat) :
    orbit a.step (a.count k t) (a.skip k) = a.skip (orbit f t k) := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    rw [count,orbit]
    by_cases h : a.guard k
    · rw [ite_eq_left h,a.skip_guard h]
      exact ih _
    · rw [ite_eq_right h,a.skip_fixed h,orbit,step]
      exact ih _

/-- Every accelerated trajectory samples the original one. When the
initial state is already unguarded, the count recovers the exact clock. -/
theorem sample (k t : Nat) :
    ∃ i, t ≤ i ∧ orbit f i k = orbit a.step t k ∧ (¬ a.guard k → a.count k i = t) := by
  induction t generalizing k with
  | zero => exact ⟨0,Nat.le_refl _,rfl,fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨i,le,e,n⟩ := ih (a.step k)
    obtain ⟨j,_,eq,z,_⟩ := a.skip_spec (f k)
    refine ⟨j+1+i,by omega,?_,?_⟩
    · rw [orbit_add,orbit,eq,orbit]
      exact e
    · intro h
      rw [a.count_add,count,ite_eq_right h,z,orbit,eq]
      have := n (a.step_mem k)
      unfold step at this
      omega

theorem no_slower_to {k t y : Nat} (stop : ¬ a.guard y) (h : orbit f t k = y) :
    ∃ j ≤ t, orbit a.step j k = y := by
  cases t with
  | zero => exact ⟨0,Nat.le_refl _,h⟩
  | succ t =>
    rw [orbit] at h
    exact ⟨a.count (f k) t + 1,Nat.succ_le_succ (a.count_le _ _),
      by rw [orbit,step,a.simulate,h,a.skip_fixed stop]⟩

theorem no_slower {k t : Nat} (h : orbit f t k = 0) :
    ∃ j ≤ t, orbit a.step j k = 0 := a.no_slower_to a.not_guard_zero h

theorem reaches_iff_of_unguarded {y : Nat} (stop : ¬ a.guard y) (k : Nat) :
    Reaches a.step k y ↔ Reaches f k y := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,_,e,_⟩ := a.sample k t
    exact ⟨i,e.trans h⟩
  · rintro ⟨t,h⟩
    obtain ⟨i,_,e⟩ := a.no_slower_to stop h
    exact ⟨i,e⟩

theorem reaches_iff (k : Nat) : Reaches a.step k 0 ↔ Reaches f k 0 :=
  a.reaches_iff_of_unguarded a.not_guard_zero k

theorem skip_reaches_iff (k : Nat) : Reaches f (a.skip k) 0 ↔ Reaches f k 0 := by
  constructor
  · obtain ⟨i,_,e,_,_⟩ := a.skip_spec k
    exact fun h => Reaches.trans ⟨i,e⟩ h
  · rintro ⟨t,h⟩
    exact (a.reaches_iff _).mp ⟨a.count k t,by rw [a.simulate,h,a.skip_zero]⟩

theorem all_iff : (∀ k, ¬ a.guard k → Reaches a.step k 0) ↔ ∀ k, Reaches f k 0 := by
  constructor
  · intro h k
    exact (a.skip_reaches_iff k).mp ((a.reaches_iff _).mp (h _ (a.skip_mem k)))
  · exact fun h k _ => (a.reaches_iff k).mpr (h k)

/-- A complete period cannot be skipped, since that would strictly
decrease the rank around a cycle. -/
theorem project_period {k t : Nat} (ht : 0 < t) (h : orbit f t k = k) :
    0 < a.count k t ∧ a.count k t ≤ t ∧
      orbit a.step (a.count k t) (a.skip k) = a.skip k := by
  refine ⟨Nat.pos_of_ne_zero ?_,a.count_le k t,by rw [a.simulate,h]⟩
  intro z
  have e := a.count_zero_rank z
  rw [h] at e
  omega

theorem periodic_iff (k : Nat) :
    Periodic a.step k ↔ ¬ a.guard k ∧ Periodic f k := by
  constructor
  · rintro ⟨t,ht,e⟩
    obtain ⟨i,le,h,_⟩ := a.sample k t
    refine ⟨?_,i,Nat.lt_of_lt_of_le ht le,h.trans e⟩
    cases t with
    | zero => omega
    | succ t =>
      rw [orbit_succ] at e
      exact e ▸ a.step_mem _
  · rintro ⟨stop,t,ht,e⟩
    obtain ⟨pos,_,eq⟩ := a.project_period ht e
    rw [a.skip_fixed stop] at eq
    exact ⟨_,pos,eq⟩

theorem positive_cycle_iff :
    (∃ k, 0 < k ∧ Periodic a.step k) ↔ ∃ k, 0 < k ∧ Periodic f k := by
  constructor
  · rintro ⟨k,hk,p⟩
    exact ⟨k,hk,((a.periodic_iff k).mp p).2⟩
  · rintro ⟨k,hk,p⟩
    obtain ⟨i,_,e,_,stop⟩ := a.skip_spec k
    refine ⟨a.skip k,Nat.pos_of_ne_zero ?_,(a.periodic_iff _).mpr ⟨stop,e ▸ p.forward i⟩⟩
    intro bad
    obtain ⟨t,h⟩ := p.back i
    rw [e,bad] at h
    have fixed : orbit f t 0 = 0 := by
      clear h
      induction t with
      | zero => rfl
      | succ t ih => rw [orbit_succ,ih,a.zero]
    omega

/-- A projected period is strictly shorter exactly when a guarded state
occurs during the original period. This also holds for finite segments. -/
theorem count_lt_iff (k t : Nat) :
    a.count k t < t ↔ ∃ i, i < t ∧ a.guard (orbit f i k) := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    rw [count]
    by_cases g : a.guard k
    · rw [ite_eq_left g]
      exact iff_of_true (Nat.lt_succ_of_le (a.count_le _ _)) ⟨0,Nat.succ_pos _,g⟩
    · rw [ite_eq_right g,Nat.succ_lt_succ_iff,ih]
      constructor
      · rintro ⟨i,lt,h⟩
        exact ⟨i+1,Nat.succ_lt_succ lt,h⟩
      · rintro ⟨(_ | i),lt,h⟩
        · exact (g h).elim
        · exact ⟨i,Nat.lt_of_succ_lt_succ lt,h⟩

/-- Changing the starting point on a cycle preserves the period count. -/
theorem count_period {k t : Nat} (h : orbit f t k = k) (u : Nat) :
    a.count (orbit f u k) t = a.count k t := by
  have e := a.count_add k u t
  rw [Nat.add_comm u t,a.count_add k t u,h] at e
  omega

/-- If `t` is the least positive period, the period exhibited by
`project_period` is also least, even when the starting point is guarded. -/
theorem project_least_period {k t : Nat} (ht : 0 < t) (h : orbit f t k = k)
    (least : ∀ i, 0 < i → orbit f i k = k → t ≤ i) :
    ∀ j, 0 < j → orbit a.step j (a.skip k) = a.skip k → a.count k t ≤ j := by
  intro j hj e
  obtain ⟨i,le,loop,clock⟩ := a.sample (a.skip k) j
  obtain ⟨u,_,eq,_,stop⟩ := a.skip_spec k
  obtain ⟨r,back⟩ := Periodic.back (show Periodic f k from ⟨t,ht,h⟩) u
  rw [eq] at back
  have ret : orbit f i k = k := by
    rw [← back,orbit_comm,loop,e]
  have bound := a.count_mono (a.skip k) (least i (Nat.lt_of_lt_of_le hj le) ret)
  rw [clock stop,← eq,a.count_period h] at bound
  exact bound

end Acceleration
end Collatz
