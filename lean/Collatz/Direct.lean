import Collatz.Retained

/-!
# Direct replacements in the compressed index map

Finding the first eligible replacement by enumeration can cost many
tests. A formula for any eligible replacement suffices. At the next
application of $F$, all representatives of this edge have the same
image. The computational saving concerns finding a representative.
It does not imply smaller values along the new orbit.

A replacement can use the input and its already computed successor. The
successor of the chosen representative is fixed, even when the representative
is not the least one. In particular, direct and least-representative orbits
reach zero at precisely the same iterations.
-/

namespace Collatz.Deletion

/-- A choice of retained representative for omitted inputs that do not
decrease. The two arguments of `pick` are the input and its successor. -/
structure Direct (d : Deletion) where
  pick : Nat → Nat → Nat
  valid : ∀ {k}, d.omitted k → k ≤ indexStep k →
    ¬ d.omitted (pick k (indexStep k)) ∧ indexStep (pick k (indexStep k)) = indexStep k

/-! ## Supplying the reference search bound automatically

Only the reference algorithm uses the increasing envelope. The direct
implementation below does not evaluate it.
-/

private def envelope (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (envelope f n) (max (n+1) (f (n+1)))

private theorem envelope_spec (f : Nat → Nat) (k : Nat) :
    k ≤ envelope f k ∧ f k ≤ envelope f k := by
  cases k with
  | zero => exact ⟨Nat.zero_le _,Nat.le_refl _⟩
  | succ n =>
    rw [envelope]
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩

private theorem envelope_mono (f : Nat → Nat) {i j : Nat} (le : i ≤ j) :
    envelope f i ≤ envelope f j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [envelope]
    exact Nat.le_trans ih (Nat.le_max_left _ _)

section

variable (omitted : Nat → Prop) [DecidablePred omitted] (zero : ¬ omitted 0)
    (pick : Nat → Nat → Nat) (valid : ∀ {k}, omitted k → k ≤ indexStep k →
      ¬ omitted (pick k (indexStep k)) ∧ indexStep (pick k (indexStep k)) = indexStep k)

/-- Any explicit choice also gives a bounded-search deletion. -/
def ofPick : Deletion where
  omitted := omitted
  test := inferInstance
  bound := envelope (fun k => pick k (indexStep k))
  zero := zero
  large k := (envelope_spec _ k).1
  mono := envelope_mono _
  replace_index {k} h := by
    by_cases lt : indexStep k < k
    · exact .inl lt
    obtain ⟨kept,eq⟩ := valid h (Nat.le_of_not_lt lt)
    exact .inr ⟨pick k (indexStep k),kept,(envelope_spec (fun i => pick i (indexStep i)) k).2,eq⟩

/-- Use a prescribed valid replacement depending on the omitted index and its image. -/
def Direct.ofPick : Direct (ofPick omitted zero pick valid) := ⟨pick,valid⟩

end

section

variable (omitted : Nat → Prop) [DecidablePred omitted] (zero : ¬ omitted 0)
    (inv : Nat → Nat)
    (hit : ∀ {y}, 0 < y → ¬ omitted (inv y) ∧ indexStep (inv y) = y)

omit [DecidablePred omitted] in
include zero hit in
private theorem section_valid {k : Nat} (h : omitted k) (ge : k ≤ indexStep k) :
    ¬ omitted (inv (indexStep k)) ∧ indexStep (inv (indexStep k)) = indexStep k := by
  have hk : k ≠ 0 := fun e => zero (e ▸ h)
  exact hit (by omega)

/-- A right inverse on positive indices needs no hypothesis at zero. -/
def ofSection : Deletion :=
  ofPick omitted zero (fun _ y => inv y) (section_valid omitted zero inv hit)

/-- Use a chosen right inverse on eligible targets to obtain a direct replacement. -/
def Direct.ofSection : Direct (ofSection omitted zero inv hit) :=
  ⟨fun _ y => inv y, section_valid omitted zero inv hit⟩

end

namespace Direct

variable {d : Deletion} (c : Direct d)

/-- Retain ordinary inputs, skip descents, and otherwise apply the explicit
choice. No scan is needed, and each skipped descent strictly reduces `k`. -/
def normalize {d : Deletion} (c : Direct d) (k : Nat) : Nat :=
  if d.omitted k then
    let y := indexStep k
    if _h : y < k then normalize c y else c.pick k y
  else k
termination_by k

/-- Advance one index step, then normalize using the chosen replacements. -/
def retainedStep (k : Nat) : Nat := c.normalize (indexStep k)

theorem normalize_fixed {k : Nat} (h : ¬ d.omitted k) : c.normalize k = k := by
  rw [normalize,ite_eq_right h]

theorem normalize_decreases {k : Nat} (h : d.omitted k) (lt : indexStep k < k) :
    c.normalize k = c.normalize (indexStep k) := by
  rw [normalize,ite_eq_left h]
  exact dite_eq_left lt

theorem normalize_replace {k : Nat} (h : d.omitted k) (ge : k ≤ indexStep k) :
    c.normalize k = c.pick k (indexStep k) := by
  rw [normalize,ite_eq_left h]
  exact dite_eq_right (Nat.not_lt_of_ge ge)

theorem normalize_zero : c.normalize 0 = 0 := c.normalize_fixed d.zero

theorem retainedStep_zero : c.retainedStep 0 = 0 := by
  rw [retainedStep,index_zero,normalize_zero]

/-- Both normalizations are retained, have the same original successor,
and agree on whether they are at the absorbing state. -/
theorem normalize_spec (k : Nat) :
    ¬ d.omitted (c.normalize k) ∧ indexStep (c.normalize k) = indexStep (d.normalize k) ∧
      (c.normalize k = 0 ↔ d.normalize k = 0) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : d.omitted k
    · by_cases lt : indexStep k < k
      · rw [c.normalize_decreases h lt,d.normalize_decreases h lt]
        exact ih _ lt
      have ge := Nat.le_of_not_lt lt
      have pos : 0 < indexStep k := Nat.lt_of_lt_of_le
        (Nat.pos_of_ne_zero (fun e => d.zero (e ▸ h))) ge
      rw [c.normalize_replace h ge]
      obtain ⟨kept,eq⟩ := c.valid h ge
      have eq' := (d.normalize_replace h ge).2.2
      refine ⟨kept,eq.trans eq'.symm,?_⟩
      constructor
      · intro e
        rw [e,index_zero] at eq
        omega
      · intro e
        rw [e,index_zero] at eq'
        omega
    · rw [c.normalize_fixed h,d.normalize_fixed h]
      exact ⟨h,rfl,Iff.rfl⟩

theorem normalize_idem (k : Nat) : c.normalize (c.normalize k) = c.normalize k :=
  c.normalize_fixed (c.normalize_spec k).1

theorem retainedStep_mem (k : Nat) : ¬ d.omitted (c.retainedStep k) :=
  (c.normalize_spec _).1

/-- If all supplied choices respect the search bound, so do the final
representatives, even following a sequence of skipped descents. -/
theorem normalize_bound
    (h : ∀ {k}, d.omitted k → k ≤ indexStep k → c.pick k (indexStep k) ≤ d.bound k)
    (k : Nat) : c.normalize k ≤ d.bound k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases del : d.omitted k
    · by_cases lt : indexStep k < k
      · rw [c.normalize_decreases del lt]
        exact Nat.le_trans (ih _ lt) (d.mono (Nat.le_of_lt lt))
      · have ge := Nat.le_of_not_lt lt
        rw [c.normalize_replace del ge]
        exact h del ge
    · rw [c.normalize_fixed del]
      exact d.large k

theorem normalize_image (k : Nat) :
    ∃ i, 0 < i ∧ i ≤ k+1 ∧ indexStep (c.normalize k) = orbit indexStep i k := by
  rw [(c.normalize_spec k).2.1]
  exact d.normalize_image k

theorem orbit_image (k t : Nat) :
    indexStep (orbit c.retainedStep t k) = indexStep (orbit d.retainedStep t k) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit_succ,orbit_succ,retainedStep,Deletion.retainedStep,ih]
    exact (c.normalize_spec _).2.1

theorem orbit_zero_iff (k t : Nat) :
    orbit c.retainedStep t k = 0 ↔ orbit d.retainedStep t k = 0 := by
  cases t with
  | zero => exact Iff.rfl
  | succ t =>
    rw [orbit_succ,orbit_succ,retainedStep,Deletion.retainedStep,c.orbit_image]
    exact (c.normalize_spec _).2.2

theorem no_slower {k t : Nat} (h : orbit indexStep t k = 0) :
    ∃ j ≤ t, orbit c.retainedStep j k = 0 := by
  obtain ⟨j,le,e⟩ := d.no_slower h
  exact ⟨j,le,(c.orbit_zero_iff k j).mpr e⟩

theorem sample (k t : Nat) :
    ∃ i, t < i ∧ indexStep (orbit c.retainedStep t k) = orbit indexStep i k := by
  simp only [c.orbit_image]
  exact d.sample k t

theorem reaches_iff (k : Nat) : Reaches c.retainedStep k 0 ↔ Reaches indexStep k 0 :=
  (exists_congr (c.orbit_zero_iff k)).trans (d.reaches_iff k)

theorem conjecture_iff :
    (∀ k, ¬ d.omitted k → Reaches c.retainedStep k 0) ↔ CollatzConjecture := by
  rw [← d.conjecture_iff]
  simp only [c.reaches_iff,d.reaches_iff]

private theorem reaches_next (k : Nat) :
    Reaches indexStep k 0 ↔ Reaches indexStep (indexStep k) 0 := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t,?_⟩
    change orbit indexStep (t+1) k = 0
    rw [orbit_succ,h,index_zero]
  · rintro ⟨t,h⟩
    exact ⟨t+1,h⟩

theorem normalize_reaches_iff (k : Nat) :
    Reaches indexStep (c.normalize k) 0 ↔ Reaches indexStep k 0 := by
  rw [reaches_next (c.normalize k),(c.normalize_spec k).2.1,← reaches_next,
      d.normalize_reaches_iff]

private theorem transfer_period {f g : Nat → Nat} (f0 : f 0 = 0)
    (agree : ∀ k, f k = 0 ↔ g k = 0)
    (sync : ∀ k t, g (orbit f t k) = g (orbit g t k))
    {t : Nat} (ht : 0 < t) (h : ∃ k, 0 < k ∧ orbit f t k = k) :
    ∃ k, 0 < k ∧ orbit g t k = k := by
  obtain ⟨k,hk,e⟩ := h
  refine ⟨g k,Nat.pos_of_ne_zero ?_,?_⟩
  · intro bad
    have fixed (i : Nat) : orbit f i 0 = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [orbit_succ,ih,f0]
    cases t with
    | zero => omega
    | succ i =>
      rw [orbit,(agree k).mpr bad,fixed] at e
      omega
  · change orbit g (t+1) k = g k
    rw [orbit_succ,← sync,e]

/-- The two algorithms have exactly the same set of possible positive
periods on positive states. Representatives on their cycles can differ. -/
theorem period_iff {t : Nat} (ht : 0 < t) :
    (∃ k, 0 < k ∧ orbit c.retainedStep t k = k) ↔
      ∃ k, 0 < k ∧ orbit d.retainedStep t k = k := by
  constructor
  · exact transfer_period c.retainedStep_zero (fun k => c.orbit_zero_iff k 1)
      (fun k i => congrArg d.normalize (c.orbit_image k i)) ht
  · exact transfer_period d.retainedStep_zero (fun k => (c.orbit_zero_iff k 1).symm)
      (fun k i => congrArg c.normalize (c.orbit_image k i).symm) ht

theorem positive_cycle_iff :
    (∃ k, 0 < k ∧ Periodic c.retainedStep k) ↔ ∃ k, 0 < k ∧ Periodic indexStep k := by
  rw [← d.positive_cycle_iff]
  constructor
  · rintro ⟨k,hk,t,ht,e⟩
    obtain ⟨j,hj,ej⟩ := (c.period_iff ht).mp ⟨k,hk,e⟩
    exact ⟨j,hj,t,ht,ej⟩
  · rintro ⟨k,hk,t,ht,e⟩
    obtain ⟨j,hj,ej⟩ := (c.period_iff ht).mpr ⟨k,hk,e⟩
    exact ⟨j,hj,t,ht,ej⟩

end Direct
end Collatz.Deletion
