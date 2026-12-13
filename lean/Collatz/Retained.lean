import Collatz.DeleteEight
import Collatz.DeleteFour

/-!
# Executable compression of the landing map on indices

Choose some indices to omit. A deletion rule (`Deletion`) supplies a test, a
size bound and a replacement proof. At an omitted $k$ with $F(k)<k$, follow
that decreasing step and try again. Otherwise find a retained $j$ with
$F(j)=F(k)$. This process of choosing a retained representative
(`Deletion.normalize`) terminates because each recursive call decreases the
index.

One compressed step (`Deletion.retainedStep`) applies $F$ and then normalizes.
The proof must account for both ways of arriving at the representative. A
replacement can reach the same next state from a different starting point.
-/

namespace Collatz

/-- A decidable omission rule with a bound on replacement indices.
The bound is nondecreasing and dominates the input so it also bounds
the final output after any number of decreasing steps. -/
structure Deletion where
  omitted : Nat → Prop
  test : DecidablePred omitted
  bound : Nat → Nat
  zero : ¬ omitted 0
  large : ∀ k, k ≤ bound k
  mono : ∀ {k j}, k ≤ j → bound k ≤ bound j
  replace_index : ∀ {k}, omitted k → indexStep k < k ∨
    ∃ j, ¬ omitted j ∧ j ≤ bound k ∧ indexStep j = indexStep k

namespace Deletion

variable (d : Deletion)

instance : DecidablePred d.omitted := d.test

/-- Scan the inclusive interval [a,a+n] for a retained preimage of v.
The caller supplies a bound guaranteeing a match. -/
private def seek (d : Deletion) (v a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => if ¬ d.omitted a ∧ indexStep a = v then a else seek d v (a+1) n

private theorem seek_spec {v j a n : Nat} (lo : a ≤ j) (hi : j ≤ a+n)
    (hj : ¬ d.omitted j) (eq : indexStep j = v) :
    d.seek v a n ≤ j ∧ ¬ d.omitted (d.seek v a n) ∧ indexStep (d.seek v a n) = v := by
  induction n generalizing a with
  | zero =>
    have : a = j := by omega
    subst a
    exact ⟨Nat.le_refl _,hj,eq⟩
  | succ n ih =>
    rw [seek]
    split
    · rename_i h
      exact ⟨lo,h⟩
    · rename_i h
      have ne : a ≠ j := fun e => h (e.symm ▸ And.intro hj eq)
      exact ih (by omega) (by omega)

/-- Keep retained inputs unchanged. Recursion only uses strictly smaller
indices, and the other branch is an inclusive bounded search. -/
def normalize (d : Deletion) (k : Nat) : Nat :=
  if d.omitted k then
    if _h : indexStep k < k then normalize d (indexStep k)
    else d.seek (indexStep k) 0 (d.bound k)
  else k
termination_by k

/-- A compressed step on ordinary indices, including absorbing zero. -/
def retainedStep (k : Nat) : Nat := d.normalize (indexStep k)

theorem normalize_fixed {k : Nat} (h : ¬ d.omitted k) : d.normalize k = k := by
  rw [normalize,ite_eq_right h]

theorem normalize_decreases {k : Nat} (h : d.omitted k) (lt : indexStep k < k) :
    d.normalize k = d.normalize (indexStep k) := by
  rw [normalize,ite_eq_left h,dite_eq_left lt]

theorem normalize_least {k j : Nat} (h : d.omitted k) (ge : k ≤ indexStep k)
    (hj : ¬ d.omitted j) (le : j ≤ d.bound k) (eq : indexStep j = indexStep k) :
    d.normalize k ≤ j ∧ ¬ d.omitted (d.normalize k) ∧ indexStep (d.normalize k) = indexStep k := by
  rw [normalize,ite_eq_left h,dite_eq_right (Nat.not_lt_of_ge ge)]
  exact d.seek_spec (Nat.zero_le j) (by omega) hj eq

theorem normalize_replace {k : Nat} (h : d.omitted k) (ge : k ≤ indexStep k) :
    ¬ d.omitted (d.normalize k) ∧ d.normalize k ≤ d.bound k ∧ indexStep (d.normalize k) = indexStep k := by
  obtain ⟨j,hj,le,eq⟩ := (d.replace_index h).resolve_left (Nat.not_lt_of_ge ge)
  obtain ⟨bound,kept,image⟩ := d.normalize_least h ge hj le eq
  exact ⟨kept,Nat.le_trans bound le,image⟩

theorem normalize_spec (k : Nat) :
    ¬ d.omitted (d.normalize k) ∧ d.normalize k ≤ d.bound k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : d.omitted k
    · by_cases lt : indexStep k < k
      · rw [d.normalize_decreases h lt]
        obtain ⟨kept,bound⟩ := ih _ lt
        exact ⟨kept,Nat.le_trans bound (d.mono (Nat.le_of_lt lt))⟩
      · obtain ⟨kept,bound,_⟩ := d.normalize_replace h (Nat.le_of_not_lt lt)
        exact ⟨kept,bound⟩
    · rw [d.normalize_fixed h]
      exact ⟨h,d.large k⟩

theorem normalize_idem (k : Nat) : d.normalize (d.normalize k) = d.normalize k :=
  d.normalize_fixed (d.normalize_spec k).1

theorem normalize_zero : d.normalize 0 = 0 := d.normalize_fixed d.zero

theorem retainedStep_mem (k : Nat) : ¬ d.omitted (d.retainedStep k) := (d.normalize_spec _).1

theorem retainedStep_bound (k : Nat) : d.retainedStep k ≤ d.bound (indexStep k) := (d.normalize_spec _).2

theorem retainedStep_zero : d.retainedStep 0 = 0 := by rw [retainedStep,index_zero,normalize_zero]

/-- A single index step costs either zero or one compressed step when
both ends are normalized. -/
theorem stutter (k : Nat) :
    d.normalize k = d.normalize (indexStep k) ∨ d.retainedStep (d.normalize k) = d.normalize (indexStep k) := by
  by_cases h : d.omitted k
  · by_cases lt : indexStep k < k
    · exact .inl (d.normalize_decreases h lt)
    · exact .inr (congrArg d.normalize (d.normalize_replace h (Nat.le_of_not_lt lt)).2.2)
  · exact .inr (by rw [d.normalize_fixed h]; rfl)

/-- The successor of a normalized input is on the original orbit.
Each skipped descent reduces the index by at least one. -/
theorem normalize_image (k : Nat) :
    ∃ i, 0 < i ∧ i ≤ k+1 ∧ indexStep (d.normalize k) = orbit indexStep i k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : d.omitted k
    · by_cases lt : indexStep k < k
      · obtain ⟨i,_,bound,e⟩ := ih _ lt
        exact ⟨i+1,Nat.succ_pos _,by omega,by rw [d.normalize_decreases h lt,orbit]; exact e⟩
      · exact ⟨1,Nat.succ_pos _,by omega,(d.normalize_replace h (Nat.le_of_not_lt lt)).2.2⟩
    · exact ⟨1,Nat.succ_pos _,by omega,by rw [d.normalize_fixed h]; rfl⟩

/-- Projecting a finite original orbit never increases its length. -/
theorem simulate (k t : Nat) :
    ∃ j ≤ t, orbit d.retainedStep j (d.normalize k) = d.normalize (orbit indexStep t k) := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ t ih =>
    obtain ⟨j,le,e⟩ := ih
    rw [orbit_succ]
    rcases d.stutter (orbit indexStep t k) with same | next
    · exact ⟨j,by omega,e.trans same⟩
    · exact ⟨j+1,Nat.succ_le_succ le,by rw [orbit_succ,e,next]⟩

/-- The bound also holds from an arbitrary input, including a deleted one. -/
theorem no_slower {k t : Nat} (h : orbit indexStep t k = 0) :
    ∃ j ≤ t, orbit d.retainedStep j k = 0 := by
  cases t with
  | zero => exact ⟨0,Nat.le_refl _,h⟩
  | succ t =>
    obtain ⟨j,le,e⟩ := d.simulate (indexStep k) t
    rw [orbit] at h
    exact ⟨j+1,Nat.succ_le_succ le,by rw [orbit,retainedStep,e,h,normalize_zero]⟩

/-- Reading one original successor after each compressed state samples
the original orbit strictly farther along at each step. -/
theorem sample (k t : Nat) :
    ∃ i, t < i ∧ indexStep (orbit d.retainedStep t k) = orbit indexStep i k := by
  induction t with
  | zero => exact ⟨1,Nat.succ_pos _,rfl⟩
  | succ t ih =>
    obtain ⟨i,lt,e⟩ := ih
    obtain ⟨j,pos,_,eq⟩ := d.normalize_image (indexStep (orbit d.retainedStep t k))
    refine ⟨i+j,by omega,?_⟩
    rw [orbit_succ,retainedStep,orbit_add,← e]
    exact eq

theorem reaches_iff (k : Nat) : Reaches d.retainedStep k 0 ↔ Reaches indexStep k 0 := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,_,eq⟩ := d.sample k t
    rw [h,index_zero] at eq
    exact ⟨i,eq.symm⟩
  · rintro ⟨t,h⟩
    obtain ⟨j,_,e⟩ := d.no_slower h
    exact ⟨j,e⟩

theorem normalize_reaches_iff (k : Nat) :
    Reaches indexStep (d.normalize k) 0 ↔ Reaches indexStep k 0 := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,_,_,eq⟩ := d.normalize_image k
    refine ⟨i+t,?_⟩
    rw [orbit_add,← eq]
    change orbit indexStep (t+1) (d.normalize k) = 0
    rw [orbit_succ,h,index_zero]
  · rintro ⟨t,h⟩
    obtain ⟨j,_,e⟩ := d.simulate k t
    rw [h,normalize_zero] at e
    exact (d.reaches_iff _).mp ⟨j,e⟩

/-- It suffices to run the compressed map only on retained inputs. -/
theorem conjecture_iff :
    (∀ k, ¬ d.omitted k → Reaches d.retainedStep k 0) ↔ CollatzConjecture := by
  rw [← index_conjecture_iff]
  constructor
  · intro h k
    exact (d.normalize_reaches_iff k).mp ((d.reaches_iff _).mp (h _ (d.normalize_spec k).1))
  · exact fun h k _ => (d.reaches_iff k).mpr (h k)

/-- A positive period maps to a positive period at most as long. An
entire period cannot be skipped, since each skipped step decreases k. -/
theorem normalize_period {k t : Nat} (ht : 0 < t) (h : orbit indexStep t k = k) :
    ∃ j, 0 < j ∧ j ≤ t ∧ orbit d.retainedStep j (d.normalize k) = d.normalize k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases skip : d.omitted k ∧ indexStep k < k
    · rw [d.normalize_decreases skip.1 skip.2]
      apply ih _ skip.2
      change orbit indexStep (t+1) k = indexStep k
      rw [orbit_succ,h]
    have first : d.retainedStep (d.normalize k) = d.normalize (indexStep k) := by
      by_cases del : d.omitted k
      · have ge := Nat.le_of_not_lt (fun lt => skip ⟨del,lt⟩)
        exact congrArg d.normalize (d.normalize_replace del ge).2.2
      · rw [d.normalize_fixed del]; rfl
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨j,le,e⟩ := d.simulate (indexStep k) t
      rw [orbit] at h
      exact ⟨j+1,Nat.succ_pos _,Nat.succ_le_succ le,by rw [orbit,first,e,h]⟩

/-- Reading one original successor sends a compressed cycle to a cycle
of the original index map. -/
theorem periodic_successor {k : Nat} (h : Periodic d.retainedStep k) :
    Periodic indexStep (indexStep k) := by
  obtain ⟨t,ht,e⟩ := h
  obtain ⟨i,lt,eq⟩ := d.sample k t
  rw [e] at eq
  cases i with
  | zero => omega
  | succ i => exact ⟨i,by omega,eq.symm⟩

private theorem periodic_avoids_zero {f : Nat → Nat} (f0 : f 0 = 0) {k : Nat}
    (hk : 0 < k) (hp : Periodic f k) : ¬ Reaches f k 0 := by
  rintro ⟨t,e⟩
  have back := hp.back t
  rw [e] at back
  obtain ⟨i,hi⟩ := back
  have fixed : orbit f i 0 = 0 := by
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [orbit_succ,ih,f0]
  omega

theorem positive_cycle_iff :
    (∃ k, 0 < k ∧ Periodic d.retainedStep k) ↔ ∃ k, 0 < k ∧ Periodic indexStep k := by
  constructor
  · rintro ⟨k,hk,hp⟩
    refine ⟨indexStep k,?_,d.periodic_successor hp⟩
    apply Nat.pos_of_ne_zero
    exact fun e => periodic_avoids_zero d.retainedStep_zero hk hp ((d.reaches_iff k).mpr ⟨1,e⟩)
  · rintro ⟨k,hk,hp⟩
    have nz : d.normalize k ≠ 0 := fun e =>
      periodic_avoids_zero index_zero hk hp ((d.normalize_reaches_iff k).mp ⟨0,e⟩)
    obtain ⟨t,ht,h⟩ := hp
    obtain ⟨j,pos,_,e⟩ := d.normalize_period ht h
    exact ⟨d.normalize k,Nat.pos_of_ne_zero nz,j,pos,e⟩

/-- A finite verification of retained inputs up to the search bound at K suffices through K. -/
theorem through {K : Nat}
    (h : ∀ j, ¬ d.omitted j → j ≤ d.bound K → Reaches indexStep j 0) :
    ∀ k, k ≤ K → Reaches indexStep k 0 := by
  intro k le
  obtain ⟨mem,bound⟩ := d.normalize_spec k
  exact (d.normalize_reaches_iff k).mp (h _ mem (Nat.le_trans bound (d.mono le)))

end Deletion

namespace DeleteEight

/-- Omit indices congruent to 4 modulo 8. -/
def rule : Deletion where
  omitted k := k%8 = 4
  test k := inferInstanceAs (Decidable (k%8 = 4))
  bound k := 4*k+3
  zero := by decide
  large := by intro k; omega
  mono := by intro k j le; omega
  replace_index := replace_index

/-- Skip decreases from indices $4\bmod8$ or replace them by a retained index with
the same image. -/
def normalize := rule.normalize
/-- Apply $F$ once, then remove indices congruent to 4 modulo 8. -/
def retainedStep := rule.retainedStep

theorem normalize_fixed {k : Nat} (h : k%8 ≠ 4) : normalize k = k :=
  rule.normalize_fixed h

theorem normalize_decreases {k : Nat} (h : k%8 = 4) (lt : indexStep k < k) :
    normalize k = normalize (indexStep k) :=
  rule.normalize_decreases h lt

theorem normalize_least {k j : Nat} (h : k%8 = 4) (ge : k ≤ indexStep k)
    (hj : j%8 ≠ 4) (le : j ≤ 4*k+3) (eq : indexStep j = indexStep k) :
    normalize k ≤ j ∧ normalize k % 8 ≠ 4 ∧ indexStep (normalize k) = indexStep k :=
  rule.normalize_least h ge hj le eq

theorem normalize_replace {k : Nat} (h : k%8 = 4) (ge : k ≤ indexStep k) :
    normalize k % 8 ≠ 4 ∧ normalize k ≤ 4*k+3 ∧ indexStep (normalize k) = indexStep k :=
  rule.normalize_replace h ge

theorem normalize_spec (k : Nat) :
    normalize k % 8 ≠ 4 ∧ normalize k ≤ 4*k+3 :=
  rule.normalize_spec k

theorem normalize_idem (k : Nat) : normalize (normalize k) = normalize k :=
  rule.normalize_idem k

theorem normalize_zero : normalize 0 = 0 :=
  rule.normalize_zero

theorem retainedStep_mem (k : Nat) : retainedStep k % 8 ≠ 4 :=
  rule.retainedStep_mem k

theorem retainedStep_bound (k : Nat) : retainedStep k ≤ 4*indexStep k+3 :=
  rule.retainedStep_bound k

theorem retainedStep_zero : retainedStep 0 = 0 :=
  rule.retainedStep_zero

theorem stutter (k : Nat) :
    normalize k = normalize (indexStep k) ∨ retainedStep (normalize k) = normalize (indexStep k) :=
  rule.stutter k

theorem normalize_image (k : Nat) :
    ∃ i, 0 < i ∧ i ≤ k+1 ∧ indexStep (normalize k) = orbit indexStep i k :=
  rule.normalize_image k

theorem simulate (k t : Nat) :
    ∃ j ≤ t, orbit retainedStep j (normalize k) = normalize (orbit indexStep t k) :=
  rule.simulate k t

theorem no_slower {k t : Nat} (h : orbit indexStep t k = 0) :
    ∃ j ≤ t, orbit retainedStep j k = 0 :=
  rule.no_slower h

theorem sample (k t : Nat) :
    ∃ i, t < i ∧ indexStep (orbit retainedStep t k) = orbit indexStep i k :=
  rule.sample k t

theorem reaches_iff (k : Nat) : Reaches retainedStep k 0 ↔ Reaches indexStep k 0 :=
  rule.reaches_iff k

theorem normalize_reaches_iff (k : Nat) :
    Reaches indexStep (normalize k) 0 ↔ Reaches indexStep k 0 :=
  rule.normalize_reaches_iff k

theorem conjecture_iff :
    (∀ k, k%8 ≠ 4 → Reaches retainedStep k 0) ↔ CollatzConjecture :=
  rule.conjecture_iff

theorem normalize_period {k t : Nat} (ht : 0 < t) (h : orbit indexStep t k = k) :
    ∃ j, 0 < j ∧ j ≤ t ∧ orbit retainedStep j (normalize k) = normalize k :=
  rule.normalize_period ht h

theorem periodic_successor {k : Nat} (h : Periodic retainedStep k) :
    Periodic indexStep (indexStep k) :=
  rule.periodic_successor h

theorem positive_cycle_iff :
    (∃ k, 0 < k ∧ Periodic retainedStep k) ↔ ∃ k, 0 < k ∧ Periodic indexStep k :=
  rule.positive_cycle_iff

theorem through {K : Nat}
    (h : ∀ j, j%8 ≠ 4 → j ≤ 4*K+3 → Reaches indexStep j 0) :
    ∀ k, k ≤ K → Reaches indexStep k 0 :=
  rule.through h

end DeleteEight

namespace DeleteFour

/-- Omit every positive multiple of four, keeping the absorbing zero. -/
def rule : Deletion where
  omitted k := k%4 = 0 ∧ 0 < k
  test k := inferInstanceAs (Decidable (k%4 = 0 ∧ 0 < k))
  bound k := 24*k+19
  zero := by decide
  large := by intro k; omega
  mono := by intro k j le; omega
  replace_index := by
    intro k h
    rcases replace_index h.1 h.2 with lt | ⟨j,hj,le,eq⟩
    · exact .inl lt
    · exact .inr ⟨j,fun m => hj m.1,le,eq⟩

/-- Remove positive multiples of four by following a decrease or replacing the source. -/
def normalize := rule.normalize
/-- Apply $F$ and move to a retained index or zero, omitting positive multiples of four. -/
def retainedStep := rule.retainedStep

private theorem keep (k : Nat) : ¬ rule.omitted k ↔ k = 0 ∨ k%4 ≠ 0 := by
  change ¬ (k%4 = 0 ∧ 0 < k) ↔ _
  omega

theorem normalize_fixed {k : Nat} (h : k = 0 ∨ k%4 ≠ 0) : normalize k = k :=
  rule.normalize_fixed ((keep k).mpr h)

theorem normalize_decreases {k : Nat} (h : k%4 = 0) (lt : indexStep k < k) :
    normalize k = normalize (indexStep k) :=
  rule.normalize_decreases ⟨h,by omega⟩ lt

theorem normalize_least {k j : Nat} (h : k%4 = 0) (pos : 0 < k) (ge : k ≤ indexStep k)
    (hj : j = 0 ∨ j%4 ≠ 0) (le : j ≤ 24*k+19) (eq : indexStep j = indexStep k) :
    normalize k ≤ j ∧ normalize k % 4 ≠ 0 ∧ indexStep (normalize k) = indexStep k := by
  obtain ⟨b,mem,e⟩ := rule.normalize_least ⟨h,pos⟩ ge ((keep j).mpr hj) le eq
  refine ⟨b,((keep _).mp mem).resolve_left ?_,e⟩
  intro zero
  rw [zero,index_zero] at e
  omega

theorem normalize_replace {k : Nat} (h : k%4 = 0) (pos : 0 < k) (ge : k ≤ indexStep k) :
    normalize k % 4 ≠ 0 ∧ normalize k ≤ 24*k+19 ∧ indexStep (normalize k) = indexStep k := by
  obtain ⟨mem,b,e⟩ := rule.normalize_replace ⟨h,pos⟩ ge
  refine ⟨((keep _).mp mem).resolve_left ?_,b,e⟩
  intro zero
  rw [zero,index_zero] at e
  omega

theorem normalize_spec (k : Nat) :
    (normalize k = 0 ∨ normalize k%4 ≠ 0) ∧ normalize k ≤ 24*k+19 :=
  ⟨(keep _).mp (rule.normalize_spec k).1,(rule.normalize_spec k).2⟩

theorem normalize_idem (k : Nat) : normalize (normalize k) = normalize k :=
  rule.normalize_idem k

theorem normalize_zero : normalize 0 = 0 :=
  rule.normalize_zero

theorem retainedStep_mem (k : Nat) : retainedStep k = 0 ∨ retainedStep k%4 ≠ 0 :=
  (keep _).mp (rule.retainedStep_mem k)

theorem retainedStep_bound (k : Nat) : retainedStep k ≤ 24*indexStep k+19 :=
  rule.retainedStep_bound k

theorem retainedStep_zero : retainedStep 0 = 0 :=
  rule.retainedStep_zero

theorem stutter (k : Nat) :
    normalize k = normalize (indexStep k) ∨ retainedStep (normalize k) = normalize (indexStep k) :=
  rule.stutter k

theorem normalize_image (k : Nat) :
    ∃ i, 0 < i ∧ i ≤ k+1 ∧ indexStep (normalize k) = orbit indexStep i k :=
  rule.normalize_image k

theorem simulate (k t : Nat) :
    ∃ j ≤ t, orbit retainedStep j (normalize k) = normalize (orbit indexStep t k) :=
  rule.simulate k t

theorem no_slower {k t : Nat} (h : orbit indexStep t k = 0) :
    ∃ j ≤ t, orbit retainedStep j k = 0 :=
  rule.no_slower h

theorem sample (k t : Nat) :
    ∃ i, t < i ∧ indexStep (orbit retainedStep t k) = orbit indexStep i k :=
  rule.sample k t

theorem reaches_iff (k : Nat) : Reaches retainedStep k 0 ↔ Reaches indexStep k 0 :=
  rule.reaches_iff k

theorem normalize_reaches_iff (k : Nat) :
    Reaches indexStep (normalize k) 0 ↔ Reaches indexStep k 0 :=
  rule.normalize_reaches_iff k

theorem conjecture_iff :
    (∀ k, k%4 ≠ 0 → Reaches retainedStep k 0) ↔ CollatzConjecture := by
  rw [← rule.conjecture_iff]
  constructor
  · intro h k mem
    rcases (keep k).mp mem with rfl | hk
    · exact ⟨0,rfl⟩
    · exact h k hk
  · exact fun h k hk => h k ((keep k).mpr (.inr hk))

theorem normalize_period {k t : Nat} (ht : 0 < t) (h : orbit indexStep t k = k) :
    ∃ j, 0 < j ∧ j ≤ t ∧ orbit retainedStep j (normalize k) = normalize k :=
  rule.normalize_period ht h

theorem periodic_successor {k : Nat} (h : Periodic retainedStep k) :
    Periodic indexStep (indexStep k) :=
  rule.periodic_successor h

theorem positive_cycle_iff :
    (∃ k, 0 < k ∧ Periodic retainedStep k) ↔ ∃ k, 0 < k ∧ Periodic indexStep k :=
  rule.positive_cycle_iff

theorem through {K : Nat}
    (h : ∀ j, j%4 ≠ 0 → j ≤ 24*K+19 → Reaches indexStep j 0) :
    ∀ k, k ≤ K → Reaches indexStep k 0 := by
  apply rule.through
  intro j mem le
  rcases (keep j).mp mem with rfl | hj
  · exact ⟨0,rfl⟩
  · exact h j hj le

end DeleteFour

end Collatz
