import Collatz.Repetitions

/-!
# Inducing the index map on a smaller set

## A reusable return algorithm

Give the algorithm a decidable property $P$ of indices. The hypothesis
(`IndexHits`) says that every positive shortcut orbit avoiding 1 has a visit
to $S$ whose index satisfies $P$. Applied after any finite beginning, this
guarantees termination of the following search.

Start at an index $k$. Take one step of $F$, then continue until the index is
zero or satisfies $P$. The delay (`IndexHits.gap`) counts applications of $F$.
The output (`IndexHits.step`) is the index found. Proving this construction
once lets us reuse the same return algorithm for each new test.
-/

namespace Collatz

/-- The input theorem may be proved entirely in shortcut coordinates. -/
def IndexHits (P : Nat → Prop) : Prop :=
  ∀ x, 0 < x → ¬ Reaches T x 1 → ∃ t, InS (walk t x) ∧ P (walk t x / 27)

namespace IndexHits

variable {P : Nat → Prop}

/-- Every nonconvergent index has a visit to the target. -/
theorem hit (h : IndexHits P) {k : Nat} (hk : ¬ Reaches indexStep k 0) :
    ∃ i, P (orbit indexStep i k) := by
  have hp : 0 < point k := by unfold point; omega
  have hn : ¬ Reaches T (point k) 1 := fun e => hk ((index_reaches_zero_iff k).mpr e)
  obtain ⟨t,mem,e⟩ := h _ hp hn
  obtain ⟨i,hi⟩ := landing_enumerates hp (t := t) (.inr mem)
  exact ⟨i,by rw [index_orbit,landing_sample,hi]; exact e⟩

/-- The visit occurs arbitrarily late, counted in index steps. -/
theorem tails (h : IndexHits P) {k : Nat} (hk : ¬ Reaches indexStep k 0) (n : Nat) :
    ∃ i, n < i ∧ P (orbit indexStep i k) := by
  have hn : ¬ Reaches indexStep (orbit indexStep (n+1) k) 0 :=
    fun e => hk (Reaches.trans ⟨n+1,rfl⟩ e)
  obtain ⟨i,hi⟩ := h.hit hn
  exact ⟨n+1+i,by omega,by rw [orbit_add]; exact hi⟩

theorem cycle (h : IndexHits P) {k : Nat} (hk : 0 < k) (hp : Periodic indexStep k)
    (n : Nat) : ∃ i, n < i ∧ P (orbit indexStep i k) := by
  apply h.tails
  exact fun e => ((index_periodic_iff hk).mp hp).avoids_one ((index_reaches_zero_iff k).mp e)

theorem conjecture (h : IndexHits P) :
    (∀ k, P k → Reaches indexStep k 0) ↔ CollatzConjecture := by
  rw [← index_conjecture_iff]
  constructor
  · intro a k
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi⟩ := h.hit hn
    exact hn (Reaches.trans ⟨i,rfl⟩ (a _ hi))
  · exact fun a k _ => a k

private abbrev target (P : Nat → Prop) (k : Nat) : Prop := k = 0 ∨ P k

private theorem least (h : IndexHits P) (k : Nat) :
    ∃ n, target P (orbit indexStep n k) ∧ ∀ i, target P (orbit indexStep i k) → n ≤ i := by
  have ex : ∃ n, target P (orbit indexStep n k) := by
    by_cases e : Reaches indexStep k 0
    · obtain ⟨n,hn⟩ := e
      exact ⟨n,.inl hn⟩
    · obtain ⟨n,hn⟩ := h.hit e
      exact ⟨n,.inr hn⟩
  obtain ⟨n,hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ i, i < n ∧ target P (orbit indexStep i k)
    · obtain ⟨i,hi,hit⟩ := e
      exact ih i hi hit
    · exact ⟨n,hn,fun i hit => Nat.le_of_not_lt (fun lt => e ⟨i,lt,hit⟩)⟩

/-- Used only for termination. The executable algorithm needs no bound. -/
private noncomputable def distance (h : IndexHits P) (k : Nat) : Nat :=
  (h.least k).choose

private theorem closer (h : IndexHits P) {k : Nat} (hk : ¬ target P k) :
    h.distance (indexStep k) < h.distance k := by
  have hit : target P (orbit indexStep (h.distance k) k) := (h.least k).choose_spec.1
  generalize h.distance k = n at hit ⊢
  cases n with
  | zero => exact (hk hit).elim
  | succ n => exact Nat.lt_succ_of_le ((h.least (indexStep k)).choose_spec.2 n hit)

variable [DecidablePred P]

/-- The counter and the endpoint are computed together in one pass. -/
private def seek (h : IndexHits P) (k i : Nat) : Nat × Nat :=
  if target P k then (i,k) else seek h (indexStep k) (i+1)
termination_by h.distance k
decreasing_by exact h.closer (by assumption)

private theorem seek_spec (h : IndexHits P) (k i : Nat) :
    ∃ t, h.seek k i = (i+t,orbit indexStep t k) ∧ target P (orbit indexStep t k) ∧
      ∀ j, j < t → ¬ target P (orbit indexStep j k) := by
  induction k, i using seek.induct h with
  | case1 k i hit =>
    exact ⟨0,by rw [seek, ite_eq_left hit]; rfl,hit,fun _ lt => by omega⟩
  | case2 k i miss ih =>
    obtain ⟨t,eq,hit,first⟩ := ih
    refine ⟨t+1,?_,hit,?_⟩
    · rw [seek,ite_eq_right miss,eq,orbit,show i+1+t=i+(t+1) by omega]
    · intro j hj
      cases j with
      | zero => exact miss
      | succ j => exact first j (by omega)

/-- The least strictly positive number of index steps to zero or `P`. -/
def gap (h : IndexHits P) (k : Nat) : Nat := (h.seek (indexStep k) 1).1

/-- First positive return, with zero as an absorbing terminal state. -/
def step (h : IndexHits P) (k : Nat) : Nat := (h.seek (indexStep k) 1).2

theorem spec (h : IndexHits P) (k : Nat) :
    0 < h.gap k ∧ h.step k = orbit indexStep (h.gap k) k ∧ (h.step k = 0 ∨ P (h.step k)) ∧
    ∀ i, 0 < i → i < h.gap k → ¬ (orbit indexStep i k = 0 ∨ P (orbit indexStep i k)) := by
  obtain ⟨t,eq,hit,first⟩ := h.seek_spec (indexStep k) 1
  unfold gap step
  rw [eq, Nat.one_add]
  refine ⟨Nat.succ_pos _,rfl,hit,?_⟩
  intro i hi lt
  cases i with
  | zero => omega
  | succ i => exact first i (Nat.lt_of_succ_lt_succ lt)

theorem step_zero (h : IndexHits P) : h.step 0 = 0 := by
  unfold step
  rw [index_zero,seek,ite_eq_left (show target P 0 from .inl rfl)]

/-- A nonconvergent input yields a genuine positive visit. -/
theorem returns (h : IndexHits P) {k : Nat} (hk : ¬ Reaches indexStep k 0) :
    0 < h.step k ∧ P (h.step k) := by
  have e := h.spec k
  have nz : h.step k ≠ 0 := fun z => hk ⟨h.gap k,e.2.1.symm.trans z⟩
  exact ⟨Nat.pos_of_ne_zero nz,e.2.2.1.resolve_left nz⟩

theorem sample (h : IndexHits P) (k i : Nat) :
    ∃ n, i ≤ n ∧ orbit h.step i k = orbit indexStep n k := by
  induction i generalizing k with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ i ih =>
    obtain ⟨n,le,eq⟩ := ih (h.step k)
    obtain ⟨pos,step,_⟩ := h.spec k
    exact ⟨h.gap k+n,by omega,by rw [orbit,eq,orbit_add,← step]⟩

/-- Sampling keeps every visit, including the endpoint of any period. -/
theorem enumerates (h : IndexHits P) {k t : Nat}
    (hit : orbit indexStep t k = 0 ∨ P (orbit indexStep t k)) :
    ∃ i, i ≤ t ∧ (0 < t → 0 < i) ∧ orbit h.step i k = orbit indexStep t k := by
  induction t using Nat.strongRecOn generalizing k with
  | ind t ih =>
    by_cases ht : t = 0
    · subst t
      exact ⟨0,Nat.le_refl _,fun e => e,rfl⟩
    obtain ⟨pos,step,_,first⟩ := h.spec k
    have le : h.gap k ≤ t := Nat.le_of_not_lt (fun lt => first t (by omega) lt hit)
    have eq : orbit indexStep (t-h.gap k) (h.step k) = orbit indexStep t k := by
      rw [step,← orbit_add,Nat.add_sub_of_le le]
    obtain ⟨i,hi,_,e⟩ := ih (t-h.gap k) (by omega) (k := h.step k) (by rw [eq]; exact hit)
    exact ⟨i+1,by omega,fun _ => Nat.succ_pos _,e.trans eq⟩

theorem reaches_iff (h : IndexHits P) {k y : Nat} (hy : y = 0 ∨ P y) :
    Reaches h.step k y ↔ Reaches indexStep k y := by
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨n,_,eq⟩ := h.sample k i
    exact ⟨n,eq.symm.trans e⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨i,_,_,e⟩ := h.enumerates hy
    exact ⟨i,e⟩

theorem reaches (h : IndexHits P) (k : Nat) :
    Reaches h.step k 0 ↔ Reaches indexStep k 0 :=
  h.reaches_iff (.inl rfl)

theorem step_conjecture (h : IndexHits P) :
    (∀ k, Reaches h.step k 0) ↔ CollatzConjecture := by
  rw [← index_conjecture_iff]
  exact forall_congr' h.reaches

theorem periodic (h : IndexHits P) (k : Nat) :
    Periodic h.step k ↔ (k = 0 ∨ P k) ∧ Periodic indexStep k := by
  constructor
  · rintro ⟨i,hi,e⟩
    obtain ⟨n,le,eq⟩ := h.sample k i
    refine ⟨?_,n,Nat.lt_of_lt_of_le hi le,eq.symm.trans e⟩
    cases i with
    | zero => omega
    | succ i =>
      rw [orbit_succ] at e
      rw [← e]
      exact (h.spec _).2.2.1
  · rintro ⟨mem,p,hp,e⟩
    obtain ⟨i,_,pos,eq⟩ := h.enumerates (k := k) (t := p) (by rw [e]; exact mem)
    exact ⟨i,pos hp,eq.trans e⟩

end IndexHits
end Collatz
