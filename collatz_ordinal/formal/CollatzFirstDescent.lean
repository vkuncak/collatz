import Jech.Chapter02.FiniteOrdinalArithmetic
import Jech.Chapter02.WellFounded
import Jech.Chapter02.BoundedGraphs

/-!
# Internal first descent and stopped dynamics

Research companion to the Collatz ordinal project.  All states, iteration
indices, carriers, and histories below belong to the supplied set universe.
This file proves structural equivalences for any positive-integer-preserving
map.  It does not assume or prove the Collatz conjecture.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

noncomputable def one : V := vsucc empty

def Positive (n : V) : Prop := n ∈ˢ (omega : V) ∧ n ≠ empty

noncomputable def positiveCarrier : V := sep omega (fun n : V => n ≠ empty)

theorem mem_positiveCarrier {n : V} : n ∈ˢ (positiveCarrier : V) ↔ Positive n :=
  mem_sep

theorem positive_one : Positive (one : V) :=
  ⟨vsucc_mem_omega empty_mem_omega, ne_empty_of_mem (self_mem_vsucc empty)⟩

theorem one_mem_of_positive_ne_one {n : V} (hn : Positive n) (hne : n ≠ one) :
    (one : V) ∈ˢ n := by
  rcases (ordinal_natural hn.1).trichotomy (ordinal_natural positive_one.1) with h | h | h
  · rcases mem_vsucc.mp h with hz | he
    · exact (not_mem_empty n hz).elim
    · exact (hn.2 he).elim
  · exact (hne h).elim
  · exact h

noncomputable def iterate (H : V → V) (a k : V) : V :=
  value (omegaIteration H a) k

theorem iterate_zero (H : V → V) (a : V) : iterate H a empty = a :=
  omegaIteration_zero H a

theorem iterate_succ (H : V → V) (a : V) {k : V} (hk : k ∈ˢ (omega : V)) :
    iterate H a (vsucc k) = H (iterate H a k) :=
  omegaIteration_succ H a hk

theorem iterate_positive (H : V → V) (hH : ∀ n, Positive n → Positive (H n))
    {a k : V} (ha : Positive a) (hk : k ∈ˢ (omega : V)) : Positive (iterate H a k) := by
  apply natural_induction (fun k => Positive (iterate H a k)) _ _ hk
  · rw [iterate_zero]
    exact ha
  · intro j hj ih
    rw [iterate_succ H a hj]
    exact hH _ ih

theorem iterate_add (H : V → V) (a : V) {j k : V}
    (hj : j ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V)) :
    iterate H a (ordinalAdd j k) = iterate H (iterate H a j) k := by
  apply natural_induction
    (fun k => iterate H a (ordinalAdd j k) = iterate H (iterate H a j) k) _ _ hk
  · rw [ordinalAdd_zero, iterate_zero]
  · intro k hk ih
    rw [ordinalAdd_succ _ (ordinal_natural hk),
      iterate_succ H a (ordinalAdd_mem_omega hj hk),
      iterate_succ H (iterate H a j) hk, ih]

theorem iterate_shift (H : V → V) (a : V) {k : V} (hk : k ∈ˢ (omega : V)) :
    iterate H (H a) k = H (iterate H a k) := by
  apply natural_induction (fun k => iterate H (H a) k = H (iterate H a k)) _ _ hk
  · rw [iterate_zero, iterate_zero]
  · intro j hj ih
    rw [iterate_succ H (H a) hj, iterate_succ H a hj, ih]

def Reaches (H : V → V) (a b : V) : Prop :=
  ∃ k, k ∈ˢ (omega : V) ∧ iterate H a k = b

theorem reaches_refl (H : V → V) (a : V) : Reaches H a a :=
  ⟨empty, empty_mem_omega, iterate_zero H a⟩

theorem reaches_step (H : V → V) (a : V) : Reaches H a (H a) := by
  refine ⟨one, positive_one.1, ?_⟩
  rw [one, iterate_succ H a empty_mem_omega, iterate_zero]

theorem reaches_trans {H : V → V} {a b c : V}
    (hab : Reaches H a b) (hbc : Reaches H b c) : Reaches H a c := by
  obtain ⟨j, hj, he⟩ := hab
  obtain ⟨k, hk, hf⟩ := hbc
  refine ⟨ordinalAdd j k, ordinalAdd_mem_omega hj hk, ?_⟩
  rw [iterate_add H a hj hk, he, hf]

def TerminatesEverywhere (H : V → V) : Prop :=
  ∀ n, Positive n → Reaches H n one

def FirstDescent (H : V → V) : Prop :=
  ∀ n, Positive n → (one : V) ∈ˢ n →
    ∃ k, k ∈ˢ (omega : V) ∧ k ≠ empty ∧ iterate H n k ∈ˢ n

/-- First descent and termination are equivalent on the internal positive
integers.  The only hypothesis on the dynamics is positive-carrier closure. -/
theorem firstDescent_iff_terminates (H : V → V)
    (hH : ∀ n, Positive n → Positive (H n)) :
    FirstDescent H ↔ TerminatesEverywhere H := by
  classical
  constructor
  · intro hd n hn
    have main : ∀ a, IsOrdinal a → Positive a → Reaches H a one := by
      apply ordinal_induction (fun a => Positive a → Reaches H a one)
      intro a _ ih ha
      by_cases he : a = one
      · rw [he]
        exact reaches_refl H one
      · obtain ⟨k, hk, _, hka⟩ := hd a ha (one_mem_of_positive_ne_one ha he)
        have hy := iterate_positive H hH ha hk
        exact reaches_trans ⟨k, hk, rfl⟩ (ih _ hka hy)
    exact main n (ordinal_natural hn.1) hn
  · intro ht n hn h1n
    obtain ⟨k, hk, he⟩ := ht n hn
    refine ⟨k, hk, ?_, ?_⟩
    · intro hz
      rw [hz, iterate_zero] at he
      exact (ordinal_natural hn.1).not_mem_self (he ▸ h1n)
    · rw [he]
      exact h1n

/-- The edge points from the next state to its current state.  There is no
edge out of the terminal state one, even if the unrestricted map moves one. -/
def StoppedEdge (H : V → V) (y x : V) : Prop :=
  Positive x ∧ x ≠ one ∧ y = H x

noncomputable def stoppedGraph (H : V → V) : V :=
  sep (prod positiveCarrier positiveCarrier)
    (fun p => ∃ x y, p = kpair y x ∧ StoppedEdge H y x)

theorem kpair_mem_stoppedGraph (H : V → V) {x y : V} :
    kpair y x ∈ˢ stoppedGraph H ↔ Positive y ∧ StoppedEdge H y x := by
  constructor
  · intro hp
    obtain ⟨hpP, a, b, he, hab⟩ := mem_sep.mp hp
    obtain ⟨hyb, hxa⟩ := kpair_inj he
    subst b
    subst a
    exact ⟨mem_positiveCarrier.mp (kpair_mem_prod.mp hpP).1, hab⟩
  · intro h
    exact mem_sep.mpr ⟨kpair_mem_prod.mpr
      ⟨mem_positiveCarrier.mpr h.1, mem_positiveCarrier.mpr h.2.1⟩,
      x, y, rfl, h.2⟩

theorem terminates_of_stopped_wellFounded (H : V → V)
    (hH : ∀ n, Positive n → Positive (H n))
    (hw : IsWellFoundedOn (StoppedEdge H) positiveCarrier) :
    TerminatesEverywhere H := by
  classical
  intro n hn
  apply hw.induction (fun x => Reaches H x one) _ (mem_positiveCarrier.mpr hn)
  intro x hx ih
  have hxp := mem_positiveCarrier.mp hx
  by_cases he : x = one
  · rw [he]
    exact reaches_refl H one
  · exact reaches_trans (reaches_step H x)
      (ih (H x) (mem_positiveCarrier.mpr (hH x hxp)) ⟨hxp, he, rfl⟩)

theorem stopped_wellFounded_of_terminates (H : V → V)
    (ht : TerminatesEverywhere H) :
    IsWellFoundedOn (StoppedEdge H) positiveCarrier := by
  classical
  intro X hX hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨k, hk, he⟩ := ht x (mem_positiveCarrier.mp (hX x hx))
  have main : ∀ k, k ∈ˢ (omega : V) →
      ∀ a, a ∈ˢ X → iterate H a k = one →
        ∃ b, IsMinimalIn (StoppedEdge H) X b := by
    intro k hk
    apply natural_induction
      (fun k => ∀ a, a ∈ˢ X → iterate H a k = one →
        ∃ b, IsMinimalIn (StoppedEdge H) X b) _ _ hk
    · intro a ha h1
      rw [iterate_zero] at h1
      refine ⟨a, ha, ?_⟩
      intro y _ hedge
      exact hedge.2.1 h1
    · intro j hj ih a ha h1
      by_cases hnext : H a ∈ˢ X
      · apply ih (H a) hnext
        rw [iterate_succ H a hj, ← iterate_shift H a hj] at h1
        exact h1
      · refine ⟨a, ha, ?_⟩
        intro y hy hedge
        exact hnext (hedge.2.2 ▸ hy)
  exact main k hk x hx he

theorem stopped_wellFounded_iff_terminates (H : V → V)
    (hH : ∀ n, Positive n → Positive (H n)) :
    IsWellFoundedOn (StoppedEdge H) positiveCarrier ↔ TerminatesEverywhere H :=
  ⟨terminates_of_stopped_wellFounded H hH, stopped_wellFounded_of_terminates H⟩

theorem firstDescent_iff_stopped_wellFounded (H : V → V)
    (hH : ∀ n, Positive n → Positive (H n)) :
    FirstDescent H ↔ IsWellFoundedOn (StoppedEdge H) positiveCarrier :=
  (firstDescent_iff_terminates H hH).trans (stopped_wellFounded_iff_terminates H hH).symm

noncomputable def basin (H : V → V) : V :=
  sep positiveCarrier (fun n => Reaches H n one)

theorem mem_basin {H : V → V} {n : V} :
    n ∈ˢ basin H ↔ Positive n ∧ Reaches H n one := by
  rw [basin, mem_sep, mem_positiveCarrier]

def FirstHit (H : V → V) (n k : V) : Prop :=
  k ∈ˢ (omega : V) ∧ iterate H n k = one ∧
    ∀ j, j ∈ˢ k → iterate H n j ≠ one

theorem firstHit_exists {H : V → V} {n : V} (hn : Reaches H n one) :
    ∃ k, FirstHit H n k := by
  obtain ⟨j, hj, he⟩ := hn
  let X := sep (omega : V) (fun k => iterate H n k = one)
  have hX : X ⊆ˢ (omega : V) := sep_subset
  obtain ⟨k, hkX, hmin⟩ := ordinal_omega.wellOrder.least X hX
    ⟨j, mem_sep.mpr ⟨hj, he⟩⟩
  obtain ⟨hk, hke⟩ := mem_sep.mp hkX
  refine ⟨k, hk, hke, ?_⟩
  intro i hik hie
  have hi := omega_transitive k i hk hik
  rcases hmin i (mem_sep.mpr ⟨hi, hie⟩) with h | h
  · exact (ordinal_natural hk).not_mem_self (h ▸ hik)
  · exact (ordinal_natural hk).mem_asymm hik h

noncomputable def history (H : V → V) (n k : V) : V :=
  restrict (omegaIteration H n) (vsucc k)

theorem history_isSequence (H : V → V) (n : V) {k : V} (hk : k ∈ˢ (omega : V)) :
    IsSequence (history H n k) (vsucc k) := by
  have hs := omegaIteration_sequence H n
  refine ⟨(ordinal_natural hk).succ, restrict_isFunction hs.2.1 _, ?_⟩
  apply dom_restrict_eq_of_subset
  rw [hs.2.2]
  exact ordinal_omega.subset_of_mem (vsucc_mem_omega hk)

theorem history_value (H : V → V) (n : V) {k j : V}
    (hk : k ∈ˢ (omega : V)) (hj : j ∈ˢ vsucc k) :
    value (history H n k) j = iterate H n j := by
  have hs := omegaIteration_sequence H n
  apply value_restrict hs.2.1
  · rw [hs.2.2]
    exact omega_transitive (vsucc k) j (vsucc_mem_omega hk) hj
  · exact hj

theorem terminal_no_stopped_edge (H : V → V) (y : V) : ¬ StoppedEdge H y one :=
  fun h => h.2.1 rfl

end CollatzOrdinal

#print axioms CollatzOrdinal.firstDescent_iff_terminates
#print axioms CollatzOrdinal.stopped_wellFounded_iff_terminates
#print axioms CollatzOrdinal.firstDescent_iff_stopped_wellFounded
#print axioms CollatzOrdinal.firstHit_exists
#print axioms CollatzOrdinal.history_isSequence
