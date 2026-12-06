import CollatzFirstDescent

/-!
# A fixed-anchor partial-selector closure

Recursive dependencies are ordered by the current internal natural.
The original comparison target stays fixed.  A total partial selector may
return zero for a gap; the theorem preserves this outcome explicitly.
No selector coverage or Collatz-termination premise is introduced.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- Every relation that decreases the current internal natural is
well-founded on every internal subcarrier of omega. -/
theorem natural_dependency_wellFounded {E : V → V → Prop} {K : V}
    (hK : K ⊆ˢ (omega : V))
    (hdec : ∀ x, x ∈ˢ K → ∀ y, y ∈ˢ K → E y x → y ∈ˢ x) :
    IsWellFoundedOn E K := by
  intro X hX hne
  obtain ⟨x, hx, hmin⟩ := ordinal_omega.wellOrder.isWellFoundedOn X
    (fun z hz => hK z (hX z hz)) hne
  exact ⟨x, hx, fun y hy he => hmin y hy (hdec x (hX x hx) y (hX y hy) he)⟩

noncomputable def anchoredCarrier (anchor : V) : V :=
  sep positiveCarrier (fun y => anchor ⊆ˢ y)

theorem mem_anchoredCarrier {anchor y : V} :
    y ∈ˢ anchoredCarrier anchor ↔ Positive y ∧ anchor ⊆ˢ y := by
  constructor
  · intro h
    have hp := mem_sep.mp h
    exact ⟨mem_positiveCarrier.mp hp.1, hp.2⟩
  · rintro ⟨hy, hbound⟩
    exact mem_sep.mpr ⟨mem_positiveCarrier.mpr hy, hbound⟩

/-- An unfinished transfer can call only a smaller current value that
remains at or above the fixed original anchor.  Reachability is finite. -/
def AnchoredDependency (H : V → V) (anchor z y : V) : Prop :=
  z ∈ˢ anchoredCarrier anchor ∧ y ∈ˢ anchoredCarrier anchor ∧
    z ∈ˢ y ∧ Reaches H y z

theorem anchored_dependency_wellFounded (H : V → V) (anchor : V) :
    IsWellFoundedOn (AnchoredDependency H anchor) (anchoredCarrier anchor) := by
  apply natural_dependency_wellFounded
  · intro x hx
    exact (mem_anchoredCarrier.mp hx).1.1
  · intro x _ y _ h
    exact h.2.2.1

/-- The recursive closure either reaches a positive endpoint below the
original anchor or reaches an explicit gap at or above that anchor. -/
def AnchorResult (H : V → V) (Gap : V → Prop) (anchor start : V) : Prop :=
  (∃ z, Positive z ∧ z ∈ˢ anchor ∧ Reaches H start z) ∨
    (∃ g, Positive g ∧ anchor ⊆ˢ g ∧ Gap g ∧ Reaches H start g)

theorem anchor_result_transport {H : V → V} {Gap : V → Prop} {anchor start y : V}
    (hpath : Reaches H start y) (hresult : AnchorResult H Gap anchor y) :
    AnchorResult H Gap anchor start := by
  rcases hresult with ⟨z, hz, hza, hyz⟩ | ⟨g, hg, hag, hgap, hyg⟩
  · exact Or.inl ⟨z, hz, hza, reaches_trans hpath hyz⟩
  · exact Or.inr ⟨g, hg, hag, hgap, reaches_trans hpath hyg⟩

/-- Independent strict natural dependencies close every finite-transfer
search into descent or an explicit gap.  The supplied local disjunction
does not assert that gaps are absent. -/
theorem partial_descent_closure {H : V → V} {Gap : V → Prop} {anchor : V}
    (ha : anchor ∈ˢ (omega : V))
    (hstep : ∀ y, Positive y → anchor ⊆ˢ y → Gap y ∨
      ∃ z, Positive z ∧ z ∈ˢ y ∧ Reaches H y z) :
    ∀ y, Positive y → AnchorResult H Gap anchor y := by
  have hw := (ordinal_omega (V := V)).wellOrder.isWellFoundedOn
  intro y hy
  apply hw.induction (fun y => y ≠ empty → AnchorResult H Gap anchor y) _ hy.1 hy.2
  intro x hx ih hx0
  have hpx : Positive x := ⟨hx, hx0⟩
  by_cases hlt : x ∈ˢ anchor
  · exact Or.inl ⟨x, hpx, hlt, reaches_refl H x⟩
  have hax : anchor ⊆ˢ x := by
    rcases (ordinal_natural hx).trichotomy (ordinal_natural ha) with h | he | h
    · exact (hlt h).elim
    · exact he ▸ (fun _ ht => ht)
    · exact (ordinal_natural hx).subset_of_mem h
  rcases hstep x hpx hax with hg | ⟨z, hz, hzx, hpath⟩
  · exact Or.inr ⟨x, hpx, hax, hg, reaches_refl H x⟩
  · exact anchor_result_transport hpath (ih z hz.1 hzx hz.2)

/-- A total internal graph to omega represents a partial selector by
using zero as its explicit gap value.  Its nonzero values must already
come with finite reachability and strict decrease certificates. -/
theorem total_partial_selector_closure {H : V → V} {selector anchor : V}
    (ha : anchor ∈ˢ (omega : V))
    (hselector : IsFunctionFrom selector positiveCarrier omega)
    (hsound : ∀ y, Positive y → value selector y ≠ empty →
      value selector y ∈ˢ y ∧ Reaches H y (value selector y)) :
    ∀ y, Positive y →
      AnchorResult H (fun g => value selector g = empty) anchor y := by
  classical
  apply partial_descent_closure ha
  intro y hy _
  by_cases hgap : value selector y = empty
  · exact Or.inl hgap
  · have hout := hselector.2.2 _ (value_mem_ran hselector.1
      (hselector.2.1.symm ▸ mem_positiveCarrier.mpr hy))
    have hs := hsound y hy hgap
    exact Or.inr ⟨value selector y, ⟨hout, hgap⟩, hs.1, hs.2⟩

/-- After an arbitrary finite initial phase, the original target remains
the target of the final certificate.  Recursive gaps remain gaps. -/
theorem original_target_or_gap {H : V → V} {selector anchor y : V}
    (ha : Positive anchor) (hy : Positive y) (hphase : Reaches H anchor y)
    (hselector : IsFunctionFrom selector positiveCarrier omega)
    (hsound : ∀ x, Positive x → value selector x ≠ empty →
      value selector x ∈ˢ x ∧ Reaches H x (value selector x)) :
    (∃ k, k ∈ˢ (omega : V) ∧ k ≠ empty ∧ iterate H anchor k ∈ˢ anchor) ∨
      (∃ g, Positive g ∧ anchor ⊆ˢ g ∧ value selector g = empty ∧ Reaches H anchor g) := by
  have hresult := anchor_result_transport hphase
    (total_partial_selector_closure ha.1 hselector hsound y hy)
  rcases hresult with ⟨z, _, hza, k, hk, he⟩ | hg
  · refine Or.inl ⟨k, hk, ?_, he ▸ hza⟩
    intro hk0
    rw [hk0, iterate_zero] at he
    exact (ordinal_natural ha.1).not_mem_self (he ▸ hza)
  · exact Or.inr hg

end CollatzOrdinal

#print axioms CollatzOrdinal.anchored_dependency_wellFounded
#print axioms CollatzOrdinal.total_partial_selector_closure
#print axioms CollatzOrdinal.original_target_or_gap
