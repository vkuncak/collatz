import CollatzBasinRank

/-!
# A checked checkpoint-transfer interface

An internal ordinal-valued graph is useful only when coverage and finite
checkpoint progress have also been proved.  This module states those
obligations explicitly and proves the conditional termination theorem.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

def Advances (H : V → V) (a b : V) : Prop :=
  ∃ k, k ∈ˢ (omega : V) ∧ k ≠ empty ∧ iterate H a k = b

theorem advances_reaches {H : V → V} {a b : V} (h : Advances H a b) : Reaches H a b := by
  obtain ⟨k, hk, _, he⟩ := h
  exact ⟨k, hk, he⟩

/-- A total internal graph into an ordinal, strictly decreasing on edges,
proves that the edge relation is well-founded on its exact carrier. -/
theorem internalRanking_wellFounded {E : V → V → Prop} {K rho a : V}
    (ha : IsOrdinal a) (hrho : IsFunctionFrom rho K a)
    (hdec : ∀ x, x ∈ˢ K → ∀ y, y ∈ˢ K → E y x → value rho y ∈ˢ value rho x) :
    IsWellFoundedOn E K := by
  intro X hX hne
  let A := image (value rho) X
  have hA : A ⊆ˢ a := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact hrho.2.2 _ (value_mem_ran hrho.1 (hrho.2.1.symm ▸ hX x hx))
  obtain ⟨x, hx⟩ := hne
  obtain ⟨z, hz, hmin⟩ := ha.wellOrder.least A hA
    ⟨value rho x, mem_image.mpr ⟨x, hx, rfl⟩⟩
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
  have hsO : IsOrdinal (value rho s) :=
    ha.mem (hrho.2.2 _ (value_mem_ran hrho.1 (hrho.2.1.symm ▸ hX s hs)))
  refine ⟨s, hs, ?_⟩
  intro t ht hts
  have hlt := hdec s (hX s hs) t (hX t ht) hts
  rcases hmin (value rho t) (mem_image.mpr ⟨t, ht, rfl⟩) with he | hrev
  · exact hsO.not_mem_self (he ▸ hlt)
  · exact hsO.mem_asymm hlt hrev

/-- All checkpoints terminate if every one either reaches the terminal
state or reaches a smaller checkpoint after a positive finite number of
arithmetic steps.  The quantifier over every checkpoint is essential. -/
theorem checkpoints_terminate {H : V → V} {E : V → V → Prop} {K : V}
    (hw : IsWellFoundedOn E K)
    (hprogress : ∀ s, s ∈ˢ K → Reaches H s one ∨
      ∃ t, t ∈ˢ K ∧ E t s ∧ Advances H s t) :
    ∀ s, s ∈ˢ K → Reaches H s one := by
  intro s hs
  apply hw.induction (fun x => Reaches H x one) _ hs
  intro x hx ih
  rcases hprogress x hx with ht | ⟨y, hy, hyx, hxy⟩
  · exact ht
  · exact reaches_trans (advances_reaches hxy) (ih y hy hyx)

/-- Coverage is an independent finite-reachability hypothesis.  Combined
with total finite checkpoint progress and a well-founded checkpoint order,
it proves termination from every internal positive start. -/
theorem checkpoint_transfer {H : V → V} {E : V → V → Prop} {K : V}
    (hw : IsWellFoundedOn E K)
    (hcoverage : ∀ n, Positive n → Reaches H n one ∨
      ∃ s, s ∈ˢ K ∧ Reaches H n s)
    (hprogress : ∀ s, s ∈ˢ K → Reaches H s one ∨
      ∃ t, t ∈ˢ K ∧ E t s ∧ Advances H s t) :
    TerminatesEverywhere H := by
  intro n hn
  rcases hcoverage n hn with h | ⟨s, hs, hns⟩
  · exact h
  · exact reaches_trans hns (checkpoints_terminate hw hprogress s hs)

/-- The complete ordinal-certificate interface.  All three nontrivial
obligations remain visible: a total internal rank graph, universal coverage,
and universal finite progress to a lower rank or to one. -/
theorem checkpoint_transfer_from_ordinal {H : V → V} {K rho a : V}
    (ha : IsOrdinal a) (hrho : IsFunctionFrom rho K a)
    (hcoverage : ∀ n, Positive n → Reaches H n one ∨
      ∃ s, s ∈ˢ K ∧ Reaches H n s)
    (hprogress : ∀ s, s ∈ˢ K → Reaches H s one ∨
      ∃ t, t ∈ˢ K ∧ value rho t ∈ˢ value rho s ∧ Advances H s t) :
    TerminatesEverywhere H := by
  let E := fun t s : V => value rho t ∈ˢ value rho s
  have hw : IsWellFoundedOn E K :=
    internalRanking_wellFounded ha hrho (fun _ _ _ _ h => h)
  exact checkpoint_transfer hw hcoverage hprogress

end CollatzOrdinal

#print axioms CollatzOrdinal.internalRanking_wellFounded
#print axioms CollatzOrdinal.checkpoint_transfer_from_ordinal
