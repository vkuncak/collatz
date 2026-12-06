import CollatzAffineTransport

/-! A concrete accepted family exercises the internal endpoint theorem.
The even branch is proved from the actual internal shortcut definition;
general parity-word and residue evaluation are not assumed complete. -/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem even_affine_base_threshold :
    affineNumerator (one : V) empty two ∈ˢ ordinalMul two two := by
  unfold affineNumerator
  rw [one, ordinalMul_one_left (ordinal_natural two_mem_omega), ordinalAdd_zero]
  have h : ordinalMul (two : V) one ∈ˢ ordinalMul two two :=
    ordinalMul_strictMono (ordinal_natural two_mem_omega) two_ne_zero
    (ordinal_natural two_mem_omega) one_mem_two
  rw [show (one : V) = vsucc empty from rfl,
    ordinalMul_one (ordinal_natural two_mem_omega)] at h
  exact h

theorem even_positive_lower_bound {n : V} (hn : Positive n) (heven : Even n) :
    (two : V) ⊆ˢ n := by
  have hne : n ≠ one := by
    intro he
    exact one_not_even (he ▸ heven)
  exact (ordinal_natural hn.1).succ_subset_iff.mpr
    (one_mem_of_positive_ne_one hn hne)

theorem shortcut_even_affine_equation {n : V} (hn : Positive n) (heven : Even n) :
    AffineEquation one empty two n (shortcut n) := by
  classical
  unfold AffineEquation affineNumerator
  rw [shortcut, ite_eq_left heven, one,
    ordinalMul_one_left (ordinal_natural hn.1), ordinalAdd_zero]
  exact (show n = ordinalMul two (half n) from heven).symm

/-- Every internal positive even input descends in one shortcut step,
proved by instantiating the new affine soundness theorem. -/
theorem even_family_via_affine_soundness {n : V} (hn : Positive n) (heven : Even n) :
    shortcut n ∈ˢ n :=
  affine_descent_sound positive_one.1 empty_mem_omega two_mem_omega two_mem_omega
    hn.1 (shortcut_positive hn).1 (even_positive_lower_bound hn heven)
    even_affine_base_threshold (shortcut_even_affine_equation hn heven)

theorem even_family_firstDescent {n : V} (hn : Positive n) (heven : Even n) :
    ∃ k, k ∈ˢ (omega : V) ∧ k ≠ empty ∧ iterate shortcut n k ∈ˢ n := by
  refine ⟨one, positive_one.1, positive_one.2, ?_⟩
  rw [one, iterate_succ shortcut n empty_mem_omega, iterate_zero]
  exact even_family_via_affine_soundness hn heven

end CollatzOrdinal

#print axioms CollatzOrdinal.even_family_via_affine_soundness
#print axioms CollatzOrdinal.even_family_firstDescent
