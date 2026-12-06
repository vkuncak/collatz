import CollatzDyadicProgressions

/-!
# Internal normalized finite residues

The quotient and remainder are selected from the internal finite division
theorem.  Equal normalized remainders above a representative are exactly
nonnegative finite multiples of the divisor added to that representative.
Every number, exponent, quotient, and remainder belongs to the set omega.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

noncomputable def finiteQuotient (divisor n : V) : V := by
  classical
  exact if h : divisor ∈ˢ (omega : V) ∧ divisor ≠ empty ∧ n ∈ˢ (omega : V) then
    Classical.choose (finiteOrdinal_division h.1 h.2.1 h.2.2)
  else empty

noncomputable def finiteRemainder (divisor n : V) : V := by
  classical
  exact if h : divisor ∈ˢ (omega : V) ∧ divisor ≠ empty ∧ n ∈ˢ (omega : V) then
    Classical.choose (Classical.choose_spec (finiteOrdinal_division h.1 h.2.1 h.2.2))
  else empty

theorem finiteDivision_spec {divisor n : V}
    (hd : divisor ∈ˢ (omega : V)) (hd0 : divisor ≠ empty)
    (hn : n ∈ˢ (omega : V)) :
    finiteQuotient divisor n ∈ˢ (omega : V) ∧
    finiteRemainder divisor n ∈ˢ divisor ∧
    n = ordinalAdd (ordinalMul divisor (finiteQuotient divisor n))
      (finiteRemainder divisor n) ∧
    ∀ q r, q ∈ˢ (omega : V) → r ∈ˢ divisor →
      n = ordinalAdd (ordinalMul divisor q) r →
      q = finiteQuotient divisor n ∧ r = finiteRemainder divisor n := by
  have hvalid : divisor ∈ˢ (omega : V) ∧ divisor ≠ empty ∧ n ∈ˢ (omega : V) :=
    ⟨hd, hd0, hn⟩
  simp only [finiteQuotient, finiteRemainder, dite_eq_left hvalid]
  exact Classical.choose_spec
    (Classical.choose_spec (finiteOrdinal_division hd hd0 hn))

def HasFiniteRemainder (divisor residue n : V) : Prop :=
  ∃ q, q ∈ˢ (omega : V) ∧ n = ordinalAdd (ordinalMul divisor q) residue

theorem finiteRemainder_eq_iff {divisor residue n : V}
    (hd : divisor ∈ˢ (omega : V)) (hd0 : divisor ≠ empty)
    (hn : n ∈ˢ (omega : V)) (hr : residue ∈ˢ divisor) :
    finiteRemainder divisor n = residue ↔ HasFiniteRemainder divisor residue n := by
  have hs := finiteDivision_spec hd hd0 hn
  constructor
  · intro he
    exact ⟨finiteQuotient divisor n, hs.1, he ▸ hs.2.2.1⟩
  · rintro ⟨q, hq, he⟩
    exact (hs.2.2.2 q residue hq hr he).2.symm

theorem sameRemainder_progression {divisor residue m n : V}
    (hd : divisor ∈ˢ (omega : V)) (hd0 : divisor ≠ empty)
    (hr : residue ∈ˢ (omega : V))
    (_hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n)
    (hresm : HasFiniteRemainder divisor residue m)
    (hresn : HasFiniteRemainder divisor residue n) :
    ∃ t, t ∈ˢ (omega : V) ∧ n = ordinalAdd m (ordinalMul divisor t) := by
  obtain ⟨p, hp, hmp⟩ := hresm
  obtain ⟨q, hq, hnq⟩ := hresn
  have hpq : p ⊆ˢ q := by
    rcases (ordinal_natural hp).trichotomy (ordinal_natural hq) with h | h | h
    · exact (ordinal_natural hq).subset_of_mem h
    · exact h ▸ Subset.refl p
    · have hmul := ordinalMul_strictMono (ordinal_natural hd) hd0
        (ordinal_natural hp) h
      have hadd := ordinalAdd_strictMono_left_finite
        (ordinalMul_mem_omega hd hq) (ordinalMul_mem_omega hd hp) hr hmul
      rw [← hnq, ← hmp] at hadd
      exact ((ordinal_natural hn).not_mem_self (hmn n hadd)).elim
  obtain ⟨t, ht, hpt⟩ := finite_add_remainder hp hq hpq
  refine ⟨t, ht, ?_⟩
  have hdp := ordinalMul_mem_omega hd hp
  have hdt := ordinalMul_mem_omega hd ht
  rw [hnq, ← hpt, ordinalMul_add (ordinal_natural hd) (ordinal_natural hp)
    (ordinal_natural ht),
    ← ordinalAdd_assoc (ordinal_natural hdp) (ordinal_natural hdt) (ordinal_natural hr),
    ordinalAdd_comm_finite hdt hr,
    ordinalAdd_assoc (ordinal_natural hdp) (ordinal_natural hr) (ordinal_natural hdt),
    ← hmp]

theorem progression_hasFiniteRemainder {divisor residue m n : V}
    (hd : divisor ∈ˢ (omega : V)) (hr : residue ∈ˢ (omega : V))
    (hresm : HasFiniteRemainder divisor residue m)
    (hprog : ∃ t, t ∈ˢ (omega : V) ∧ n = ordinalAdd m (ordinalMul divisor t)) :
    HasFiniteRemainder divisor residue n := by
  obtain ⟨p, hp, hmp⟩ := hresm
  obtain ⟨t, ht, hnt⟩ := hprog
  refine ⟨ordinalAdd p t, ordinalAdd_mem_omega hp ht, ?_⟩
  have hdp := ordinalMul_mem_omega hd hp
  have hdt := ordinalMul_mem_omega hd ht
  rw [hnt, hmp, ordinalMul_add (ordinal_natural hd) (ordinal_natural hp)
    (ordinal_natural ht),
    ← ordinalAdd_assoc (ordinal_natural hdp) (ordinal_natural hdt) (ordinal_natural hr),
    ordinalAdd_comm_finite hdt hr,
    ordinalAdd_assoc (ordinal_natural hdp) (ordinal_natural hr) (ordinal_natural hdt)]

theorem finiteRemainder_dyadic_iff {depth residue m n : V}
    (hd : depth ∈ˢ (omega : V))
    (hr : residue ∈ˢ ordinalPower two depth)
    (hm : m ∈ˢ (omega : V))
    (hresm : finiteRemainder (ordinalPower two depth) m = residue) :
    (n ∈ˢ (omega : V) ∧ m ⊆ˢ n ∧
      finiteRemainder (ordinalPower two depth) n = residue) ↔
      DyadicProgression m depth n := by
  have hD := ordinalPower_mem_omega two_mem_omega hd
  have hD0 := ordinalPower_ne_zero (ordinal_natural two_mem_omega) two_ne_zero
    (ordinal_natural hd)
  have hrw := omega_transitive _ _ hD hr
  have hmr := (finiteRemainder_eq_iff hD hD0 hm hr).mp hresm
  constructor
  · rintro ⟨hn, hmn, hnr⟩
    exact sameRemainder_progression hD hD0 hrw hm hn hmn hmr
      ((finiteRemainder_eq_iff hD hD0 hn hr).mp hnr)
  · intro hprog
    have hn := dyadicProgression_mem_omega hm hd hprog
    exact ⟨hn, dyadicProgression_lower_bound hm hd hprog,
      (finiteRemainder_eq_iff hD hD0 hn hr).mpr
        (progression_hasFiniteRemainder hD hrw hmr hprog)⟩

end CollatzOrdinal
