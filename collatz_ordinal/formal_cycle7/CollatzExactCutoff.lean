import CollatzResidueCertificates

/-!
# Exact internal affine cutoffs

Write the denominator as A+delta with delta positive.  Finite division
of b by delta determines the exact strict threshold: A*n+b<(A+delta)*n
if and only if n is at least the successor of that quotient.  This is the
internal subtraction-free form of floor(b/(D-A))+1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem finite_add_lt_iff_right_lt {a b c : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (hc : c ∈ˢ (omega : V)) :
    ordinalAdd a b ∈ˢ ordinalAdd a c ↔ b ∈ˢ c := by
  constructor
  · intro h
    rcases (ordinal_natural hb).trichotomy (ordinal_natural hc) with hlt | he | hgt
    · exact hlt
    · rw [he] at h
      exact ((ordinal_natural (ordinalAdd_mem_omega ha hc)).not_mem_self h).elim
    · have hsub := ordinalAdd_mono_right (ordinal_natural ha) (ordinal_natural hc)
        (ordinal_natural hb) ((ordinal_natural hb).subset_of_mem hgt)
      exact ((ordinal_natural (ordinalAdd_mem_omega ha hb)).not_mem_self (hsub _ h)).elim
  · exact ordinalAdd_strictMono (ordinal_natural ha) (ordinal_natural hc)

theorem finiteQuotient_lt_iff {divisor b n : V}
    (hd : divisor ∈ˢ (omega : V)) (hd0 : divisor ≠ empty)
    (hb : b ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    finiteQuotient divisor b ∈ˢ n ↔ b ∈ˢ ordinalMul divisor n := by
  have hs := finiteDivision_spec hd hd0 hb
  have hq := hs.1
  have hquotLower : ordinalMul divisor (finiteQuotient divisor b) ⊆ˢ b := by
    have h := ordinalAdd_left_subset
      (ordinal_natural (ordinalMul_mem_omega hd hq)) ((ordinal_natural hd).mem hs.2.1)
    rw [← hs.2.2.1] at h
    exact h
  constructor
  · intro hqn
    have h := ordinalMul_blocks_ordered (ordinal_natural hd) (ordinal_natural hq)
      (ordinal_natural hn) hqn hs.2.1 ((ordinal_natural hd).zero_mem_iff.mpr hd0)
    rw [ordinalAdd_zero, ← hs.2.2.1] at h
    exact h
  · intro hbn
    rcases (ordinal_natural hq).trichotomy (ordinal_natural hn) with hlt | he | hgt
    · exact hlt
    · have hsub : ordinalMul divisor n ⊆ˢ b := he ▸ hquotLower
      exact ((ordinal_natural hb).not_mem_self (hsub b hbn)).elim
    · have hsub := ordinalMul_mono_right (ordinal_natural hd) (ordinal_natural hn)
        (ordinal_natural hq) ((ordinal_natural hq).subset_of_mem hgt)
      exact ((ordinal_natural hb).not_mem_self (hquotLower b (hsub b hbn))).elim

noncomputable def affineStrictCutoff (delta b : V) : V :=
  vsucc (finiteQuotient delta b)

theorem affineStrictCutoff_positive {delta b : V}
    (hd : delta ∈ˢ (omega : V)) (hd0 : delta ≠ empty)
    (hb : b ∈ˢ (omega : V)) : Positive (affineStrictCutoff delta b) :=
  ⟨vsucc_mem_omega (finiteDivision_spec hd hd0 hb).1, vsucc_ne_empty _⟩

theorem affine_threshold_iff_exact_cutoff {A b delta n : V}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : delta ∈ˢ (omega : V)) (hd0 : delta ≠ empty)
    (hn : n ∈ˢ (omega : V)) :
    affineNumerator A b n ∈ˢ ordinalMul (ordinalAdd A delta) n ↔
      affineStrictCutoff delta b ⊆ˢ n := by
  unfold affineNumerator affineStrictCutoff
  rw [ordinalMul_add_left_finite hA hd hn,
    finite_add_lt_iff_right_lt (ordinalMul_mem_omega hA hn) hb (ordinalMul_mem_omega hd hn)]
  exact (finiteQuotient_lt_iff hd hd0 hb hn).symm.trans
    (ordinal_natural hn).succ_subset_iff.symm

theorem affine_exact_cutoff_sound {A b delta n x : V}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : delta ∈ˢ (omega : V)) (hd0 : delta ≠ empty)
    (hn : n ∈ˢ (omega : V)) (hx : x ∈ˢ (omega : V))
    (heq : AffineEquation A b (ordinalAdd A delta) n x) :
    x ∈ˢ n ↔ affineStrictCutoff delta b ⊆ˢ n := by
  have hD := ordinalAdd_mem_omega hA hd
  have hD0 : ordinalAdd A delta ≠ empty := by
    have hz := (ordinal_natural hd).zero_mem_iff.mpr hd0
    exact ne_empty_of_mem (ordinalAdd_right_subset (ordinal_natural hA) (ordinal_natural hd) _ hz)
  have hiff := affine_threshold_iff_exact_cutoff hA hb hd hd0 hn
  constructor
  · intro hxn
    apply hiff.mp
    have hmul := ordinalMul_strictMono (ordinal_natural hD) hD0 (ordinal_natural hn) hxn
    rw [heq] at hmul
    exact hmul
  · intro hcut
    apply finite_mul_lt_implies_right_lt hD hx hn
    rw [heq]
    exact hiff.mpr hcut

end CollatzOrdinal
