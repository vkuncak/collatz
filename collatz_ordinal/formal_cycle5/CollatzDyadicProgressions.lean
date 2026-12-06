import CollatzDyadicArithmetic

/-!
# Internal dyadic progression guards and class-wide descent

The progression n = m + 2^d*t is represented entirely inside omega.
Finite iteration consumes dyadic depth one unit at a time.  All parity
guards before the remaining depth are therefore inherited from m.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

def DyadicProgression (m depth n : V) : Prop :=
  ∃ t, t ∈ˢ (omega : V) ∧ n = ordinalAdd m (ordinalMul (ordinalPower two depth) t)

theorem dyadicProgression_refl (m depth : V) : DyadicProgression m depth m := by
  refine ⟨empty, empty_mem_omega, ?_⟩
  rw [ordinalMul_zero, ordinalAdd_zero]

theorem dyadicProgression_mem_omega {m depth n : V}
    (hm : m ∈ˢ (omega : V)) (hd : depth ∈ˢ (omega : V))
    (hprog : DyadicProgression m depth n) : n ∈ˢ (omega : V) := by
  obtain ⟨t, ht, rfl⟩ := hprog
  exact ordinalAdd_mem_omega hm
    (ordinalMul_mem_omega (ordinalPower_mem_omega two_mem_omega hd) ht)

theorem dyadicProgression_lower_bound {m depth n : V}
    (hm : m ∈ˢ (omega : V)) (hd : depth ∈ˢ (omega : V))
    (hprog : DyadicProgression m depth n) : m ⊆ˢ n := by
  obtain ⟨t, ht, rfl⟩ := hprog
  exact ordinalAdd_left_subset (ordinal_natural hm)
    (ordinal_natural (ordinalMul_mem_omega (ordinalPower_mem_omega two_mem_omega hd) ht))

theorem dyadicProgression_positive {m depth n : V}
    (hm : Positive m) (hd : depth ∈ˢ (omega : V))
    (hprog : DyadicProgression m depth n) : Positive n := by
  have hmn := dyadicProgression_lower_bound hm.1 hd hprog
  have hz : (empty : V) ∈ˢ m := (ordinal_natural hm.1).zero_mem_iff.mpr hm.2
  exact ⟨dyadicProgression_mem_omega hm.1 hd hprog, ne_empty_of_mem (hmn empty hz)⟩

theorem dyadicProgression_shortcut {m depth n : V}
    (hm : m ∈ˢ (omega : V)) (hd : depth ∈ˢ (omega : V))
    (hprog : DyadicProgression m (vsucc depth) n) :
    DyadicProgression (shortcut m) depth (shortcut n) := by
  obtain ⟨t, ht, rfl⟩ := hprog
  exact shortcut_dyadic_lift_step hm hd ht

/-- After j actual shortcut steps, an increment divisible by 2^(j+d)
has become a nonnegative internal increment divisible by 2^d. -/
theorem iterate_dyadicProgression {j m depth n : V}
    (hj : j ∈ˢ (omega : V)) (hm : Positive m) (hd : depth ∈ˢ (omega : V))
    (hprog : DyadicProgression m (ordinalAdd j depth) n) :
    DyadicProgression (iterate shortcut m j) depth (iterate shortcut n j) := by
  have main : ∀ i, i ∈ˢ (omega : V) → ∀ a b d,
      Positive a → d ∈ˢ (omega : V) → DyadicProgression a (ordinalAdd i d) b →
      DyadicProgression (iterate shortcut a i) d (iterate shortcut b i) := by
    intro i hi
    apply natural_induction (fun i => ∀ a b d,
      Positive a → d ∈ˢ (omega : V) → DyadicProgression a (ordinalAdd i d) b →
      DyadicProgression (iterate shortcut a i) d (iterate shortcut b i)) _ _ hi
    · intro a b d _ hd h
      rw [ordinalAdd_zero_left (ordinal_natural hd)] at h
      simpa only [iterate_zero] using h
    · intro q hq ih a b d ha hd h
      have hindex : ordinalAdd (vsucc q) d = ordinalAdd q (vsucc d) := by
        rw [ordinalAdd_succ_left_finite _ hd, ordinalAdd_succ _ (ordinal_natural hd)]
      rw [hindex] at h
      have hprefix := ih a b (vsucc d) ha (vsucc_mem_omega hd) h
      have hcurrent := iterate_positive shortcut (fun _ hp => shortcut_positive hp) ha hq
      simpa only [iterate_succ shortcut a hq, iterate_succ shortcut b hq] using
        dyadicProgression_shortcut hcurrent.1 hd hprefix
  exact main j hj m n depth hm hd hprog

/-- Every actual parity before the available dyadic depth is preserved.
The strict index bound includes an endpoint parity only when an extra
unit of depth has been supplied. -/
theorem dyadicProgression_prefix_parity {m depth n i : V}
    (hm : Positive m) (hd : depth ∈ˢ (omega : V))
    (hprog : DyadicProgression m depth n) (hi : i ∈ˢ depth) :
    Even (iterate shortcut n i) ↔ Even (iterate shortcut m i) := by
  have hiw := omega_transitive depth i hd hi
  have hsi := vsucc_mem_omega hiw
  have hsid : vsucc i ⊆ˢ depth := (ordinal_natural hd).succ_subset_iff.mpr hi
  obtain ⟨r, hr, he⟩ := finite_add_remainder hsi hd hsid
  have hindex : ordinalAdd i (vsucc r) = depth := by
    rw [ordinalAdd_succ _ (ordinal_natural hr), ← ordinalAdd_succ_left_finite i hr]
    exact he
  have hstart : DyadicProgression m (ordinalAdd i (vsucc r)) n := hindex.symm ▸ hprog
  obtain ⟨u, hu, heq⟩ := iterate_dyadicProgression hiw hm (vsucc_mem_omega hr) hstart
  rw [heq]
  exact even_add_dyadic_succ_iff
    (iterate_positive shortcut (fun _ hp => shortcut_positive hp) hm hiw).1 hr hu

/-- The representative's complete finite semantic guard transfers to
every member of the progression when word length <= dyadic depth. -/
theorem dyadicProgression_guarded_word {word length m depth n : V}
    (hm : Positive m) (hd : depth ∈ˢ (omega : V))
    (hkd : length ⊆ˢ depth) (hguard : GuardedParityWord word length m)
    (hprog : DyadicProgression m depth n) : GuardedParityWord word length n := by
  refine ⟨hguard.1, ?_⟩
  intro i hi
  have hparity := dyadicProgression_prefix_parity hm hd hprog (hkd i hi)
  exact (hguard.2 i hi).trans hparity.symm

theorem dyadicProgression_affine_equation {word length m depth n : V}
    (hk : length ∈ˢ (omega : V)) (hm : Positive m) (hd : depth ∈ˢ (omega : V))
    (hkd : length ⊆ˢ depth) (hguard : GuardedParityWord word length m)
    (hprog : DyadicProgression m depth n) :
    AffineEquation (wordMultiplier word length length) (wordOffset word length length)
      (ordinalPower two length) n (iterate shortcut n length) :=
  parity_word_affine_equation hk (dyadicProgression_positive hm hd hprog)
    (dyadicProgression_guarded_word hm hd hkd hguard hprog)

/-- A single representative's guards and strict threshold certify every
positive dyadic lift.  No per-input semantic guard is assumed. -/
theorem dyadicProgression_descent {word length m depth n : V}
    (hk : length ∈ˢ (omega : V)) (hm : Positive m) (hd : depth ∈ˢ (omega : V))
    (hkd : length ⊆ˢ depth) (hguard : GuardedParityWord word length m)
    (hbase : affineNumerator (wordMultiplier word length length)
      (wordOffset word length length) m ∈ˢ ordinalMul (ordinalPower two length) m)
    (hprog : DyadicProgression m depth n) : iterate shortcut n length ∈ˢ n := by
  have hc := wordCoefficients_mem_omega word hk (self_mem_vsucc length)
  have hn := dyadicProgression_positive hm hd hprog
  have hx := iterate_positive shortcut (fun _ hp => shortcut_positive hp) hn hk
  exact affine_descent_sound hc.1 hc.2 (ordinalPower_mem_omega two_mem_omega hk)
    hm.1 hn.1 hx.1 (dyadicProgression_lower_bound hm.1 hd hprog) hbase
    (dyadicProgression_affine_equation hk hm hd hkd hguard hprog)

theorem dyadicProgression_firstDescent_on_class {word length m depth : V}
    (hk : length ∈ˢ (omega : V)) (hk0 : length ≠ empty)
    (hm : Positive m) (hd : depth ∈ˢ (omega : V))
    (hkd : length ⊆ˢ depth) (hguard : GuardedParityWord word length m)
    (hbase : affineNumerator (wordMultiplier word length length)
      (wordOffset word length length) m ∈ˢ ordinalMul (ordinalPower two length) m) :
    ∀ n, DyadicProgression m depth n →
      ∃ j, j ∈ˢ (omega : V) ∧ j ≠ empty ∧ iterate shortcut n j ∈ˢ n := by
  intro n hprog
  exact ⟨length, hk, hk0, dyadicProgression_descent hk hm hd hkd hguard hbase hprog⟩

/-- For a word that actually matches the representative, the strict
affine threshold is equivalent to that representative's finite descent. -/
theorem guarded_word_threshold_iff_descent {word length m : V}
    (hk : length ∈ˢ (omega : V)) (hm : Positive m)
    (hguard : GuardedParityWord word length m) :
    (affineNumerator (wordMultiplier word length length)
      (wordOffset word length length) m ∈ˢ ordinalMul (ordinalPower two length) m) ↔
      iterate shortcut m length ∈ˢ m := by
  constructor
  · intro hbase
    exact dyadicProgression_descent hk hm hk (fun _ h => h) hguard hbase
      (dyadicProgression_refl m length)
  · intro hdescent
    have hD := ordinalPower_mem_omega two_mem_omega hk
    have hD0 := ordinalPower_ne_zero (ordinal_natural two_mem_omega) two_ne_zero
      (ordinal_natural hk)
    have hmul := ordinalMul_strictMono (ordinal_natural hD) hD0
      (ordinal_natural hm.1) hdescent
    have he := parity_word_affine_equation hk hm hguard
    change ordinalMul (ordinalPower two length) (iterate shortcut m length) =
      affineNumerator (wordMultiplier word length length) (wordOffset word length length) m at he
    rw [he] at hmul
    exact hmul

/-- Every known finite descent of one representative extends uniformly
to every sufficiently deep positive dyadic lift of that representative. -/
theorem dyadicProgression_descent_of_representative {length m depth n : V}
    (hk : length ∈ˢ (omega : V)) (hm : Positive m) (hd : depth ∈ˢ (omega : V))
    (hkd : length ⊆ˢ depth) (hdescent : iterate shortcut m length ∈ˢ m)
    (hprog : DyadicProgression m depth n) : iterate shortcut n length ∈ˢ n := by
  have hguard := actualParityWord_guarded m length
  have hbase := (guarded_word_threshold_iff_descent hk hm hguard).mpr hdescent
  exact dyadicProgression_descent hk hm hd hkd hguard hbase hprog

end CollatzOrdinal

#print axioms CollatzOrdinal.iterate_dyadicProgression
#print axioms CollatzOrdinal.dyadicProgression_guarded_word
#print axioms CollatzOrdinal.dyadicProgression_firstDescent_on_class
#print axioms CollatzOrdinal.dyadicProgression_descent_of_representative
