import CollatzResidues

/-!
# Least eligible residue representatives and finite certificate soundness

An encoded cutoff class consists of internal naturals at least the cutoff
with a specified normalized remainder.  Its least member is constructed
using the well-order of omega.  For a dyadic modulus, the entire class is
exactly the nonnegative progression from that least member.  A guarded
word and strict affine inequality checked there therefore imply actual
finite shortcut descent for every eligible input.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

noncomputable def eligibleResidueClass (divisor residue lower : V) : V :=
  sep omega (fun n => lower ⊆ˢ n ∧ finiteRemainder divisor n = residue)

theorem mem_eligibleResidueClass {divisor residue lower n : V} :
    n ∈ˢ eligibleResidueClass divisor residue lower ↔
      n ∈ˢ (omega : V) ∧ lower ⊆ˢ n ∧ finiteRemainder divisor n = residue :=
  mem_sep

theorem eligibleResidueClass_subset_omega (divisor residue lower : V) :
    eligibleResidueClass divisor residue lower ⊆ˢ (omega : V) := by
  intro n hn
  exact (mem_eligibleResidueClass.mp hn).1

theorem eligibleResidueClass_nonempty {divisor residue lower : V}
    (hd : divisor ∈ˢ (omega : V)) (hd0 : divisor ≠ empty)
    (hr : residue ∈ˢ divisor) (hL : lower ∈ˢ (omega : V)) :
    ∃ n, n ∈ˢ eligibleResidueClass divisor residue lower := by
  have hrw := omega_transitive _ _ hd hr
  have hprod := ordinalMul_mem_omega hd hL
  have hn := ordinalAdd_mem_omega hprod hrw
  refine ⟨ordinalAdd (ordinalMul divisor lower) residue, mem_eligibleResidueClass.mpr
    ⟨hn, ?_, ?_⟩⟩
  · exact Subset.trans (ordinalMul_right_subset (ordinal_natural hd) hd0 (ordinal_natural hL))
      (ordinalAdd_left_subset (ordinal_natural hprod) (ordinal_natural hrw))
  · exact (finiteRemainder_eq_iff hd hd0 hn hr).mpr ⟨lower, hL, rfl⟩

theorem leastEligibleResidue_exists {divisor residue lower : V}
    (hd : divisor ∈ˢ (omega : V)) (hd0 : divisor ≠ empty)
    (hr : residue ∈ˢ divisor) (hL : lower ∈ˢ (omega : V)) :
    ∃ m, IsLeastIn (fun a b : V => a ∈ˢ b)
      (eligibleResidueClass divisor residue lower) m :=
  ordinal_omega.wellOrder.least (eligibleResidueClass divisor residue lower)
    (eligibleResidueClass_subset_omega divisor residue lower)
    (eligibleResidueClass_nonempty hd hd0 hr hL)

noncomputable def leastEligibleResidue (divisor residue lower : V) : V := by
  classical
  exact if h : ∃ m, IsLeastIn (fun a b : V => a ∈ˢ b)
      (eligibleResidueClass divisor residue lower) m then Classical.choose h
    else empty

theorem leastEligibleResidue_spec {divisor residue lower : V}
    (hd : divisor ∈ˢ (omega : V)) (hd0 : divisor ≠ empty)
    (hr : residue ∈ˢ divisor) (hL : lower ∈ˢ (omega : V)) :
    IsLeastIn (fun a b : V => a ∈ˢ b) (eligibleResidueClass divisor residue lower)
      (leastEligibleResidue divisor residue lower) := by
  have he := leastEligibleResidue_exists hd hd0 hr hL
  simp only [leastEligibleResidue, dite_eq_left he]
  exact Classical.choose_spec he

theorem leastEligibleResidue_mem_omega {divisor residue lower : V}
    (hd : divisor ∈ˢ (omega : V)) (hd0 : divisor ≠ empty)
    (hr : residue ∈ˢ divisor) (hL : lower ∈ˢ (omega : V)) :
    leastEligibleResidue divisor residue lower ∈ˢ (omega : V) :=
  (mem_eligibleResidueClass.mp (leastEligibleResidue_spec hd hd0 hr hL).1).1

theorem leastEligibleResidue_lower_bound {divisor residue lower n : V}
    (hd : divisor ∈ˢ (omega : V)) (hd0 : divisor ≠ empty)
    (hr : residue ∈ˢ divisor) (hL : lower ∈ˢ (omega : V))
    (hn : n ∈ˢ eligibleResidueClass divisor residue lower) :
    leastEligibleResidue divisor residue lower ⊆ˢ n := by
  have hnw := (mem_eligibleResidueClass.mp hn).1
  rcases (leastEligibleResidue_spec hd hd0 hr hL).2 n hn with he | hlt
  · rw [he]
    exact Subset.refl _
  · exact (ordinal_natural hnw).subset_of_mem hlt

theorem leastEligibleResidue_positive {divisor residue lower : V}
    (hd : divisor ∈ˢ (omega : V)) (hd0 : divisor ≠ empty)
    (hr : residue ∈ˢ divisor) (hL : Positive lower) :
    Positive (leastEligibleResidue divisor residue lower) := by
  have hs := mem_eligibleResidueClass.mp (leastEligibleResidue_spec hd hd0 hr hL.1).1
  have hz : (empty : V) ∈ˢ lower := (ordinal_natural hL.1).zero_mem_iff.mpr hL.2
  exact ⟨hs.1, ne_empty_of_mem (hs.2.1 empty hz)⟩

theorem eligibleDyadicClass_iff_progression {depth residue lower n : V}
    (hd : depth ∈ˢ (omega : V)) (hr : residue ∈ˢ ordinalPower two depth)
    (hL : lower ∈ˢ (omega : V)) :
    n ∈ˢ eligibleResidueClass (ordinalPower two depth) residue lower ↔
      DyadicProgression (leastEligibleResidue (ordinalPower two depth) residue lower) depth n := by
  have hD := ordinalPower_mem_omega two_mem_omega hd
  have hD0 := ordinalPower_ne_zero (ordinal_natural two_mem_omega) two_ne_zero
    (ordinal_natural hd)
  have hs := mem_eligibleResidueClass.mp (leastEligibleResidue_spec hD hD0 hr hL).1
  have hequiv := finiteRemainder_dyadic_iff hd hr hs.1 hs.2.2 (n := n)
  constructor
  · intro hn
    have hp := mem_eligibleResidueClass.mp hn
    exact hequiv.mp ⟨hp.1, leastEligibleResidue_lower_bound hD hD0 hr hL hn, hp.2.2⟩
  · intro hprog
    have hp := hequiv.mpr hprog
    exact mem_eligibleResidueClass.mpr ⟨hp.1, Subset.trans hs.2.1 hp.2.1, hp.2.2⟩

theorem eligibleDyadicClass_guarded_word {word length depth residue lower n : V}
    (hd : depth ∈ˢ (omega : V)) (hr : residue ∈ˢ ordinalPower two depth)
    (hL : Positive lower) (hkd : length ⊆ˢ depth)
    (hguard : GuardedParityWord word length
      (leastEligibleResidue (ordinalPower two depth) residue lower))
    (hn : n ∈ˢ eligibleResidueClass (ordinalPower two depth) residue lower) :
    GuardedParityWord word length n := by
  have hD := ordinalPower_mem_omega two_mem_omega hd
  have hD0 := ordinalPower_ne_zero (ordinal_natural two_mem_omega) two_ne_zero
    (ordinal_natural hd)
  exact dyadicProgression_guarded_word (leastEligibleResidue_positive hD hD0 hr hL)
    hd hkd hguard ((eligibleDyadicClass_iff_progression hd hr hL.1).mp hn)

theorem eligibleDyadicClass_affine_equation {word length depth residue lower n : V}
    (hk : length ∈ˢ (omega : V))
    (hd : depth ∈ˢ (omega : V)) (hr : residue ∈ˢ ordinalPower two depth)
    (hL : Positive lower) (hkd : length ⊆ˢ depth)
    (hguard : GuardedParityWord word length
      (leastEligibleResidue (ordinalPower two depth) residue lower))
    (hn : n ∈ˢ eligibleResidueClass (ordinalPower two depth) residue lower) :
    AffineEquation (wordMultiplier word length length) (wordOffset word length length)
      (ordinalPower two length) n (iterate shortcut n length) := by
  have hD := ordinalPower_mem_omega two_mem_omega hd
  have hD0 := ordinalPower_ne_zero (ordinal_natural two_mem_omega) two_ne_zero
    (ordinal_natural hd)
  exact dyadicProgression_affine_equation hk (leastEligibleResidue_positive hD hD0 hr hL)
    hd hkd hguard ((eligibleDyadicClass_iff_progression hd hr hL.1).mp hn)

theorem eligibleDyadicClass_descent {word length depth residue lower n : V}
    (hk : length ∈ˢ (omega : V))
    (hd : depth ∈ˢ (omega : V)) (hr : residue ∈ˢ ordinalPower two depth)
    (hL : Positive lower) (hkd : length ⊆ˢ depth)
    (hguard : GuardedParityWord word length
      (leastEligibleResidue (ordinalPower two depth) residue lower))
    (hbase : affineNumerator (wordMultiplier word length length) (wordOffset word length length)
      (leastEligibleResidue (ordinalPower two depth) residue lower) ∈ˢ
        ordinalMul (ordinalPower two length)
          (leastEligibleResidue (ordinalPower two depth) residue lower))
    (hn : n ∈ˢ eligibleResidueClass (ordinalPower two depth) residue lower) :
    iterate shortcut n length ∈ˢ n := by
  have hD := ordinalPower_mem_omega two_mem_omega hd
  have hD0 := ordinalPower_ne_zero (ordinal_natural two_mem_omega) two_ne_zero
    (ordinal_natural hd)
  exact dyadicProgression_descent hk (leastEligibleResidue_positive hD hD0 hr hL)
    hd hkd hguard hbase ((eligibleDyadicClass_iff_progression hd hr hL.1).mp hn)

theorem eligibleDyadicClass_descent_of_representative {length depth residue lower n : V}
    (hk : length ∈ˢ (omega : V))
    (hd : depth ∈ˢ (omega : V)) (hr : residue ∈ˢ ordinalPower two depth)
    (hL : Positive lower) (hkd : length ⊆ˢ depth)
    (hdescent : iterate shortcut
      (leastEligibleResidue (ordinalPower two depth) residue lower) length ∈ˢ
        leastEligibleResidue (ordinalPower two depth) residue lower)
    (hn : n ∈ˢ eligibleResidueClass (ordinalPower two depth) residue lower) :
    iterate shortcut n length ∈ˢ n := by
  have hD := ordinalPower_mem_omega two_mem_omega hd
  have hD0 := ordinalPower_ne_zero (ordinal_natural two_mem_omega) two_ne_zero
    (ordinal_natural hd)
  exact dyadicProgression_descent_of_representative hk
    (leastEligibleResidue_positive hD hD0 hr hL) hd hkd hdescent
    ((eligibleDyadicClass_iff_progression hd hr hL.1).mp hn)

def ValidDyadicCertificate (depth residue lower word length : V) : Prop :=
  depth ∈ˢ (omega : V) ∧ residue ∈ˢ ordinalPower two depth ∧ Positive lower ∧
  length ∈ˢ (omega : V) ∧ length ≠ empty ∧ length ⊆ˢ depth ∧
  GuardedParityWord word length (leastEligibleResidue (ordinalPower two depth) residue lower) ∧
  affineNumerator (wordMultiplier word length length) (wordOffset word length length)
    (leastEligibleResidue (ordinalPower two depth) residue lower) ∈ˢ
      ordinalMul (ordinalPower two length)
        (leastEligibleResidue (ordinalPower two depth) residue lower)

theorem validDyadicCertificate_sound {depth residue lower word length : V}
    (hvalid : ValidDyadicCertificate depth residue lower word length) :
    ∀ n, n ∈ˢ eligibleResidueClass (ordinalPower two depth) residue lower →
      Positive n ∧ ∃ j, j ∈ˢ (omega : V) ∧ j ≠ empty ∧ iterate shortcut n j ∈ˢ n := by
  rcases hvalid with ⟨hd, hr, hL, hk, hk0, hkd, hguard, hbase⟩
  intro n hn
  have hs := mem_eligibleResidueClass.mp hn
  have hz : (empty : V) ∈ˢ lower := (ordinal_natural hL.1).zero_mem_iff.mpr hL.2
  exact ⟨⟨hs.1, ne_empty_of_mem (hs.2.1 empty hz)⟩,
    length, hk, hk0, eligibleDyadicClass_descent hk hd hr hL hkd hguard hbase hn⟩

end CollatzOrdinal
