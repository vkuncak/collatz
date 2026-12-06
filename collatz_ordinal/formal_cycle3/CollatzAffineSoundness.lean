import CollatzArithmetic

/-!
# Internal soundness of affine descent and composition

All coefficients, representatives, inputs, outputs, and iteration indices
are internal finite ordinals.  This module checks the arithmetic endpoint
criterion and original-target composition.  Parity-word evaluation and the
construction of a least eligible residue representative remain separate
obligations; an exact affine equation and its lower-bound guard are explicit
premises here.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

noncomputable def affineNumerator (A b n : V) : V :=
  ordinalAdd (ordinalMul A n) b

def AffineEquation (A b d n x : V) : Prop :=
  ordinalMul d x = affineNumerator A b n

/-- A finite remainder witnesses n=m+t whenever m<=n.  Its finiteness is
proved internally, using t<=m+t=n and transitivity of omega. -/
theorem finite_add_remainder {m n : V} (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) :
    ∃ t, t ∈ˢ (omega : V) ∧ ordinalAdd m t = n := by
  obtain ⟨t, htO, he, _⟩ := ordinalAdd_remainder
    (ordinal_natural hm) (ordinal_natural hn) hmn
  have htn : t ⊆ˢ n := he ▸ ordinalAdd_right_subset (ordinal_natural hm) htO
  have ht : t ∈ˢ (omega : V) := by
    rcases (htO.subset_iff (ordinal_natural hn)).mp htn with h | h
    · exact h.symm ▸ hn
    · exact omega_transitive n t hn h
  exact ⟨t, ht, he⟩

/-- The strict base inequality itself forces the multiplier to be below
the denominator.  No subtraction or division operation is needed. -/
theorem affine_threshold_implies_contraction {A b d m : V}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (hbase : affineNumerator A b m ∈ˢ ordinalMul d m) : A ∈ˢ d := by
  have hAO := ordinal_natural hA
  have hdO := ordinal_natural hd
  have hmO := ordinal_natural hm
  have hbO := ordinal_natural hb
  have contradict : d ⊆ˢ A → False := by
    intro hle
    have hmul := ordinalMul_mono_left hdO hAO hmO hle
    have hadd := ordinalAdd_left_subset (ordinal_mul hAO hmO) hbO
    exact (ordinal_add (ordinal_mul hAO hmO) hbO).not_mem_self
      (hadd _ (hmul _ hbase))
  rcases hAO.trichotomy hdO with h | h | h
  · exact h
  · exact (contradict (h.symm ▸ Subset.refl A)).elim
  · exact (contradict (hAO.subset_of_mem h)).elim

/-- An affine strict threshold valid at m remains valid at every n>=m
when the multiplier is at most the denominator.  Finiteness is essential
to the commuting of the finite addends used in the proof. -/
theorem affine_threshold_monotone {A b d m n : V}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) (hAd : A ⊆ˢ d) (hmn : m ⊆ˢ n)
    (hbase : affineNumerator A b m ∈ˢ ordinalMul d m) :
    affineNumerator A b n ∈ˢ ordinalMul d n := by
  obtain ⟨t, ht, hmt⟩ := finite_add_remainder hm hn hmn
  have hAO := ordinal_natural hA
  have hdO := ordinal_natural hd
  have hmO := ordinal_natural hm
  have htO := ordinal_natural ht
  have hbO := ordinal_natural hb
  have hAm := ordinalMul_mem_omega hA hm
  have hAt := ordinalMul_mem_omega hA ht
  have hdm := ordinalMul_mem_omega hd hm
  have hdt := ordinalMul_mem_omega hd ht
  have hsmall := ordinalAdd_strictMono_left_finite
    (ordinalAdd_mem_omega hAm hb) hdm hAt hbase
  have hlarge := ordinalAdd_mono_right (ordinal_natural hdm)
    (ordinal_natural hAt) (ordinal_natural hdt)
    (ordinalMul_mono_left hAO hdO htO hAd)
  unfold affineNumerator
  rw [← hmt, ordinalMul_add hAO hmO htO, ordinalMul_add hdO hmO htO,
    ← ordinalAdd_assoc (ordinal_natural hAm) (ordinal_natural hAt) hbO,
    ordinalAdd_comm_finite hAt hb,
    ordinalAdd_assoc (ordinal_natural hAm) hbO (ordinal_natural hAt)]
  exact hlarge _ hsmall

theorem finite_mul_lt_implies_right_lt {d x n : V}
    (hd : d ∈ˢ (omega : V)) (hx : x ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V))
    (hprod : ordinalMul d x ∈ˢ ordinalMul d n) : x ∈ˢ n := by
  have hdO := ordinal_natural hd
  have hxO := ordinal_natural hx
  have hnO := ordinal_natural hn
  rcases hxO.trichotomy hnO with h | h | h
  · exact h
  · rw [h] at hprod
    exact ((ordinal_mul hdO hnO).not_mem_self hprod).elim
  · have hle := ordinalMul_mono_right hdO hnO hxO (hxO.subset_of_mem h)
    exact ((ordinal_mul hdO hxO).not_mem_self (hle _ hprod)).elim

/-- Subtraction-free soundness of the affine descent test.  The hypothesis
A*m+b<d*m already implies A<d; all inputs n>=m with the exact affine equation
d*x=A*n+b therefore have x<n. -/
theorem affine_descent_sound {A b d m n x : V}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) (hx : x ∈ˢ (omega : V))
    (hmn : m ⊆ˢ n)
    (hbase : affineNumerator A b m ∈ˢ ordinalMul d m)
    (heq : AffineEquation A b d n x) : x ∈ˢ n := by
  apply finite_mul_lt_implies_right_lt hd hx hn
  rw [heq]
  exact affine_threshold_monotone hA hb hd hm hn
    ((ordinal_natural hd).subset_of_mem
      (affine_threshold_implies_contraction hA hb hd hm hbase)) hmn hbase

/-- Equality at the endpoint is not descent.  This cancellation theorem
records the strict boundary without converting to external numerals. -/
theorem affine_equal_endpoint {d x n : V}
    (hd : d ∈ˢ (omega : V)) (hd0 : d ≠ empty)
    (hx : x ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (heq : ordinalMul d x = ordinalMul d n) : x = n :=
  ordinalMul_left_cancel_finite hd hd0 hx hn heq

/-- Class-wide soundness, with the eligibility predicate and lower bound
explicit.  Constructing that predicate and proving the bound are separate
from this theorem; minimality of m is stronger than what this proof needs. -/
theorem affine_class_descent {A b d m : V} {eligible : V → Prop} {output : V → V}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (hbase : affineNumerator A b m ∈ˢ ordinalMul d m)
    (hlower : ∀ n, Positive n → eligible n → m ⊆ˢ n)
    (houtput : ∀ n, Positive n → eligible n → output n ∈ˢ (omega : V))
    (hformula : ∀ n, Positive n → eligible n → AffineEquation A b d n (output n)) :
    ∀ n, Positive n → eligible n → output n ∈ˢ n := by
  intro n hn he
  exact affine_descent_sound hA hb hd hm hn.1 (houtput n hn he)
    (hlower n hn he) hbase (hformula n hn he)

/-- The arithmetic bridge for a fixed actual shortcut iterate.  The
parity-word iterate identity remains a visible hypothesis. -/
theorem shortcut_affine_class_descent {A b d m k : V} {eligible : V → Prop}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (hk : k ∈ˢ (omega : V))
    (hbase : affineNumerator A b m ∈ˢ ordinalMul d m)
    (hlower : ∀ n, Positive n → eligible n → m ⊆ˢ n)
    (hformula : ∀ n, Positive n → eligible n →
      AffineEquation A b d n (iterate shortcut n k)) :
    ∀ n, Positive n → eligible n → iterate shortcut n k ∈ˢ n := by
  apply affine_class_descent hA hb hd hm hbase hlower _ hformula
  intro n hn _
  exact (iterate_positive shortcut (fun _ h => shortcut_positive h) hn hk).1

theorem shortcut_affine_firstDescent_on_class {A b d m k : V} {eligible : V → Prop}
    (hA : A ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (hk : k ∈ˢ (omega : V)) (hk0 : k ≠ empty)
    (hbase : affineNumerator A b m ∈ˢ ordinalMul d m)
    (hlower : ∀ n, Positive n → eligible n → m ⊆ˢ n)
    (hformula : ∀ n, Positive n → eligible n →
      AffineEquation A b d n (iterate shortcut n k)) :
    ∀ n, Positive n → eligible n →
      ∃ j, j ∈ˢ (omega : V) ∧ j ≠ empty ∧ iterate shortcut n j ∈ˢ n := by
  intro n hn he
  exact ⟨k, hk, hk0, shortcut_affine_class_descent hA hb hd hm hk hbase hlower hformula n hn he⟩

end CollatzOrdinal

#print axioms CollatzOrdinal.affine_threshold_monotone
#print axioms CollatzOrdinal.affine_descent_sound
#print axioms CollatzOrdinal.affine_class_descent
#print axioms CollatzOrdinal.shortcut_affine_firstDescent_on_class
