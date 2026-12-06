import CollatzBoundedCallRanks
import CollatzAffineSoundness

/-!
# An internal squared-input bound from closed-phase identities

Assume positive finite h,a, a finite input n>=2, and
succ(n)=2^h*a.  Every finite y with succ(2*y)<=3^h*a satisfies y<n*n.
The closed-phase identities are explicit hypotheses; this module does
not extract a maximal odd/even phase from a Collatz execution.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem finite_square_product {a b : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    ordinalMul (ordinalMul a b) (ordinalMul a b) =
      ordinalMul (ordinalMul a a) (ordinalMul b b) := by
  rw [← ordinalMul_assoc (ordinal_natural ha) (ordinal_natural hb)
    (ordinal_mul (ordinal_natural ha) (ordinal_natural hb)),
    ordinalMul_left_comm_finite hb ha hb,
    ordinalMul_assoc (ordinal_natural ha) (ordinal_natural ha)
      (ordinal_mul (ordinal_natural hb) (ordinal_natural hb))]

theorem finite_square_power {a h : V}
    (ha : a ∈ˢ (omega : V)) (hh : h ∈ˢ (omega : V)) :
    ordinalPower (ordinalMul a a) h =
      ordinalMul (ordinalPower a h) (ordinalPower a h) := by
  rw [← ordinalPower_two (ordinal_natural ha)]
  change ordinalPower (ordinalPower a two) h =
    ordinalMul (ordinalPower a h) (ordinalPower a h)
  rw [ordinalPower_power (ordinal_natural ha) (ordinal_natural two_mem_omega) (ordinal_natural hh),
    ← ordinalPower_two (ordinal_power (ordinal_natural ha) (ordinal_natural hh))]
  change ordinalPower a (ordinalMul two h) = ordinalPower (ordinalPower a h) two
  rw [ordinalPower_power (ordinal_natural ha) (ordinal_natural hh) (ordinal_natural two_mem_omega),
    ordinalMul_comm_finite two_mem_omega hh]

theorem three_lt_square_two : (three : V) ∈ˢ ordinalMul two two := by
  have hfour : ordinalMul (two : V) two = vsucc three := by
    change ordinalMul two (vsucc one) = vsucc (vsucc two)
    rw [two_mul_succ positive_one.1]
    change vsucc (vsucc (ordinalMul two (vsucc empty))) = vsucc (vsucc two)
    rw [ordinalMul_one (ordinal_natural two_mem_omega)]
  rw [hfour]
  exact self_mem_vsucc three

theorem three_power_lt_square_two_power {h : V} (hh : Positive h) :
    ordinalPower three h ∈ˢ ordinalMul (ordinalPower two h) (ordinalPower two h) := by
  have hthree : Positive (three : V) :=
    ⟨three_mem_omega, ne_empty_of_mem (self_mem_vsucc two)⟩
  have h := finite_power_strict_base hthree (ordinalMul_mem_omega two_mem_omega two_mem_omega)
    hh three_lt_square_two
  rw [finite_square_power two_mem_omega hh.1] at h
  exact h

theorem positive_phase_factor_lt_square {h a : V} (hh : Positive h) (ha : Positive a) :
    ordinalMul (ordinalPower three h) a ∈ˢ
      ordinalMul (ordinalMul (ordinalPower two h) a) (ordinalMul (ordinalPower two h) a) := by
  have hP := ordinalPower_mem_omega two_mem_omega hh.1
  have hP2 := ordinalMul_mem_omega hP hP
  have hQ := ordinalPower_mem_omega three_mem_omega hh.1
  have hlt := ordinalMul_strictMono (ordinal_natural ha.1) ha.2 (ordinal_natural hP2)
    (three_power_lt_square_two_power hh)
  rw [ordinalMul_comm_finite ha.1 hQ, ordinalMul_comm_finite ha.1 hP2] at hlt
  have hbound := ordinalMul_mono_right (ordinal_natural hP2) (ordinal_natural ha.1)
    (ordinal_natural (ordinalMul_mem_omega ha.1 ha.1))
    (ordinalMul_right_subset (ordinal_natural ha.1) ha.2 (ordinal_natural ha.1))
  rw [finite_square_product hP ha.1]
  exact hbound _ hlt

theorem finite_double_eq_add {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalMul (two : V) n = ordinalAdd n n := by
  rw [ordinalMul_comm_finite two_mem_omega hn]
  exact ordinalMul_two (ordinal_natural hn)

theorem finite_successor_square {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalMul (vsucc n) (vsucc n) =
      vsucc (ordinalAdd (ordinalMul n n) (ordinalMul two n)) := by
  rw [ordinalMul_succ _ (ordinal_natural hn), ordinalMul_succ_left_finite hn hn,
    ordinalAdd_succ _ (ordinal_natural hn),
    ← ordinalAdd_assoc (ordinal_mul (ordinal_natural hn) (ordinal_natural hn))
      (ordinal_natural hn) (ordinal_natural hn), finite_double_eq_add hn]

theorem successor_square_bound {n : V}
    (hn : n ∈ˢ (omega : V)) (hn2 : (two : V) ⊆ˢ n) :
    ordinalMul (vsucc n) (vsucc n) ⊆ˢ vsucc (ordinalMul two (ordinalMul n n)) := by
  have hNN := ordinalMul_mem_omega hn hn
  have h2n := ordinalMul_mem_omega two_mem_omega hn
  have h2nBound := ordinalMul_mono_left (ordinal_natural two_mem_omega) (ordinal_natural hn)
    (ordinal_natural hn) hn2
  have hsum := ordinalAdd_mono_right (ordinal_natural hNN) (ordinal_natural h2n)
    (ordinal_natural hNN) h2nBound
  have hsucc := ordinalAdd_mono_left
    (ordinal_natural (ordinalAdd_mem_omega hNN h2n))
    (ordinal_natural (ordinalAdd_mem_omega hNN hNN)) (ordinal_natural (positive_one (V := V)).1) hsum
  rw [finite_successor_square hn, finite_double_eq_add hNN]
  simpa only [one, ordinalAdd_one] using hsucc

theorem ordinal_successor_lt_cancel {a b : V}
    (hb : IsOrdinal b) (h : vsucc a ∈ˢ vsucc b) : a ∈ˢ b := by
  have hs : vsucc a ⊆ˢ b := by
    rcases mem_vsucc.mp h with hlt | he
    · exact hb.subset_of_mem hlt
    · exact he ▸ Subset.refl (vsucc a)
  exact hs a (self_mem_vsucc a)

/-- Conditional closed-phase bridge.  The input factorization and the
post-even endpoint inequality are supplied, not extracted from an orbit. -/
theorem closedPhase_endpoint_lt_square {h a n y : V}
    (hh : Positive h) (ha : Positive a)
    (hn : n ∈ˢ (omega : V)) (hn2 : (two : V) ⊆ˢ n)
    (hy : y ∈ˢ (omega : V))
    (hinput : vsucc n = ordinalMul (ordinalPower two h) a)
    (houtput : vsucc (ordinalMul two y) ⊆ˢ ordinalMul (ordinalPower three h) a) :
    y ∈ˢ ordinalMul n n := by
  have hfactor := positive_phase_factor_lt_square hh ha
  rw [← hinput] at hfactor
  have hQ := ordinalMul_mem_omega (ordinalPower_mem_omega three_mem_omega hh.1) ha.1
  have h2y := ordinalMul_mem_omega two_mem_omega hy
  have hN1 := vsucc_mem_omega hn
  have hsmall := ordinal_subset_then_mem (ordinal_natural h2y).succ (ordinal_natural hQ)
    (ordinal_natural (ordinalMul_mem_omega hN1 hN1)) houtput hfactor
  have hstrict := successor_square_bound hn hn2 _ hsmall
  have hNN := ordinalMul_mem_omega hn hn
  have hprod := ordinal_successor_lt_cancel
    (ordinal_natural (ordinalMul_mem_omega two_mem_omega hNN)) hstrict
  exact finite_mul_lt_implies_right_lt two_mem_omega hy hNN hprod

theorem closedPhase_endpoint_lt_square_from_three {h a n y : V}
    (hh : Positive h) (ha : Positive a)
    (hn : n ∈ˢ (omega : V)) (hn3 : (three : V) ⊆ˢ n)
    (hy : y ∈ˢ (omega : V))
    (hinput : vsucc n = ordinalMul (ordinalPower two h) a)
    (houtput : vsucc (ordinalMul two y) ⊆ˢ ordinalMul (ordinalPower three h) a) :
    y ∈ˢ ordinalMul n n := by
  apply closedPhase_endpoint_lt_square hh ha hn _ hy hinput houtput
  exact Subset.trans ((ordinal_natural three_mem_omega).subset_of_mem (self_mem_vsucc two)) hn3

theorem closedPhase_endpoint_from_exact_identity {h a n y : V}
    (hh : Positive h) (ha : Positive a)
    (hn : n ∈ˢ (omega : V)) (hn2 : (two : V) ⊆ˢ n)
    (hy : y ∈ˢ (omega : V))
    (hinput : vsucc n = ordinalMul (ordinalPower two h) a)
    (houtput : vsucc (ordinalMul two y) = ordinalMul (ordinalPower three h) a) :
    y ∈ˢ ordinalMul n n := by
  exact closedPhase_endpoint_lt_square hh ha hn hn2 hy hinput (houtput ▸ Subset.refl _)

theorem closedPhase_reduced_endpoint_lt_square {h a n y z : V}
    (hh : Positive h) (ha : Positive a)
    (hn : n ∈ˢ (omega : V)) (hn2 : (two : V) ⊆ˢ n)
    (hy : y ∈ˢ (omega : V)) (hz : z ∈ˢ (omega : V)) (hzy : z ⊆ˢ y)
    (hinput : vsucc n = ordinalMul (ordinalPower two h) a)
    (houtput : vsucc (ordinalMul two y) ⊆ˢ ordinalMul (ordinalPower three h) a) :
    z ∈ˢ ordinalMul n n :=
  ordinal_subset_then_mem (ordinal_natural hz) (ordinal_natural hy)
    (ordinal_natural (ordinalMul_mem_omega hn hn)) hzy
    (closedPhase_endpoint_lt_square hh ha hn hn2 hy hinput houtput)

theorem closedPhase_setup_isBoundedCallDependency {level h a n y : V}
    (hl : level ∈ˢ (omega : V)) (hh : Positive h) (ha : Positive a)
    (hn : Positive n) (hn2 : (two : V) ⊆ˢ n) (hy : Positive y)
    (hinput : vsucc n = ordinalMul (ordinalPower two h) a)
    (houtput : vsucc (ordinalMul two y) ⊆ˢ ordinalMul (ordinalPower three h) a) :
    BoundedCallDependency (drainCall (vsucc level) n y) (resolveCall (vsucc level) n) := by
  have hlt := closedPhase_endpoint_lt_square hh ha hn.1 hn2 hy.1 hinput houtput
  exact Or.inr (Or.inl ⟨vsucc level, n, y,
    ⟨vsucc_mem_omega hl, vsucc_ne_empty level⟩, hn, hy,
    (ordinal_natural (ordinalMul_mem_omega hn.1 hn.1)).subset_of_mem hlt, rfl, rfl⟩)

theorem closedPhase_setup_rank_decreases {level h a n y : V}
    (hl : level ∈ˢ (omega : V)) (hh : Positive h) (ha : Positive a)
    (hn : Positive n) (hn2 : (two : V) ⊆ˢ n) (hy : Positive y)
    (hinput : vsucc n = ordinalMul (ordinalPower two h) a)
    (houtput : vsucc (ordinalMul two y) ⊆ˢ ordinalMul (ordinalPower three h) a) :
    boundedCallRank (drainCall (vsucc level) n y) ∈ˢ
      boundedCallRank (resolveCall (vsucc level) n) :=
  boundedCallDependency_rank_decreases
    (closedPhase_setup_isBoundedCallDependency hl hh ha hn hn2 hy hinput houtput)

end CollatzOrdinal
