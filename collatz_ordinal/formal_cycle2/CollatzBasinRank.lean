import CollatzCalibration

/-!
# Exact rank of the terminating basin

For any positive-integer-preserving deterministic map, the stopped relation
on its basin of one is well-founded and its Chapter 2 ordinal rank is exactly
the least hitting time.  All carriers, indices, and graphs are internal sets.
No universal termination hypothesis is used.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem firstHit_unique {H : V → V} {n j k : V}
    (hj : FirstHit H n j) (hk : FirstHit H n k) : j = k := by
  rcases (ordinal_natural hj.1).trichotomy (ordinal_natural hk.1) with h | h | h
  · exact (hk.2.2 j h hj.2.1).elim
  · exact h
  · exact (hj.2.2 k h hk.2.1).elim

theorem firstHit_one (H : V → V) : FirstHit H one empty := by
  refine ⟨empty_mem_omega, iterate_zero H one, ?_⟩
  intro j hj
  exact (not_mem_empty j hj).elim

theorem one_mem_basin (H : V → V) : (one : V) ∈ˢ basin H :=
  mem_basin.mpr ⟨positive_one, reaches_refl H one⟩

theorem basin_next {H : V → V} (hH : ∀ n, Positive n → Positive (H n))
    {n : V} (hn : n ∈ˢ basin H) (hne : n ≠ one) : H n ∈ˢ basin H := by
  obtain ⟨hp, hr⟩ := mem_basin.mp hn
  exact mem_basin.mpr ⟨hH n hp, reaches_after_first_step hr hne⟩

theorem firstHit_prepend {H : V → V} {n k : V}
    (hne : n ≠ one) (hk : FirstHit H (H n) k) : FirstHit H n (vsucc k) := by
  refine ⟨vsucc_mem_omega hk.1, ?_, ?_⟩
  · rw [iterate_succ H n hk.1, ← iterate_shift H n hk.1]
    exact hk.2.1
  · intro j hj he
    by_cases hz : j = empty
    · rw [hz, iterate_zero] at he
      exact hne he
    · have hjw : j ∈ˢ (omega : V) :=
        omega_transitive (vsucc k) j (vsucc_mem_omega hk.1) hj
      obtain ⟨i, hi, rfl⟩ := natural_is_successor hjw hz
      have hik : i ∈ˢ k := by
        rcases mem_vsucc.mp hj with h | h
        · exact (ordinal_natural hk.1).transitive (vsucc i) i h (self_mem_vsucc i)
        · exact h ▸ self_mem_vsucc i
      rw [iterate_succ H n hi, ← iterate_shift H n hi] at he
      exact hk.2.2 i hik he

/-- The chosen value is used only with a proved basin/reachability premise.
Outside the basin the harmless default zero asserts no termination fact. -/
noncomputable def leastTime (H : V → V) (n : V) : V := by
  classical
  exact if h : Reaches H n one then Classical.choose (firstHit_exists h) else empty

theorem leastTime_spec {H : V → V} {n : V} (hn : Reaches H n one) :
    FirstHit H n (leastTime H n) := by
  classical
  unfold leastTime
  rw [dite_eq_left hn]
  exact Classical.choose_spec (firstHit_exists hn)

theorem leastTime_eq_of_firstHit {H : V → V} {n k : V} (hk : FirstHit H n k) :
    leastTime H n = k :=
  firstHit_unique (leastTime_spec ⟨k, hk.1, hk.2.1⟩) hk

theorem leastTime_mem_omega {H : V → V} {n : V} (hn : n ∈ˢ basin H) :
    leastTime H n ∈ˢ (omega : V) :=
  (leastTime_spec (mem_basin.mp hn).2).1

theorem leastTime_one (H : V → V) : leastTime H one = empty :=
  leastTime_eq_of_firstHit (firstHit_one H)

theorem leastTime_successor {H : V → V} (hH : ∀ n, Positive n → Positive (H n))
    {n : V} (hn : n ∈ˢ basin H) (hne : n ≠ one) :
    leastTime H n = vsucc (leastTime H (H n)) := by
  apply leastTime_eq_of_firstHit
  exact firstHit_prepend hne (leastTime_spec (mem_basin.mp (basin_next hH hn hne)).2)

theorem leastTime_edge_decreases {H : V → V} (hH : ∀ n, Positive n → Positive (H n))
    {x y : V} (hx : x ∈ˢ basin H) (hxy : StoppedEdge H y x) :
    leastTime H y ∈ˢ leastTime H x := by
  rw [hxy.2.2, leastTime_successor hH hx hxy.2.1]
  exact self_mem_vsucc _

/-- Well-foundedness is unconditional on the terminating basin.  The
minimal hitting time in any nonempty subset supplies a minimal state. -/
theorem basin_wellFounded (H : V → V) (hH : ∀ n, Positive n → Positive (H n)) :
    IsWellFoundedOn (StoppedEdge H) (basin H) := by
  intro X hX hne
  let A := image (leastTime H) X
  have hA : A ⊆ˢ (omega : V) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    exact leastTime_mem_omega (hX x hx)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨k, hkA, hmin⟩ := ordinal_omega.wellOrder.least A hA
    ⟨leastTime H x, mem_image.mpr ⟨x, hx, rfl⟩⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hkA
  refine ⟨a, ha, ?_⟩
  intro y hy hedge
  have hlt := leastTime_edge_decreases hH (hX a ha) hedge
  rcases hmin (leastTime H y) (mem_image.mpr ⟨y, hy, rfl⟩) with he | hrev
  · exact (ordinal_natural (leastTime_mem_omega (hX a ha))).not_mem_self (he ▸ hlt)
  · exact (ordinal_natural (leastTime_mem_omega (hX a ha))).mem_asymm hlt hrev

noncomputable def hittingTimeGraph (H : V → V) : V :=
  boundedGraph (basin H) omega (leastTime H)

theorem hittingTimeGraph_isFunctionFrom (H : V → V) :
    IsFunctionFrom (hittingTimeGraph H) (basin H) omega :=
  boundedGraph_isFunctionFrom (fun _ hn => leastTime_mem_omega hn)

theorem hittingTimeGraph_value {H : V → V} {n : V} (hn : n ∈ˢ basin H) :
    value (hittingTimeGraph H) n = leastTime H n :=
  value_boundedGraph hn (leastTime_mem_omega hn)

theorem basin_initialSegment_one (H : V → V) :
    initialSegment (StoppedEdge H) (basin H) one = empty := by
  apply eq_empty
  intro y hy
  exact terminal_no_stopped_edge H y (mem_initialSegment.mp hy).2

theorem basin_initialSegment_next {H : V → V} (hH : ∀ n, Positive n → Positive (H n))
    {n : V} (hn : n ∈ˢ basin H) (hne : n ≠ one) :
    initialSegment (StoppedEdge H) (basin H) n = sing (H n) := by
  apply ext
  intro y
  constructor
  · intro hy
    exact mem_sing.mpr (mem_initialSegment.mp hy).2.2.2
  · intro hy
    have he := mem_sing.mp hy
    subst y
    exact mem_initialSegment.mpr ⟨basin_next hH hn hne,
      (mem_basin.mp hn).1, hne, rfl⟩

theorem rankImage_empty (F : V → V) : sUnion (image F empty) = (empty : V) := by
  apply eq_empty
  intro z hz
  obtain ⟨y, hy, _⟩ := mem_sUnion.mp hz
  obtain ⟨x, hx, _⟩ := mem_image.mp hy
  exact not_mem_empty x hx

theorem rankImage_singleton (F : V → V) (x : V) :
    sUnion (image F (sing x)) = F x := by
  have him : image F (sing x) = sing (F x) := by
    apply ext
    intro y
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      rw [mem_sing.mp ha]
      exact mem_sing.mpr rfl
    · intro hy
      exact mem_image.mpr ⟨x, mem_sing.mpr rfl, mem_sing.mp hy⟩
  rw [him, sUnion_sing]

/-- The least-hitting-time graph satisfies the exact successor-supremum
rank equation, not merely an inequality along edges. -/
theorem hittingTimeGraph_isRankFunction (H : V → V)
    (hH : ∀ n, Positive n → Positive (H n)) :
    IsRankFunction (StoppedEdge H) (basin H) (hittingTimeGraph H) := by
  classical
  have hf := hittingTimeGraph_isFunctionFrom H
  refine ⟨hf.1, hf.2.1, ?_, ?_⟩
  · intro n hn
    rw [hittingTimeGraph_value hn]
    exact ordinal_natural (leastTime_mem_omega hn)
  · intro n hn
    by_cases he : n = one
    · subst n
      rw [hittingTimeGraph_value hn, leastTime_one, basin_initialSegment_one, rankImage_empty]
    · rw [hittingTimeGraph_value hn, leastTime_successor hH hn he,
        basin_initialSegment_next hH hn he, rankImage_singleton,
        hittingTimeGraph_value (basin_next hH hn he)]

theorem basin_rank_eq_hittingTimeGraph (H : V → V)
    (hH : ∀ n, Positive n → Positive (H n))
    (hw : IsWellFoundedOn (StoppedEdge H) (basin H)) :
    wellFoundedRank (StoppedEdge H) hw = hittingTimeGraph H :=
  rank_function_unique hw (wellFoundedRank_isRankFunction (StoppedEdge H) hw)
    (hittingTimeGraph_isRankFunction H hH)

theorem basin_rank_value (H : V → V)
    (hH : ∀ n, Positive n → Positive (H n))
    (hw : IsWellFoundedOn (StoppedEdge H) (basin H)) {n : V} (hn : n ∈ˢ basin H) :
    value (wellFoundedRank (StoppedEdge H) hw) n = leastTime H n := by
  rw [basin_rank_eq_hittingTimeGraph H hH hw, hittingTimeGraph_value hn]

theorem basin_height_subset_omega (H : V → V)
    (hH : ∀ n, Positive n → Positive (H n))
    (hw : IsWellFoundedOn (StoppedEdge H) (basin H)) :
    wellFoundedHeight (StoppedEdge H) hw ⊆ˢ (omega : V) := by
  unfold wellFoundedHeight
  rw [basin_rank_eq_hittingTimeGraph H hH hw]
  exact (hittingTimeGraph_isFunctionFrom H).2.2

theorem power_two_mem_ordinary_basin {k : V} (hk : k ∈ˢ (omega : V)) :
    ordinalPower (two : V) k ∈ˢ basin ordinary :=
  mem_basin.mpr ⟨power_two_positive hk,
    k, hk, (ordinary_power_two_firstHit hk).2.1⟩

theorem ordinary_leastTime_power_two {k : V} (hk : k ∈ˢ (omega : V)) :
    leastTime ordinary (ordinalPower (two : V) k) = k :=
  leastTime_eq_of_firstHit (ordinary_power_two_firstHit hk)

theorem ordinary_hittingTimeGraph_range :
    ran (hittingTimeGraph (ordinary : V → V)) = omega := by
  apply Subset.antisymm (hittingTimeGraph_isFunctionFrom ordinary).2.2
  intro k hk
  have hp := power_two_mem_ordinary_basin hk
  have hf := hittingTimeGraph_isFunctionFrom (ordinary : V → V)
  have hm := value_mem_ran hf.1 (hf.2.1.symm ▸ hp)
  rw [hittingTimeGraph_value hp, ordinary_leastTime_power_two hk] at hm
  exact hm

/-- The original stopped ordinary Collatz basin has exact ordinal height
omega, unconditionally.  This does not assert that the basin is all inputs. -/
theorem ordinary_basin_height
    (hw : IsWellFoundedOn (StoppedEdge (ordinary : V → V)) (basin ordinary)) :
    wellFoundedHeight (StoppedEdge ordinary) hw = omega := by
  unfold wellFoundedHeight
  rw [basin_rank_eq_hittingTimeGraph ordinary (fun _ hn => ordinary_positive hn) hw,
    ordinary_hittingTimeGraph_range]

theorem ordinary_basin_rank_power_two
    (hw : IsWellFoundedOn (StoppedEdge (ordinary : V → V)) (basin ordinary))
    {k : V} (hk : k ∈ˢ (omega : V)) :
    value (wellFoundedRank (StoppedEdge ordinary) hw) (ordinalPower two k) = k := by
  rw [basin_rank_value ordinary (fun _ hn => ordinary_positive hn) hw
      (power_two_mem_ordinary_basin hk), ordinary_leastTime_power_two hk]

noncomputable def ordinaryBasinRank : V :=
  wellFoundedRank (StoppedEdge ordinary)
    (basin_wellFounded ordinary (fun _ hn => ordinary_positive hn))

noncomputable def ordinaryBasinHeight : V :=
  wellFoundedHeight (StoppedEdge ordinary)
    (basin_wellFounded ordinary (fun _ hn => ordinary_positive hn))

/-- This named exact-height theorem has no well-foundedness or termination
hypothesis: the required basin well-foundedness is supplied by its proof. -/
theorem ordinaryBasinHeight_eq_omega : (ordinaryBasinHeight : V) = omega :=
  ordinary_basin_height _

theorem ordinaryBasinRank_eq_hittingTimeGraph :
    (ordinaryBasinRank : V) = hittingTimeGraph ordinary :=
  basin_rank_eq_hittingTimeGraph ordinary (fun _ hn => ordinary_positive hn) _

theorem ordinaryBasinRank_one : value (ordinaryBasinRank : V) one = empty := by
  rw [ordinaryBasinRank_eq_hittingTimeGraph,
    hittingTimeGraph_value (one_mem_basin ordinary), leastTime_one]

theorem ordinaryBasinRank_successor {n : V} (hn : n ∈ˢ basin ordinary) (hne : n ≠ one) :
    value (ordinaryBasinRank : V) n = vsucc (value ordinaryBasinRank (ordinary n)) := by
  rw [ordinaryBasinRank_eq_hittingTimeGraph, hittingTimeGraph_value hn,
    hittingTimeGraph_value (basin_next (fun _ hp => ordinary_positive hp) hn hne)]
  exact leastTime_successor (fun _ hp => ordinary_positive hp) hn hne

theorem ordinaryBasinRank_power_two {k : V} (hk : k ∈ˢ (omega : V)) :
    value (ordinaryBasinRank : V) (ordinalPower two k) = k :=
  ordinary_basin_rank_power_two _ hk

end CollatzOrdinal

#print axioms CollatzOrdinal.basin_wellFounded
#print axioms CollatzOrdinal.hittingTimeGraph_isRankFunction
#print axioms CollatzOrdinal.basin_rank_eq_hittingTimeGraph
#print axioms CollatzOrdinal.ordinary_basin_height
#print axioms CollatzOrdinal.ordinary_basin_rank_power_two
#print axioms CollatzOrdinal.ordinaryBasinHeight_eq_omega
#print axioms CollatzOrdinal.ordinaryBasinRank_successor
