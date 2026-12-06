import CollatzBoundedCallRanks

/-!
# Exact intrinsic natural rank for the bounded-reset call relation

Every nonminimal state has a child of rank exactly one less.  Resolves
attain their setup maximum at y=N*N.  Higher drains attain their maximum
at the source call; first-level drains use the finite countdown.  Thus
the natural rank is intrinsic, and its range is exactly omega.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem boundedCallRank_least_bound {state bound : V}
    (hs : state ∈ˢ (callCarrier : V)) (hb : IsOrdinal bound)
    (hchildren : ∀ child, BoundedCallDependency child state → boundedCallRank child ∈ˢ bound) :
    boundedCallRank state ⊆ˢ bound := by
  rcases mem_callCarrier.mp hs with
    ⟨level, current, hl, hc, rfl⟩ | ⟨level, anchor, current, hl, ha, hc, rfl⟩
  · by_cases hl0 : level = empty
    · rw [boundedCallRank_resolve, hl0, boundedResolveRank_zero]
      exact empty_subset bound
    · obtain ⟨r, hr, rfl⟩ := natural_is_successor hl hl0
      have hNN : Positive (ordinalMul current current) :=
        ⟨ordinalMul_mem_omega hc.1 hc.1,
          ordinalMul_ne_zero (ordinal_natural hc.1) hc.2 (ordinal_natural hc.1) hc.2⟩
      have hchild := hchildren (drainCall (vsucc r) current (ordinalMul current current))
        (Or.inr (Or.inl ⟨vsucc r, current, ordinalMul current current,
          ⟨vsucc_mem_omega hr, vsucc_ne_empty r⟩, hc, hNN, Subset.refl _, rfl, rfl⟩))
      rw [boundedCallRank_drain] at hchild
      rw [boundedCallRank_resolve, bounded_setup_max_successor hr hc.1]
      exact hb.succ_subset_iff.mpr hchild
  · obtain ⟨r, hr, rfl⟩ := natural_is_successor hl.1 hl.2
    by_cases hr0 : r = empty
    · obtain ⟨j, hj, rfl⟩ := natural_is_successor hc.1 hc.2
      by_cases hj0 : j = empty
      · have hchild := hchildren (resolveCall r (vsucc j))
          (Or.inr (Or.inr (Or.inl ⟨r, anchor, vsucc j, hr, ha, hc, rfl, rfl⟩)))
        rw [boundedCallRank_resolve, hr0, boundedResolveRank_zero] at hchild
        rw [boundedCallRank_drain, hr0]
        change boundedDrainRank one (vsucc j) ⊆ˢ bound
        rw [boundedDrainRank_one hc.1, hj0]
        exact hb.succ_subset_iff.mpr hchild
      · have hchild := hchildren (drainCall (vsucc r) anchor j)
          (Or.inr (Or.inr (Or.inr ⟨vsucc r, anchor, vsucc j, j,
            ⟨vsucc_mem_omega hr, vsucc_ne_empty r⟩, ha, hc, ⟨hj, hj0⟩,
            self_mem_vsucc j, rfl, rfl⟩)))
        rw [boundedCallRank_drain, hr0] at hchild
        change boundedDrainRank one j ∈ˢ bound at hchild
        rw [boundedDrainRank_one hj] at hchild
        rw [boundedCallRank_drain, hr0]
        change boundedDrainRank one (vsucc j) ⊆ˢ bound
        rw [boundedDrainRank_one hc.1]
        exact hb.succ_subset_iff.mpr hchild
    · have hchild := hchildren (resolveCall r current)
        (Or.inr (Or.inr (Or.inl ⟨r, anchor, current, hr, ha, hc, rfl, rfl⟩)))
      rw [boundedCallRank_resolve] at hchild
      rw [boundedCallRank_drain, bounded_source_successor ⟨hr, hr0⟩]
      exact hb.succ_subset_iff.mpr hchild

theorem boundedCallRank_pointwise_minimal (F : V → V)
    (hord : ∀ state, state ∈ˢ (callCarrier : V) → IsOrdinal (F state))
    (hdec : ∀ child parent, BoundedCallDependency child parent → F child ∈ˢ F parent)
    {state : V} (hs : state ∈ˢ (callCarrier : V)) :
    boundedCallRank state ⊆ˢ F state := by
  apply boundedCallDependency_wellFounded.induction
    (fun state => boundedCallRank state ⊆ˢ F state) _ hs
  intro parent hp ih
  apply boundedCallRank_least_bound hp (hord parent hp)
  intro child hdep
  have hc := (callDependency_in_carrier (boundedCallDependency_subrelation hdep)).1
  exact ordinal_subset_then_mem (ordinal_natural (boundedCallRank_mem_omega hc))
    (hord child hc) (hord parent hp) (ih child hc hdep) (hdec child parent hdep)

theorem boundedCallDependency_rank_value {state : V} (hs : state ∈ˢ (callCarrier : V)) :
    value (wellFoundedRank BoundedCallDependency boundedCallDependency_wellFounded) state =
      boundedCallRank state := by
  apply Subset.antisymm
  · exact wellFoundedRank_bounded_by_ranking boundedCallDependency_wellFounded boundedCallRank
      (fun _ hc => ordinal_natural (boundedCallRank_mem_omega hc))
      (fun _ _ _ _ hdep => boundedCallDependency_rank_decreases hdep) hs
  · apply boundedCallRank_pointwise_minimal
      (fun state => value (wellFoundedRank BoundedCallDependency boundedCallDependency_wellFounded) state)
      (fun _ hc => wellFoundedRank_ordinal BoundedCallDependency boundedCallDependency_wellFounded hc) _ hs
    intro child parent hdep
    have ht := callDependency_in_carrier (boundedCallDependency_subrelation hdep)
    exact wellFoundedRank_lt BoundedCallDependency boundedCallDependency_wellFounded ht.2 ht.1 hdep

theorem boundedCallDependency_rank_eq_graph :
    wellFoundedRank (BoundedCallDependency (V := V)) boundedCallDependency_wellFounded =
      boundedCallRankGraph := by
  have hf := wellFoundedRank_isFunctionOn (BoundedCallDependency (V := V)) boundedCallDependency_wellFounded
  have hg := boundedCallRankGraph_isFunctionFrom (V := V)
  apply function_ext hf.1 hg.1 (hf.2.trans hg.2.1.symm)
  intro state hs
  have hstate : state ∈ˢ (callCarrier : V) := hf.2 ▸ hs
  rw [boundedCallDependency_rank_value hstate, boundedCallRankGraph_value hstate]

theorem boundedCallRankGraph_isRankFunction :
    IsRankFunction (BoundedCallDependency (V := V)) callCarrier boundedCallRankGraph := by
  rw [← boundedCallDependency_rank_eq_graph]
  exact wellFoundedRank_isRankFunction BoundedCallDependency boundedCallDependency_wellFounded

theorem boundedCallDependency_rank_resolve_zero {current : V} (hc : Positive current) :
    value (wellFoundedRank BoundedCallDependency boundedCallDependency_wellFounded)
      (resolveCall empty current) = empty := by
  rw [boundedCallDependency_rank_value (resolveCall_mem_carrier empty_mem_omega hc),
    boundedCallRank_resolve, boundedResolveRank_zero]

theorem boundedCallDependency_rank_resolve_successor {level current : V}
    (hl : level ∈ˢ (omega : V)) (hc : Positive current) :
    value (wellFoundedRank BoundedCallDependency boundedCallDependency_wellFounded)
      (resolveCall (vsucc level) current) =
      vsucc (ordinalAdd (ordinalPower current (ordinalPower two (vsucc level)))
        (ordinalMul two level)) := by
  rw [boundedCallDependency_rank_value (resolveCall_mem_carrier (vsucc_mem_omega hl) hc),
    boundedCallRank_resolve, boundedResolveRank_successor hl]

theorem boundedCallDependency_rank_drain_successor {level anchor current : V}
    (hl : level ∈ˢ (omega : V)) (ha : Positive anchor) (hc : Positive current) :
    value (wellFoundedRank BoundedCallDependency boundedCallDependency_wellFounded)
      (drainCall (vsucc level) anchor current) =
      ordinalAdd (ordinalPower current (ordinalPower two level)) (ordinalMul two level) := by
  rw [boundedCallDependency_rank_value
    (drainCall_mem_carrier ⟨vsucc_mem_omega hl, vsucc_ne_empty level⟩ ha hc),
    boundedCallRank_drain, boundedDrainRank_successor hl]

theorem boundedCallRankGraph_range : ran (boundedCallRankGraph : V) = omega := by
  have hf := boundedCallRankGraph_isFunctionFrom (V := V)
  apply Subset.antisymm hf.2.2
  intro k hk
  by_cases hk0 : k = empty
  · have hc := resolveCall_mem_carrier empty_mem_omega (positive_one (V := V))
    have hv := value_mem_ran hf.1 (hf.2.1.symm ▸ hc)
    rw [boundedCallRankGraph_value hc, boundedCallRank_resolve, boundedResolveRank_zero] at hv
    exact hk0 ▸ hv
  · have hc := drainCall_mem_carrier (positive_one (V := V)) (positive_one (V := V)) ⟨hk, hk0⟩
    have hv := value_mem_ran hf.1 (hf.2.1.symm ▸ hc)
    rw [boundedCallRankGraph_value hc, boundedCallRank_drain, boundedDrainRank_one hk] at hv
    exact hv

theorem boundedCallDependency_height_eq_omega :
    wellFoundedHeight (BoundedCallDependency (V := V)) boundedCallDependency_wellFounded = omega := by
  unfold wellFoundedHeight
  rw [boundedCallDependency_rank_eq_graph, boundedCallRankGraph_range]

end CollatzOrdinal
