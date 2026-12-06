import CollatzSharpCallRanks

/-!
# Pointwise minimality and intrinsic rank of the abstract calls

The sharp rank is the least ordinal strictly above every child rank.
Drains have a maximal predecessor rank; positive resolves have cofinal
children because setup permits every positive finite reset value.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem ordinal_subset_then_mem {a b c : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hc : IsOrdinal c)
    (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hlt
  · exact he ▸ hbc
  · exact hc.transitive b a hbc hlt

/-- The sharp value is the least possible strict ordinal bound for all
child values.  This uses the full, unbounded setup relation from Cycle 6. -/
theorem sharpCallRank_least_bound {state bound : V}
    (hs : state ∈ˢ (callCarrier : V)) (hb : IsOrdinal bound)
    (hchildren : ∀ child, CallDependency child state → sharpCallRank child ∈ˢ bound) :
    sharpCallRank state ⊆ˢ bound := by
  rcases mem_callCarrier.mp hs with
    ⟨level, current, hl, hc, rfl⟩ | ⟨level, anchor, current, hl, ha, hc, rfl⟩
  · by_cases hl0 : level = empty
    · rw [sharpCallRank_resolve, hl0, ordinalMul_zero]
      exact empty_subset bound
    · obtain ⟨r, hr, rfl⟩ := natural_is_successor hl hl0
      rw [sharpCallRank_resolve, ordinalMul_succ _ (ordinal_natural hr),
        ordinalAdd_limit _ limit_omega omega_ne_zero, ran_graph_eq_image]
      intro z hz
      obtain ⟨part, hpart, hzj⟩ := mem_sUnion.mp hz
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hpart
      have hchild := hchildren (drainCall (vsucc r) current (vsucc j))
        (Or.inr (Or.inl ⟨vsucc r, current, vsucc j,
          ⟨vsucc_mem_omega hr, vsucc_ne_empty r⟩, hc,
          ⟨vsucc_mem_omega hj, vsucc_ne_empty j⟩, rfl, rfl⟩))
      rw [sharpCallRank_drain_successor hr] at hchild
      have hstep : ordinalAdd (ordinalMul omega r) j ∈ˢ omegaBlockRank r (vsucc j) :=
        ordinalAdd_strictMono (ordinal_mul ordinal_omega (ordinal_natural hr))
          (ordinal_natural (vsucc_mem_omega hj)) (self_mem_vsucc j)
      exact hb.transitive _ _ (hb.transitive _ _ hchild hstep) hzj
  · obtain ⟨r, hr, rfl⟩ := natural_is_successor hl.1 hl.2
    obtain ⟨j, hj, rfl⟩ := natural_is_successor hc.1 hc.2
    by_cases hj0 : j = empty
    · have hchild := hchildren (resolveCall r (vsucc j))
        (Or.inr (Or.inr (Or.inl ⟨r, anchor, vsucc j, hr, ha, hc, rfl, rfl⟩)))
      rw [sharpCallRank_resolve] at hchild
      rw [sharpCallRank_drain_successor hr, omegaBlockRank,
        ordinalAdd_succ _ (ordinal_natural hj), hj0, ordinalAdd_zero]
      exact hb.succ_subset_iff.mpr hchild
    · have hchild := hchildren (drainCall (vsucc r) anchor j)
        (Or.inr (Or.inr (Or.inr ⟨vsucc r, anchor, vsucc j, j,
          ⟨vsucc_mem_omega hr, vsucc_ne_empty r⟩, ha, hc, ⟨hj, hj0⟩,
          self_mem_vsucc j, rfl, rfl⟩)))
      rw [sharpCallRank_drain_successor hr] at hchild
      rw [sharpCallRank_drain_successor hr, omegaBlockRank,
        ordinalAdd_succ _ (ordinal_natural hj)]
      exact hb.succ_subset_iff.mpr hchild

/-- Every ordinal-valued map decreasing along the complete relation
pointwise dominates the sharp rank.  No bounded codomain is assumed. -/
theorem sharpCallRank_pointwise_minimal (F : V → V)
    (hord : ∀ state, state ∈ˢ (callCarrier : V) → IsOrdinal (F state))
    (hdec : ∀ child parent, CallDependency child parent → F child ∈ˢ F parent)
    {state : V} (hs : state ∈ˢ (callCarrier : V)) :
    sharpCallRank state ⊆ˢ F state := by
  apply callDependency_wellFounded.induction
    (fun state => sharpCallRank state ⊆ˢ F state) _ hs
  intro parent hp ih
  apply sharpCallRank_least_bound hp (hord parent hp)
  intro child hdep
  have hc := (callDependency_in_carrier hdep).1
  exact ordinal_subset_then_mem (sharpCallRank_ordinal hc) (hord child hc)
    (hord parent hp) (ih child hc hdep) (hdec child parent hdep)

/-- The usual intrinsic rank is bounded by every ordinal-valued
strict ranking, proved directly by well-founded induction. -/
theorem wellFoundedRank_bounded_by_ranking {E : V → V → Prop} {P : V}
    (hw : IsWellFoundedOn E P) (F : V → V)
    (hord : ∀ state, state ∈ˢ P → IsOrdinal (F state))
    (hdec : ∀ child parent, child ∈ˢ P → parent ∈ˢ P → E child parent → F child ∈ˢ F parent)
    {state : V} (hs : state ∈ˢ P) :
    value (wellFoundedRank E hw) state ⊆ˢ F state := by
  apply hw.induction (fun state => value (wellFoundedRank E hw) state ⊆ˢ F state) _ hs
  intro parent hp ih
  apply (wellFoundedRank_subset_iff E hw hp (hord parent hp)).mpr
  intro child hc hdep
  exact ordinal_subset_then_mem (wellFoundedRank_ordinal E hw hc) (hord child hc)
    (hord parent hp) (ih child hc hdep) (hdec child parent hc hp hdep)

theorem callDependency_rank_value {state : V} (hs : state ∈ˢ (callCarrier : V)) :
    value (wellFoundedRank CallDependency callDependency_wellFounded) state = sharpCallRank state := by
  apply Subset.antisymm
  · exact wellFoundedRank_bounded_by_ranking callDependency_wellFounded sharpCallRank
      (fun _ hc => sharpCallRank_ordinal hc)
      (fun _ _ _ _ hdep => callDependency_sharp_rank_decreases hdep) hs
  · apply sharpCallRank_pointwise_minimal
      (fun state => value (wellFoundedRank CallDependency callDependency_wellFounded) state)
      (fun _ hc => wellFoundedRank_ordinal CallDependency callDependency_wellFounded hc) _ hs
    intro child parent hdep
    have ht := callDependency_in_carrier hdep
    exact wellFoundedRank_lt CallDependency callDependency_wellFounded ht.2 ht.1 hdep

theorem callDependency_rank_eq_sharp_graph :
    wellFoundedRank (CallDependency (V := V)) callDependency_wellFounded = sharpCallRankGraph := by
  have hf := wellFoundedRank_isFunctionOn (CallDependency (V := V)) callDependency_wellFounded
  have hg := sharpCallRankGraph_isFunctionFrom (V := V)
  apply function_ext hf.1 hg.1 (hf.2.trans hg.2.1.symm)
  intro state hs
  have hstate : state ∈ˢ (callCarrier : V) := hf.2 ▸ hs
  rw [callDependency_rank_value hstate, sharpCallRankGraph_value hstate]

theorem sharpCallRankGraph_isRankFunction :
    IsRankFunction (CallDependency (V := V)) callCarrier sharpCallRankGraph := by
  rw [← callDependency_rank_eq_sharp_graph]
  exact wellFoundedRank_isRankFunction CallDependency callDependency_wellFounded

theorem callDependency_rank_resolve {level current : V}
    (hl : level ∈ˢ (omega : V)) (hc : Positive current) :
    value (wellFoundedRank CallDependency callDependency_wellFounded) (resolveCall level current) =
      ordinalMul omega level := by
  rw [callDependency_rank_value (resolveCall_mem_carrier hl hc), sharpCallRank_resolve]

theorem callDependency_rank_drain {level anchor current : V}
    (hl : level ∈ˢ (omega : V)) (ha : Positive anchor) (hc : Positive current) :
    value (wellFoundedRank CallDependency callDependency_wellFounded)
      (drainCall (vsucc level) anchor current) = omegaBlockRank level current := by
  rw [callDependency_rank_value
    (drainCall_mem_carrier ⟨vsucc_mem_omega hl, vsucc_ne_empty level⟩ ha hc),
    sharpCallRank_drain_successor hl]

end CollatzOrdinal
