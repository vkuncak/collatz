import CollatzCallRankMinimality

/-!
# Exact height and least possible ordinal target

Every ordinal below omega squared is attained by the sharp call rank.
Consequently the unchanged full abstract dependency relation has exact
intrinsic height omega squared.  Every ordinal target of a strict ranking
must contain omega squared; in particular no natural-valued ranking can
rank this unbounded-reset abstraction.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

theorem sharpCallRankGraph_range : ran (sharpCallRankGraph : V) = callRankTarget := by
  have hf := sharpCallRankGraph_isFunctionFrom (V := V)
  apply Subset.antisymm hf.2.2
  intro a ha
  obtain ⟨r, hr, y, hy, he⟩ := (mem_ordinalMul_iff ordinal_omega ordinal_omega).mp ha
  by_cases hy0 : y = empty
  · have hc := resolveCall_mem_carrier hr (positive_one (V := V))
    have hv := value_mem_ran hf.1 (hf.2.1.symm ▸ hc)
    rw [sharpCallRankGraph_value hc, sharpCallRank_resolve] at hv
    rw [hy0, ordinalAdd_zero] at he
    exact he.symm ▸ hv
  · have hc := drainCall_mem_carrier ⟨vsucc_mem_omega hr, vsucc_ne_empty r⟩
      (positive_one (V := V)) ⟨hy, hy0⟩
    have hv := value_mem_ran hf.1 (hf.2.1.symm ▸ hc)
    rw [sharpCallRankGraph_value hc, sharpCallRank_drain_successor hr] at hv
    exact he.symm ▸ hv

theorem sharpCallRank_successor_sup :
    sUnion (image vsucc (ran (sharpCallRankGraph : V))) = callRankTarget := by
  rw [sharpCallRankGraph_range]
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨part, hpart, hzpart⟩ := mem_sUnion.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hpart
    rcases mem_vsucc.mp hzpart with hzy | he
    · exact callRankTarget_ordinal.transitive y z hy hzy
    · exact he ▸ hy
  · intro hz
    exact mem_sUnion.mpr ⟨vsucc z, mem_image.mpr ⟨z, hz, rfl⟩, self_mem_vsucc z⟩

theorem callDependency_height_eq_target :
    wellFoundedHeight (CallDependency (V := V)) callDependency_wellFounded = callRankTarget := by
  unfold wellFoundedHeight
  rw [callDependency_rank_eq_sharp_graph, sharpCallRankGraph_range]

theorem callDependency_height_eq_omega_squared :
    wellFoundedHeight (CallDependency (V := V)) callDependency_wellFounded =
      ordinalPower omega two := by
  rw [callDependency_height_eq_target, callRankTarget_eq_omega_squared]

/-- An arbitrary internal ordinal-valued ranking graph must have a
codomain at least omega squared.  It need not satisfy the exact rank
recurrence; strict decrease on the complete relation is sufficient. -/
theorem callDependency_minimal_ordinal_target {bound f : V}
    (hb : IsOrdinal bound) (hf : IsFunctionFrom f callCarrier bound)
    (hdec : ∀ child parent, CallDependency child parent → value f child ∈ˢ value f parent) :
    (callRankTarget : V) ⊆ˢ bound := by
  have hvalue : ∀ state, state ∈ˢ (callCarrier : V) → value f state ∈ˢ bound := by
    intro state hs
    exact hf.2.2 _ (value_mem_ran hf.1 (hf.2.1.symm ▸ hs))
  have hmin : ∀ state, state ∈ˢ (callCarrier : V) → sharpCallRank state ⊆ˢ value f state := by
    intro state hs
    exact sharpCallRank_pointwise_minimal (fun state => value f state)
      (fun state hs => hb.mem (hvalue state hs)) hdec hs
  have hg := sharpCallRankGraph_isFunctionFrom (V := V)
  intro a ha
  rw [← sharpCallRankGraph_range] at ha
  obtain ⟨state, hpair⟩ := mem_ran.mp ha
  have hs : state ∈ˢ (callCarrier : V) := hg.2.1 ▸ mem_dom.mpr ⟨a, hpair⟩
  have he := value_eq_of_pair hg.1 hpair
  rw [sharpCallRankGraph_value hs] at he
  have hsmall := ordinal_subset_then_mem (sharpCallRank_ordinal hs)
    (hb.mem (hvalue state hs)) hb (hmin state hs) (hvalue state hs)
  exact he ▸ hsmall

theorem callDependency_no_smaller_ordinal_target {bound : V}
    (hb : bound ∈ˢ (callRankTarget : V)) :
    ¬ ∃ f, IsFunctionFrom f callCarrier bound ∧
      ∀ child parent, CallDependency child parent → value f child ∈ˢ value f parent := by
  rintro ⟨f, hf, hdec⟩
  have hsub := callDependency_minimal_ordinal_target (callRankTarget_ordinal.mem hb) hf hdec
  exact (callRankTarget_ordinal.mem hb).not_mem_self (hsub bound hb)

theorem omega_mem_callRankTarget : (omega : V) ∈ˢ callRankTarget := by
  apply (mem_ordinalMul_iff ordinal_omega ordinal_omega).mpr
  refine ⟨one, (positive_one (V := V)).1, empty, empty_mem_omega, ?_⟩
  rw [ordinalAdd_zero]
  exact (ordinalMul_one ordinal_omega).symm

theorem callDependency_no_natural_ranking :
    ¬ ∃ f : V, IsFunctionFrom f callCarrier omega ∧
      ∀ child parent, CallDependency child parent → value f child ∈ˢ value f parent :=
  callDependency_no_smaller_ordinal_target omega_mem_callRankTarget

end CollatzOrdinal
