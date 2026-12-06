import CollatzTypedCalls

/-!
# Sharp ranks for the full abstract call relation

The unchanged Cycle 6 carrier permits every positive drain current and
every positive smaller continuation, independently of the anchor.
Resolve(r,n) receives omega*r.  Drain(r+1,N,y) receives omega*r+y.
These ranks concern call dependencies, not return events.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

noncomputable def sharpCallRank (state : V) : V := by
  classical
  exact if pairFirst state = empty then
    omegaBlockRank (sUnion (pairFirst (pairSecond state)))
      (pairSecond (pairSecond (pairSecond state)))
  else ordinalMul omega (pairFirst (pairSecond state))

theorem sharpCallRank_resolve (level current : V) :
    sharpCallRank (resolveCall level current) = ordinalMul omega level := by
  classical
  unfold sharpCallRank resolveCall
  simp only [pairFirst_kpair, pairSecond_kpair, ite_eq_right (positive_one (V := V)).2]

theorem sharpCallRank_drain (level anchor current : V) :
    sharpCallRank (drainCall level anchor current) = omegaBlockRank (sUnion level) current := by
  classical
  unfold sharpCallRank drainCall
  rw [pairFirst_kpair, ite_eq_left rfl]
  simp only [pairFirst_kpair, pairSecond_kpair]

theorem sharpCallRank_drain_successor {level : V} (hl : level ∈ˢ (omega : V))
    (anchor current : V) :
    sharpCallRank (drainCall (vsucc level) anchor current) = omegaBlockRank level current := by
  rw [sharpCallRank_drain, (ordinal_natural hl).union_succ]

theorem sharpCallRank_mem_target {state : V} (hs : state ∈ˢ (callCarrier : V)) :
    sharpCallRank state ∈ˢ (callRankTarget : V) := by
  rcases mem_callCarrier.mp hs with
    ⟨level, current, hl, _, rfl⟩ | ⟨level, anchor, current, hl, _, hc, rfl⟩
  · rw [sharpCallRank_resolve]
    exact ordinalMul_strictMono ordinal_omega omega_ne_zero ordinal_omega hl
  · obtain ⟨r, hr, rfl⟩ := natural_is_successor hl.1 hl.2
    rw [sharpCallRank_drain_successor hr]
    exact omegaBlockRank_mem_target hr hc.1

theorem sharpCallRank_ordinal {state : V} (hs : state ∈ˢ (callCarrier : V)) :
    IsOrdinal (sharpCallRank state) :=
  callRankTarget_ordinal.mem (sharpCallRank_mem_target hs)

theorem callDependency_sharp_rank_decreases {child parent : V}
    (h : CallDependency child parent) : sharpCallRank child ∈ˢ sharpCallRank parent := by
  rcases h with
    ⟨level, current, hl, _, rfl, rfl⟩ |
    ⟨level, anchor, current, hl, _, hc, rfl, rfl⟩ |
    ⟨level, anchor, current, hl, _, hc, rfl, rfl⟩ |
    ⟨level, anchor, current, next, hl, _, hc, _, hn, rfl, rfl⟩
  · rw [sharpCallRank_resolve, sharpCallRank_resolve]
    exact ordinalMul_strictMono ordinal_omega omega_ne_zero
      (ordinal_natural (vsucc_mem_omega hl)) (self_mem_vsucc level)
  · obtain ⟨r, hr, rfl⟩ := natural_is_successor hl.1 hl.2
    rw [sharpCallRank_drain_successor hr, sharpCallRank_resolve]
    exact omegaBlockRank_below_next hr hc.1
  · rw [sharpCallRank_resolve, sharpCallRank_drain_successor hl]
    exact ordinalAdd_lt_of_ne_zero (ordinal_mul ordinal_omega (ordinal_natural hl))
      (ordinal_natural hc.1) hc.2
  · obtain ⟨r, hr, rfl⟩ := natural_is_successor hl.1 hl.2
    rw [sharpCallRank_drain_successor hr, sharpCallRank_drain_successor hr]
    exact omegaBlockRank_current_lt hr hc.1 hn

noncomputable def sharpCallRankGraph : V :=
  boundedGraph callCarrier callRankTarget sharpCallRank

theorem sharpCallRankGraph_isFunctionFrom :
    IsFunctionFrom (sharpCallRankGraph : V) callCarrier callRankTarget :=
  boundedGraph_isFunctionFrom (fun _ hs => sharpCallRank_mem_target hs)

theorem sharpCallRankGraph_value {state : V} (hs : state ∈ˢ (callCarrier : V)) :
    value (sharpCallRankGraph : V) state = sharpCallRank state :=
  value_boundedGraph hs (sharpCallRank_mem_target hs)

theorem callDependency_sharp_graph_decreases {child parent : V}
    (h : CallDependency child parent) :
    value (sharpCallRankGraph : V) child ∈ˢ value (sharpCallRankGraph : V) parent := by
  have ht := callDependency_in_carrier h
  rw [sharpCallRankGraph_value ht.1, sharpCallRankGraph_value ht.2]
  exact callDependency_sharp_rank_decreases h

end CollatzOrdinal
