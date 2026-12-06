import CollatzCallRanks

/-!
# An internal typed call carrier, rank graph, and dependency graph

The graph is a structural overapproximation of the hierarchy's recursive
dependencies.  Calls contain internal kind, level, anchor, and current
fields.  All checkpoints are positive; drain levels are positive.  No
assertion about concrete selector coverage or interpreter returns is made.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

noncomputable def resolveCall (level current : V) : V :=
  kpair one (kpair level (kpair current current))

noncomputable def drainCall (level anchor current : V) : V :=
  kpair empty (kpair level (kpair anchor current))

def CallSpec (state : V) : Prop :=
  (∃ level current, level ∈ˢ (omega : V) ∧ Positive current ∧
    state = resolveCall level current) ∨
  (∃ level anchor current, Positive level ∧ Positive anchor ∧ Positive current ∧
    state = drainCall level anchor current)

noncomputable def callEnvelope : V :=
  prod two (prod omega (prod positiveCarrier positiveCarrier))

theorem callSpec_mem_envelope {state : V} (h : CallSpec state) :
    state ∈ˢ (callEnvelope : V) := by
  rcases h with ⟨level, current, hl, hc, rfl⟩ | ⟨level, anchor, current, hl, ha, hc, rfl⟩
  · exact kpair_mem_prod.mpr ⟨one_mem_two,
      kpair_mem_prod.mpr ⟨hl, kpair_mem_prod.mpr
        ⟨mem_positiveCarrier.mpr hc, mem_positiveCarrier.mpr hc⟩⟩⟩
  · exact kpair_mem_prod.mpr ⟨zero_mem_two,
      kpair_mem_prod.mpr ⟨hl.1, kpair_mem_prod.mpr
        ⟨mem_positiveCarrier.mpr ha, mem_positiveCarrier.mpr hc⟩⟩⟩

noncomputable def callCarrier : V := sep callEnvelope CallSpec

theorem mem_callCarrier {state : V} : state ∈ˢ (callCarrier : V) ↔ CallSpec state :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨callSpec_mem_envelope h, h⟩⟩

theorem resolveCall_mem_carrier {level current : V}
    (hl : level ∈ˢ (omega : V)) (hc : Positive current) :
    resolveCall level current ∈ˢ (callCarrier : V) :=
  mem_callCarrier.mpr (Or.inl ⟨level, current, hl, hc, rfl⟩)

theorem drainCall_mem_carrier {level anchor current : V}
    (hl : Positive level) (ha : Positive anchor) (hc : Positive current) :
    drainCall level anchor current ∈ˢ (callCarrier : V) :=
  mem_callCarrier.mpr (Or.inr ⟨level, anchor, current, hl, ha, hc, rfl⟩)

noncomputable def callRank (state : V) : V := by
  classical
  exact if pairFirst state = empty then
    drainCallRank (pairFirst (pairSecond state))
      (pairSecond (pairSecond (pairSecond state)))
  else
    resolveCallRank (pairFirst (pairSecond state))
      (pairSecond (pairSecond (pairSecond state)))

theorem callRank_resolve (level current : V) :
    callRank (resolveCall level current) = resolveCallRank level current := by
  classical
  unfold callRank resolveCall
  simp only [pairFirst_kpair, pairSecond_kpair, ite_eq_right (positive_one (V := V)).2]

theorem callRank_drain (level anchor current : V) :
    callRank (drainCall level anchor current) = drainCallRank level current := by
  classical
  unfold callRank drainCall
  rw [pairFirst_kpair, ite_eq_left rfl]
  simp only [pairFirst_kpair, pairSecond_kpair]

theorem callRank_mem_target {state : V} (hs : state ∈ˢ (callCarrier : V)) :
    callRank state ∈ˢ (callRankTarget : V) := by
  rcases mem_callCarrier.mp hs with
    ⟨level, current, hl, hc, rfl⟩ | ⟨level, anchor, current, hl, _, hc, rfl⟩
  · rw [callRank_resolve]
    exact resolveCallRank_mem_target hl hc.1
  · rw [callRank_drain]
    exact drainCallRank_mem_target hl.1 hc.1

noncomputable def callRankGraph : V :=
  boundedGraph callCarrier callRankTarget callRank

theorem callRankGraph_isFunctionFrom :
    IsFunctionFrom (callRankGraph : V) callCarrier callRankTarget :=
  boundedGraph_isFunctionFrom (fun _ h => callRank_mem_target h)

theorem callRankGraph_value {state : V} (hs : state ∈ˢ (callCarrier : V)) :
    value (callRankGraph : V) state = callRank state :=
  value_boundedGraph hs (callRank_mem_target hs)

/-- The four dependency schemes.  The relation is oriented child first,
parent second, so a membership edge points toward the smaller rank. -/
def CallDependency (child parent : V) : Prop :=
  (∃ level current, level ∈ˢ (omega : V) ∧ Positive current ∧
    child = resolveCall level current ∧ parent = resolveCall (vsucc level) current) ∨
  (∃ level anchor current, Positive level ∧ Positive anchor ∧ Positive current ∧
    child = drainCall level anchor current ∧ parent = resolveCall level anchor) ∨
  (∃ level anchor current, level ∈ˢ (omega : V) ∧ Positive anchor ∧ Positive current ∧
    child = resolveCall level current ∧ parent = drainCall (vsucc level) anchor current) ∨
  (∃ level anchor current next, Positive level ∧ Positive anchor ∧ Positive current ∧ Positive next ∧
    next ∈ˢ current ∧ child = drainCall level anchor next ∧ parent = drainCall level anchor current)

theorem callDependency_in_carrier {child parent : V} (h : CallDependency child parent) :
    child ∈ˢ (callCarrier : V) ∧ parent ∈ˢ (callCarrier : V) := by
  rcases h with
    ⟨level, current, hl, hc, rfl, rfl⟩ |
    ⟨level, anchor, current, hl, ha, hc, rfl, rfl⟩ |
    ⟨level, anchor, current, hl, ha, hc, rfl, rfl⟩ |
    ⟨level, anchor, current, next, hl, ha, hc, hn, _, rfl, rfl⟩
  · exact ⟨resolveCall_mem_carrier hl hc, resolveCall_mem_carrier (vsucc_mem_omega hl) hc⟩
  · exact ⟨drainCall_mem_carrier hl ha hc, resolveCall_mem_carrier hl.1 ha⟩
  · exact ⟨resolveCall_mem_carrier hl hc,
      drainCall_mem_carrier ⟨vsucc_mem_omega hl, vsucc_ne_empty level⟩ ha hc⟩
  · exact ⟨drainCall_mem_carrier hl ha hn, drainCall_mem_carrier hl ha hc⟩

theorem callDependency_rank_decreases {child parent : V} (h : CallDependency child parent) :
    callRank child ∈ˢ callRank parent := by
  rcases h with
    ⟨level, current, hl, hc, rfl, rfl⟩ |
    ⟨level, anchor, current, hl, ha, hc, rfl, rfl⟩ |
    ⟨level, anchor, current, hl, _, hc, rfl, rfl⟩ |
    ⟨level, anchor, current, next, hl, _, hc, _, hn, rfl, rfl⟩
  · rw [callRank_resolve, callRank_resolve]
    exact inherit_call_rank_decreases hl hc.1
  · rw [callRank_drain, callRank_resolve]
    exact setup_call_rank_decreases hl.1 ha.1 hc.1
  · rw [callRank_resolve, callRank_drain]
    exact source_call_rank_decreases hl hc.1
  · rw [callRank_drain, callRank_drain]
    exact continuation_call_rank_decreases hl.1 hc.1 hn

noncomputable def callDependencyGraph : V :=
  sep (prod callCarrier callCarrier)
    (fun pair => CallDependency (pairFirst pair) (pairSecond pair))

theorem kpair_mem_callDependencyGraph {child parent : V} :
    kpair child parent ∈ˢ (callDependencyGraph : V) ↔ CallDependency child parent := by
  unfold callDependencyGraph
  rw [mem_sep, pairFirst_kpair, pairSecond_kpair]
  exact ⟨fun h => h.2, fun h => ⟨kpair_mem_prod.mpr (callDependency_in_carrier h), h⟩⟩

theorem callDependency_graph_rank_decreases {child parent : V}
    (h : kpair child parent ∈ˢ (callDependencyGraph : V)) :
    value (callRankGraph : V) child ∈ˢ value (callRankGraph : V) parent := by
  have hdep := kpair_mem_callDependencyGraph.mp h
  have htyped := callDependency_in_carrier hdep
  rw [callRankGraph_value htyped.1, callRankGraph_value htyped.2]
  exact callDependency_rank_decreases hdep

/-- The internal rank graph into omega squared makes the complete typed
call-dependency relation well-founded, independently of Collatz coverage. -/
theorem callDependency_wellFounded :
    IsWellFoundedOn (CallDependency (V := V)) callCarrier := by
  apply internalRanking_wellFounded callRankTarget_ordinal callRankGraph_isFunctionFrom
  intro parent hp child hc hdep
  rw [callRankGraph_value hc, callRankGraph_value hp]
  exact callDependency_rank_decreases hdep

theorem callDependencyGraph_wellFounded :
    IsWellFoundedOn (fun child parent : V => kpair child parent ∈ˢ callDependencyGraph) callCarrier := by
  intro X hX hne
  obtain ⟨parent, hp, hmin⟩ := callDependency_wellFounded X hX hne
  exact ⟨parent, hp, fun child hc hdep => hmin child hc (kpair_mem_callDependencyGraph.mp hdep)⟩

end CollatzOrdinal

#print axioms CollatzOrdinal.callRankGraph_isFunctionFrom
#print axioms CollatzOrdinal.callDependency_rank_decreases
#print axioms CollatzOrdinal.callDependencyGraph_wellFounded
