import CollatzTypedCalls
import Jech.Foundations.AxiomAudit

set_option warningAsError true

#print axioms CollatzOrdinal.callRankTarget
#print axioms CollatzOrdinal.callRankTarget_ordinal
#print axioms CollatzOrdinal.callRankTarget_eq_omega_squared
#print axioms CollatzOrdinal.omegaBlockRank
#print axioms CollatzOrdinal.omegaBlockRank_below_next
#print axioms CollatzOrdinal.omegaBlockRank_mem_target
#print axioms CollatzOrdinal.omegaBlockRank_stage_lt
#print axioms CollatzOrdinal.omegaBlockRank_current_lt
#print axioms CollatzOrdinal.resolveCallRank
#print axioms CollatzOrdinal.drainCallRank
#print axioms CollatzOrdinal.resolveCallRank_mem_target
#print axioms CollatzOrdinal.drainCallRank_mem_target
#print axioms CollatzOrdinal.inherit_call_rank_decreases
#print axioms CollatzOrdinal.setup_call_rank_decreases
#print axioms CollatzOrdinal.source_call_rank_decreases
#print axioms CollatzOrdinal.continuation_call_rank_decreases
#print axioms CollatzOrdinal.resolveCall
#print axioms CollatzOrdinal.drainCall
#print axioms CollatzOrdinal.CallSpec
#print axioms CollatzOrdinal.callEnvelope
#print axioms CollatzOrdinal.callSpec_mem_envelope
#print axioms CollatzOrdinal.callCarrier
#print axioms CollatzOrdinal.mem_callCarrier
#print axioms CollatzOrdinal.resolveCall_mem_carrier
#print axioms CollatzOrdinal.drainCall_mem_carrier
#print axioms CollatzOrdinal.callRank
#print axioms CollatzOrdinal.callRank_resolve
#print axioms CollatzOrdinal.callRank_drain
#print axioms CollatzOrdinal.callRank_mem_target
#print axioms CollatzOrdinal.callRankGraph
#print axioms CollatzOrdinal.callRankGraph_isFunctionFrom
#print axioms CollatzOrdinal.callRankGraph_value
#print axioms CollatzOrdinal.CallDependency
#print axioms CollatzOrdinal.callDependency_in_carrier
#print axioms CollatzOrdinal.callDependency_rank_decreases
#print axioms CollatzOrdinal.callDependencyGraph
#print axioms CollatzOrdinal.kpair_mem_callDependencyGraph
#print axioms CollatzOrdinal.callDependency_graph_rank_decreases
#print axioms CollatzOrdinal.callDependency_wellFounded
#print axioms CollatzOrdinal.callDependencyGraph_wellFounded

#audit_set_representations [
  CollatzOrdinal.callRankTarget,
  CollatzOrdinal.callRankTarget_ordinal,
  CollatzOrdinal.callRankTarget_eq_omega_squared,
  CollatzOrdinal.omegaBlockRank,
  CollatzOrdinal.omegaBlockRank_below_next,
  CollatzOrdinal.omegaBlockRank_mem_target,
  CollatzOrdinal.omegaBlockRank_stage_lt,
  CollatzOrdinal.omegaBlockRank_current_lt,
  CollatzOrdinal.resolveCallRank,
  CollatzOrdinal.drainCallRank,
  CollatzOrdinal.resolveCallRank_mem_target,
  CollatzOrdinal.drainCallRank_mem_target,
  CollatzOrdinal.inherit_call_rank_decreases,
  CollatzOrdinal.setup_call_rank_decreases,
  CollatzOrdinal.source_call_rank_decreases,
  CollatzOrdinal.continuation_call_rank_decreases,
  CollatzOrdinal.resolveCall,
  CollatzOrdinal.drainCall,
  CollatzOrdinal.CallSpec,
  CollatzOrdinal.callEnvelope,
  CollatzOrdinal.callSpec_mem_envelope,
  CollatzOrdinal.callCarrier,
  CollatzOrdinal.mem_callCarrier,
  CollatzOrdinal.resolveCall_mem_carrier,
  CollatzOrdinal.drainCall_mem_carrier,
  CollatzOrdinal.callRank,
  CollatzOrdinal.callRank_resolve,
  CollatzOrdinal.callRank_drain,
  CollatzOrdinal.callRank_mem_target,
  CollatzOrdinal.callRankGraph,
  CollatzOrdinal.callRankGraph_isFunctionFrom,
  CollatzOrdinal.callRankGraph_value,
  CollatzOrdinal.CallDependency,
  CollatzOrdinal.callDependency_in_carrier,
  CollatzOrdinal.callDependency_rank_decreases,
  CollatzOrdinal.callDependencyGraph,
  CollatzOrdinal.kpair_mem_callDependencyGraph,
  CollatzOrdinal.callDependency_graph_rank_decreases,
  CollatzOrdinal.callDependency_wellFounded,
  CollatzOrdinal.callDependencyGraph_wellFounded
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche.SetTheory.vnat]
