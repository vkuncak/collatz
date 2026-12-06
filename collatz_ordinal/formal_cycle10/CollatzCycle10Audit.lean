import CollatzActualPhase
import Jech.Foundations.AxiomAudit

set_option warningAsError true

#print axioms CollatzOrdinal.half_succ_two_mul
#print axioms CollatzOrdinal.not_even_succ_two_mul
#print axioms CollatzOrdinal.even_succ_of_not_even
#print axioms CollatzOrdinal.not_even_succ_of_even
#print axioms CollatzOrdinal.even_succ_iff_not_even
#print axioms CollatzOrdinal.even_of_not_even_succ
#print axioms CollatzOrdinal.even_half_lt
#print axioms CollatzOrdinal.finite_power_succ_mul_left
#print axioms CollatzOrdinal.three_mul_not_even
#print axioms CollatzOrdinal.three_power_mul_not_even
#print axioms CollatzOrdinal.TwoAdicFactorization
#print axioms CollatzOrdinal.positive_twoAdicFactorization_exists
#print axioms CollatzOrdinal.twoAdicExponent
#print axioms CollatzOrdinal.twoAdicOddPart
#print axioms CollatzOrdinal.twoAdicFactorization_spec
#print axioms CollatzOrdinal.twoAdicExponent_positive_of_even
#print axioms CollatzOrdinal.iterate_succ_start
#print axioms CollatzOrdinal.shortcut_succ_of_double_succ
#print axioms CollatzOrdinal.odd_prefix_from_factorization
#print axioms CollatzOrdinal.odd_run_endpoint_even
#print axioms CollatzOrdinal.even_prefix_from_factorization
#print axioms CollatzOrdinal.twoAdicFactorization_unique
#print axioms CollatzOrdinal.maximal_even_run
#print axioms CollatzOrdinal.oddRunLength
#print axioms CollatzOrdinal.oddRunCofactor
#print axioms CollatzOrdinal.oddRunEndpoint
#print axioms CollatzOrdinal.evenRunLength
#print axioms CollatzOrdinal.maximalPhaseEndpoint
#print axioms CollatzOrdinal.maximalPhaseLength
#print axioms CollatzOrdinal.oddRun_factorization
#print axioms CollatzOrdinal.oddRunLength_positive
#print axioms CollatzOrdinal.oddRun_guarded
#print axioms CollatzOrdinal.evenRun_factorization
#print axioms CollatzOrdinal.evenRunLength_positive
#print axioms CollatzOrdinal.evenRun_guarded
#print axioms CollatzOrdinal.MaximalPhaseSpec
#print axioms CollatzOrdinal.maximalPhase_spec
#print axioms CollatzOrdinal.maximalPhaseLength_positive
#print axioms CollatzOrdinal.maximalPhase_actual_iterate
#print axioms CollatzOrdinal.maximalPhase_reaches
#print axioms CollatzOrdinal.twoAdicOddPart_le_half_of_even
#print axioms CollatzOrdinal.maximalPhaseEndpoint_le_first_even
#print axioms CollatzOrdinal.maximalPhase_first_even_identity
#print axioms CollatzOrdinal.maximalPhaseEndpoint_lt_square
#print axioms CollatzOrdinal.oddAboveOneCarrier
#print axioms CollatzOrdinal.mem_oddAboveOneCarrier
#print axioms CollatzOrdinal.maximalPhaseGraph
#print axioms CollatzOrdinal.maximalPhaseGraph_isFunctionFrom
#print axioms CollatzOrdinal.maximalPhaseGraph_value
#print axioms CollatzOrdinal.actualPhase_setup_isBoundedCallDependency
#print axioms CollatzOrdinal.actualPhase_setup_rank_decreases
#print axioms CollatzOrdinal.ActualPhaseCallDependency
#print axioms CollatzOrdinal.actualPhaseCallDependency_subrelation
#print axioms CollatzOrdinal.actualPhaseCallDependency_rank_decreases
#print axioms CollatzOrdinal.actualPhaseCallDependency_wellFounded

#audit_set_representations [
  CollatzOrdinal.half_succ_two_mul,
  CollatzOrdinal.not_even_succ_two_mul,
  CollatzOrdinal.even_succ_of_not_even,
  CollatzOrdinal.not_even_succ_of_even,
  CollatzOrdinal.even_succ_iff_not_even,
  CollatzOrdinal.even_of_not_even_succ,
  CollatzOrdinal.even_half_lt,
  CollatzOrdinal.finite_power_succ_mul_left,
  CollatzOrdinal.three_mul_not_even,
  CollatzOrdinal.three_power_mul_not_even,
  CollatzOrdinal.TwoAdicFactorization,
  CollatzOrdinal.positive_twoAdicFactorization_exists,
  CollatzOrdinal.twoAdicExponent,
  CollatzOrdinal.twoAdicOddPart,
  CollatzOrdinal.twoAdicFactorization_spec,
  CollatzOrdinal.twoAdicExponent_positive_of_even,
  CollatzOrdinal.iterate_succ_start,
  CollatzOrdinal.shortcut_succ_of_double_succ,
  CollatzOrdinal.odd_prefix_from_factorization,
  CollatzOrdinal.odd_run_endpoint_even,
  CollatzOrdinal.even_prefix_from_factorization,
  CollatzOrdinal.twoAdicFactorization_unique,
  CollatzOrdinal.maximal_even_run,
  CollatzOrdinal.oddRunLength,
  CollatzOrdinal.oddRunCofactor,
  CollatzOrdinal.oddRunEndpoint,
  CollatzOrdinal.evenRunLength,
  CollatzOrdinal.maximalPhaseEndpoint,
  CollatzOrdinal.maximalPhaseLength,
  CollatzOrdinal.oddRun_factorization,
  CollatzOrdinal.oddRunLength_positive,
  CollatzOrdinal.oddRun_guarded,
  CollatzOrdinal.evenRun_factorization,
  CollatzOrdinal.evenRunLength_positive,
  CollatzOrdinal.evenRun_guarded,
  CollatzOrdinal.MaximalPhaseSpec,
  CollatzOrdinal.maximalPhase_spec,
  CollatzOrdinal.maximalPhaseLength_positive,
  CollatzOrdinal.maximalPhase_actual_iterate,
  CollatzOrdinal.maximalPhase_reaches,
  CollatzOrdinal.twoAdicOddPart_le_half_of_even,
  CollatzOrdinal.maximalPhaseEndpoint_le_first_even,
  CollatzOrdinal.maximalPhase_first_even_identity,
  CollatzOrdinal.maximalPhaseEndpoint_lt_square,
  CollatzOrdinal.oddAboveOneCarrier,
  CollatzOrdinal.mem_oddAboveOneCarrier,
  CollatzOrdinal.maximalPhaseGraph,
  CollatzOrdinal.maximalPhaseGraph_isFunctionFrom,
  CollatzOrdinal.maximalPhaseGraph_value,
  CollatzOrdinal.actualPhase_setup_isBoundedCallDependency,
  CollatzOrdinal.actualPhase_setup_rank_decreases,
  CollatzOrdinal.ActualPhaseCallDependency,
  CollatzOrdinal.actualPhaseCallDependency_subrelation,
  CollatzOrdinal.actualPhaseCallDependency_rank_decreases,
  CollatzOrdinal.actualPhaseCallDependency_wellFounded
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche.SetTheory.vnat]
