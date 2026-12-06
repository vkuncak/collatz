import CollatzPhaseSquareBound
import Jech.Foundations.AxiomAudit

set_option warningAsError true

#print axioms CollatzOrdinal.finite_square_product
#print axioms CollatzOrdinal.finite_square_power
#print axioms CollatzOrdinal.three_lt_square_two
#print axioms CollatzOrdinal.three_power_lt_square_two_power
#print axioms CollatzOrdinal.positive_phase_factor_lt_square
#print axioms CollatzOrdinal.finite_double_eq_add
#print axioms CollatzOrdinal.finite_successor_square
#print axioms CollatzOrdinal.successor_square_bound
#print axioms CollatzOrdinal.ordinal_successor_lt_cancel
#print axioms CollatzOrdinal.closedPhase_endpoint_lt_square
#print axioms CollatzOrdinal.closedPhase_endpoint_lt_square_from_three
#print axioms CollatzOrdinal.closedPhase_endpoint_from_exact_identity
#print axioms CollatzOrdinal.closedPhase_reduced_endpoint_lt_square
#print axioms CollatzOrdinal.closedPhase_setup_isBoundedCallDependency
#print axioms CollatzOrdinal.closedPhase_setup_rank_decreases

#audit_set_representations [
  CollatzOrdinal.finite_square_product,
  CollatzOrdinal.finite_square_power,
  CollatzOrdinal.three_lt_square_two,
  CollatzOrdinal.three_power_lt_square_two_power,
  CollatzOrdinal.positive_phase_factor_lt_square,
  CollatzOrdinal.finite_double_eq_add,
  CollatzOrdinal.finite_successor_square,
  CollatzOrdinal.successor_square_bound,
  CollatzOrdinal.ordinal_successor_lt_cancel,
  CollatzOrdinal.closedPhase_endpoint_lt_square,
  CollatzOrdinal.closedPhase_endpoint_lt_square_from_three,
  CollatzOrdinal.closedPhase_endpoint_from_exact_identity,
  CollatzOrdinal.closedPhase_reduced_endpoint_lt_square,
  CollatzOrdinal.closedPhase_setup_isBoundedCallDependency,
  CollatzOrdinal.closedPhase_setup_rank_decreases
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche.SetTheory.vnat]
