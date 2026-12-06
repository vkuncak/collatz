import CollatzParityEvaluator
import CollatzRecursiveDependencies
import Jech.Foundations.AxiomAudit

set_option warningAsError true

#print axioms CollatzOrdinal.coefficientCarrier
#print axioms CollatzOrdinal.parityAffineUpdate
#print axioms CollatzOrdinal.parityAffineUpdate_mem
#print axioms CollatzOrdinal.parityAffineStepGraph
#print axioms CollatzOrdinal.parityAffineStepGraph_isFunctionFrom
#print axioms CollatzOrdinal.parityAffineStepGraph_value
#print axioms CollatzOrdinal.coefficient_initial_mem
#print axioms CollatzOrdinal.wordAffineHistory
#print axioms CollatzOrdinal.wordAffineHistory_isFunctionFrom
#print axioms CollatzOrdinal.wordAffineHistory_zero
#print axioms CollatzOrdinal.wordAffineHistory_succ
#print axioms CollatzOrdinal.wordMultiplier
#print axioms CollatzOrdinal.wordOffset
#print axioms CollatzOrdinal.wordCoefficients_mem_omega
#print axioms CollatzOrdinal.wordMultiplier_zero
#print axioms CollatzOrdinal.wordOffset_zero
#print axioms CollatzOrdinal.wordMultiplier_succ_even
#print axioms CollatzOrdinal.wordOffset_succ_even
#print axioms CollatzOrdinal.wordMultiplier_succ_odd
#print axioms CollatzOrdinal.wordOffset_succ_odd
#print axioms CollatzOrdinal.GuardedParityWord
#print axioms CollatzOrdinal.actualParityBit
#print axioms CollatzOrdinal.actualParityBit_mem_two
#print axioms CollatzOrdinal.actualParityWord
#print axioms CollatzOrdinal.actualParityWord_isFunctionFrom
#print axioms CollatzOrdinal.actualParityWord_value
#print axioms CollatzOrdinal.actualParityWord_guarded
#print axioms CollatzOrdinal.shortcut_odd_affine_equation
#print axioms CollatzOrdinal.parity_word_affine_prefix
#print axioms CollatzOrdinal.parity_word_affine_equation
#print axioms CollatzOrdinal.actual_parity_affine_equation
#print axioms CollatzOrdinal.guarded_parity_word_class_descent
#print axioms CollatzOrdinal.natural_dependency_wellFounded
#print axioms CollatzOrdinal.anchoredCarrier
#print axioms CollatzOrdinal.mem_anchoredCarrier
#print axioms CollatzOrdinal.AnchoredDependency
#print axioms CollatzOrdinal.anchored_dependency_wellFounded
#print axioms CollatzOrdinal.AnchorResult
#print axioms CollatzOrdinal.anchor_result_transport
#print axioms CollatzOrdinal.partial_descent_closure
#print axioms CollatzOrdinal.total_partial_selector_closure
#print axioms CollatzOrdinal.original_target_or_gap

#audit_set_representations [
  CollatzOrdinal.coefficientCarrier,
  CollatzOrdinal.parityAffineUpdate,
  CollatzOrdinal.parityAffineStepGraph_isFunctionFrom,
  CollatzOrdinal.wordAffineHistory_isFunctionFrom,
  CollatzOrdinal.wordCoefficients_mem_omega,
  CollatzOrdinal.GuardedParityWord,
  CollatzOrdinal.actualParityWord_isFunctionFrom,
  CollatzOrdinal.actualParityWord_guarded,
  CollatzOrdinal.shortcut_odd_affine_equation,
  CollatzOrdinal.parity_word_affine_prefix,
  CollatzOrdinal.parity_word_affine_equation,
  CollatzOrdinal.actual_parity_affine_equation,
  CollatzOrdinal.guarded_parity_word_class_descent,
  CollatzOrdinal.natural_dependency_wellFounded,
  CollatzOrdinal.anchoredCarrier,
  CollatzOrdinal.AnchoredDependency,
  CollatzOrdinal.anchored_dependency_wellFounded,
  CollatzOrdinal.AnchorResult,
  CollatzOrdinal.total_partial_selector_closure,
  CollatzOrdinal.original_target_or_gap
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche.SetTheory.vnat]
