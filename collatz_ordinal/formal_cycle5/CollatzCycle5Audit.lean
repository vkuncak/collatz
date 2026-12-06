import CollatzDyadicProgressions
import Jech.Foundations.AxiomAudit

set_option warningAsError true

#print axioms CollatzOrdinal.finite_add_right_cancel
#print axioms CollatzOrdinal.half_add_two_mul
#print axioms CollatzOrdinal.even_add_two_mul_iff
#print axioms CollatzOrdinal.shortcut_add_two_mul_even
#print axioms CollatzOrdinal.shortcut_add_two_mul_odd
#print axioms CollatzOrdinal.dyadic_succ_increment
#print axioms CollatzOrdinal.even_add_dyadic_succ_iff
#print axioms CollatzOrdinal.shortcut_dyadic_lift_step
#print axioms CollatzOrdinal.DyadicProgression
#print axioms CollatzOrdinal.dyadicProgression_refl
#print axioms CollatzOrdinal.dyadicProgression_mem_omega
#print axioms CollatzOrdinal.dyadicProgression_lower_bound
#print axioms CollatzOrdinal.dyadicProgression_positive
#print axioms CollatzOrdinal.dyadicProgression_shortcut
#print axioms CollatzOrdinal.iterate_dyadicProgression
#print axioms CollatzOrdinal.dyadicProgression_prefix_parity
#print axioms CollatzOrdinal.dyadicProgression_guarded_word
#print axioms CollatzOrdinal.dyadicProgression_affine_equation
#print axioms CollatzOrdinal.dyadicProgression_descent
#print axioms CollatzOrdinal.dyadicProgression_firstDescent_on_class
#print axioms CollatzOrdinal.guarded_word_threshold_iff_descent
#print axioms CollatzOrdinal.dyadicProgression_descent_of_representative

#audit_set_representations [
  CollatzOrdinal.finite_add_right_cancel,
  CollatzOrdinal.half_add_two_mul,
  CollatzOrdinal.even_add_two_mul_iff,
  CollatzOrdinal.shortcut_add_two_mul_even,
  CollatzOrdinal.shortcut_add_two_mul_odd,
  CollatzOrdinal.dyadic_succ_increment,
  CollatzOrdinal.even_add_dyadic_succ_iff,
  CollatzOrdinal.shortcut_dyadic_lift_step,
  CollatzOrdinal.DyadicProgression,
  CollatzOrdinal.dyadicProgression_refl,
  CollatzOrdinal.dyadicProgression_mem_omega,
  CollatzOrdinal.dyadicProgression_lower_bound,
  CollatzOrdinal.dyadicProgression_positive,
  CollatzOrdinal.dyadicProgression_shortcut,
  CollatzOrdinal.iterate_dyadicProgression,
  CollatzOrdinal.dyadicProgression_prefix_parity,
  CollatzOrdinal.dyadicProgression_guarded_word,
  CollatzOrdinal.dyadicProgression_affine_equation,
  CollatzOrdinal.dyadicProgression_descent,
  CollatzOrdinal.dyadicProgression_firstDescent_on_class,
  CollatzOrdinal.guarded_word_threshold_iff_descent,
  CollatzOrdinal.dyadicProgression_descent_of_representative
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche.SetTheory.vnat]
