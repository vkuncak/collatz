import CollatzAffineExamples
import Jech.Foundations.AxiomAudit

set_option warningAsError true

#print axioms CollatzOrdinal.affineNumerator
#print axioms CollatzOrdinal.AffineEquation
#print axioms CollatzOrdinal.finite_add_remainder
#print axioms CollatzOrdinal.affine_threshold_implies_contraction
#print axioms CollatzOrdinal.affine_threshold_monotone
#print axioms CollatzOrdinal.finite_mul_lt_implies_right_lt
#print axioms CollatzOrdinal.affine_descent_sound
#print axioms CollatzOrdinal.affine_equal_endpoint
#print axioms CollatzOrdinal.affine_class_descent
#print axioms CollatzOrdinal.shortcut_affine_class_descent
#print axioms CollatzOrdinal.shortcut_affine_firstDescent_on_class
#print axioms CollatzOrdinal.affine_equation_compose
#print axioms CollatzOrdinal.composed_affine_descent
#print axioms CollatzOrdinal.shortcut_affine_equation_compose
#print axioms CollatzOrdinal.shortcut_composed_affine_descent
#print axioms CollatzOrdinal.shortcut_composed_affine_class_descent
#print axioms CollatzOrdinal.even_affine_base_threshold
#print axioms CollatzOrdinal.even_positive_lower_bound
#print axioms CollatzOrdinal.shortcut_even_affine_equation
#print axioms CollatzOrdinal.even_family_via_affine_soundness
#print axioms CollatzOrdinal.even_family_firstDescent

#audit_set_representations [
  CollatzOrdinal.affine_threshold_implies_contraction,
  CollatzOrdinal.affine_threshold_monotone,
  CollatzOrdinal.affine_descent_sound,
  CollatzOrdinal.affine_class_descent,
  CollatzOrdinal.shortcut_affine_firstDescent_on_class,
  CollatzOrdinal.affine_equation_compose,
  CollatzOrdinal.composed_affine_descent,
  CollatzOrdinal.shortcut_affine_equation_compose,
  CollatzOrdinal.shortcut_composed_affine_class_descent,
  CollatzOrdinal.even_family_via_affine_soundness,
  CollatzOrdinal.even_family_firstDescent
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche.SetTheory.vnat]
