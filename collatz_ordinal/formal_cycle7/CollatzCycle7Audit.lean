import CollatzExactCutoff
import Jech.Foundations.AxiomAudit

set_option warningAsError true

#print axioms CollatzOrdinal.finiteQuotient
#print axioms CollatzOrdinal.finiteRemainder
#print axioms CollatzOrdinal.finiteDivision_spec
#print axioms CollatzOrdinal.HasFiniteRemainder
#print axioms CollatzOrdinal.finiteRemainder_eq_iff
#print axioms CollatzOrdinal.sameRemainder_progression
#print axioms CollatzOrdinal.progression_hasFiniteRemainder
#print axioms CollatzOrdinal.finiteRemainder_dyadic_iff
#print axioms CollatzOrdinal.eligibleResidueClass
#print axioms CollatzOrdinal.mem_eligibleResidueClass
#print axioms CollatzOrdinal.eligibleResidueClass_subset_omega
#print axioms CollatzOrdinal.eligibleResidueClass_nonempty
#print axioms CollatzOrdinal.leastEligibleResidue_exists
#print axioms CollatzOrdinal.leastEligibleResidue
#print axioms CollatzOrdinal.leastEligibleResidue_spec
#print axioms CollatzOrdinal.leastEligibleResidue_mem_omega
#print axioms CollatzOrdinal.leastEligibleResidue_lower_bound
#print axioms CollatzOrdinal.leastEligibleResidue_positive
#print axioms CollatzOrdinal.eligibleDyadicClass_iff_progression
#print axioms CollatzOrdinal.eligibleDyadicClass_guarded_word
#print axioms CollatzOrdinal.eligibleDyadicClass_affine_equation
#print axioms CollatzOrdinal.eligibleDyadicClass_descent
#print axioms CollatzOrdinal.eligibleDyadicClass_descent_of_representative
#print axioms CollatzOrdinal.ValidDyadicCertificate
#print axioms CollatzOrdinal.validDyadicCertificate_sound
#print axioms CollatzOrdinal.finite_add_lt_iff_right_lt
#print axioms CollatzOrdinal.finiteQuotient_lt_iff
#print axioms CollatzOrdinal.affineStrictCutoff
#print axioms CollatzOrdinal.affineStrictCutoff_positive
#print axioms CollatzOrdinal.affine_threshold_iff_exact_cutoff
#print axioms CollatzOrdinal.affine_exact_cutoff_sound

#audit_set_representations [
  CollatzOrdinal.finiteQuotient,
  CollatzOrdinal.finiteRemainder,
  CollatzOrdinal.finiteDivision_spec,
  CollatzOrdinal.HasFiniteRemainder,
  CollatzOrdinal.finiteRemainder_eq_iff,
  CollatzOrdinal.sameRemainder_progression,
  CollatzOrdinal.progression_hasFiniteRemainder,
  CollatzOrdinal.finiteRemainder_dyadic_iff,
  CollatzOrdinal.eligibleResidueClass,
  CollatzOrdinal.mem_eligibleResidueClass,
  CollatzOrdinal.eligibleResidueClass_subset_omega,
  CollatzOrdinal.eligibleResidueClass_nonempty,
  CollatzOrdinal.leastEligibleResidue_exists,
  CollatzOrdinal.leastEligibleResidue,
  CollatzOrdinal.leastEligibleResidue_spec,
  CollatzOrdinal.leastEligibleResidue_mem_omega,
  CollatzOrdinal.leastEligibleResidue_lower_bound,
  CollatzOrdinal.leastEligibleResidue_positive,
  CollatzOrdinal.eligibleDyadicClass_iff_progression,
  CollatzOrdinal.eligibleDyadicClass_guarded_word,
  CollatzOrdinal.eligibleDyadicClass_affine_equation,
  CollatzOrdinal.eligibleDyadicClass_descent,
  CollatzOrdinal.eligibleDyadicClass_descent_of_representative,
  CollatzOrdinal.ValidDyadicCertificate,
  CollatzOrdinal.validDyadicCertificate_sound,
  CollatzOrdinal.finite_add_lt_iff_right_lt,
  CollatzOrdinal.finiteQuotient_lt_iff,
  CollatzOrdinal.affineStrictCutoff,
  CollatzOrdinal.affineStrictCutoff_positive,
  CollatzOrdinal.affine_threshold_iff_exact_cutoff,
  CollatzOrdinal.affine_exact_cutoff_sound
] excluding [Nat, Int, Rat, List, Fin, Quotient, ConLeche.SetTheory.vnat]
