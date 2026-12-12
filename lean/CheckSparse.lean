import Collatz.Sparse

open Collatz Collatz.Sparse

#guard A 3 = [6,9,15,18,24,26]
#guard A 4 = [6,9,18,24,26,33,36,42,45,51,60,63,69,78,80]
#guard [0,80,81,242,243].map depth = [3,3,4,4,5]
#guard ¬ Adaptive 0
#guard sparseStep 0 = 0
#guard sparseStep 6 = 9
#guard sparseStep 42 = 0
#guard sparseStep 20149203 = 168099
#guard adaptive_hits.gap 20149203 = 3

#eval (List.range 7).map fun i => (i+3, (A (i+3)).length)
#eval [1,6,9,42,80,257,3268,20149203].map fun k => (k, adaptive_hits.gap k, sparseStep k)

#print axioms Collatz.Sparse.general_theorem
#print axioms Collatz.Sparse.ad_base
#print axioms Collatz.Sparse.ad_mod
#print axioms Collatz.Sparse.ad_nested
#print axioms Collatz.Sparse.ad_trace
#print axioms Collatz.Sparse.record_ad
#print axioms Collatz.Sparse.record_bound
#print axioms Collatz.Sparse.small_reaches_bound
#print axioms Collatz.Sparse.score_linear
#print axioms Collatz.Sparse.score_or_hit
#print axioms Collatz.Sparse.depth_covered
#print axioms Collatz.Sparse.joint_recurrent
#print axioms Collatz.Sparse.sparseStep_spec
#print axioms Collatz.Sparse.sparseStep_periodic
#print axioms Collatz.Sparse.sparseStep_reaches
#print axioms Collatz.Sparse.ad_sufficient
#print axioms Collatz.Sparse.adaptive_sufficient
#print axioms Collatz.Sparse.A_three
#print axioms Collatz.Sparse.A_nested
#print axioms Collatz.Sparse.A_cycle
#print axioms Collatz.Sparse.A_recurrent
#print axioms Collatz.Sparse.address_bound
#print axioms Collatz.Sparse.A_bound
#print axioms Collatz.Sparse.A_density_zero
#print axioms Collatz.Sparse.adaptive_bound
#print axioms Collatz.Sparse.adaptive_density_zero
#print axioms Collatz.Sparse.six_soon
#print axioms Collatz.Sparse.joint_return
#print axioms Collatz.Sparse.adaptive_soon
