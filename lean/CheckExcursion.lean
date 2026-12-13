import Collatz.ExcursionReturn

open Collatz.Excursion

#print axioms contract
#print axioms visits_add
#print axioms time_bound
#print axioms deadline
#print axioms next_visit
#print axioms transfer
#print axioms compression
#print axioms natural_rank_iff
#print axioms jump_spec
#print axioms jump_first
#print axioms criterion
#print axioms nat_iff

example : Exceptional 63 ∧ Exceptional 95 := by decide +kernel
example : jump 63 = 95 := by decide +kernel
example : jump 95 = 91 := by decide +kernel
example : jump 91 = 103 := by decide +kernel
