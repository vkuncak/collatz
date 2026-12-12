import Collatz.ThreeHalves
import Collatz.Retained

open Collatz Collatz.DeleteEight

-- The representative here is larger than its input and attains the bound.
set_option maxHeartbeats 800000 in
set_option maxRecDepth 5000 in
example : normalize 492 = 1971 := by decide +kernel

#guard indexStep 492 = 789
#guard indexStep 1971 = 789
#guard retainedStep 789 = 93
#guard orbit indexStep 6 492 = 0
#guard orbit retainedStep 4 492 = 0
#guard retainedStep 0 = 0

-- The second rule skips a run through two positive multiples of four.
#guard indexStep 29 = 16
#guard indexStep 16 = 4
#guard indexStep 4 = 0
#guard DeleteFour.retainedStep 29 = 0
#guard indexStep 2872 = 6135
#guard indexStep 68947 = 6135
#guard DeleteFour.normalize 2872 = 68947

#print axioms Collatz.ThreeHalves.small
#print axioms Collatz.ThreeHalves.least
#print axioms Collatz.ThreeHalves.Rows.binary
#print axioms Collatz.ThreeHalves.Run.valuation
#print axioms Collatz.DeleteEight.replace
#print axioms Collatz.DeleteEight.replace_index
#print axioms Collatz.DeleteEight.normalize_spec
#print axioms Collatz.DeleteEight.normalize_least
#print axioms Collatz.DeleteEight.normalize_idem
#print axioms Collatz.DeleteEight.retainedStep_mem
#print axioms Collatz.DeleteEight.retainedStep_bound
#print axioms Collatz.DeleteEight.stutter
#print axioms Collatz.DeleteEight.normalize_image
#print axioms Collatz.DeleteEight.simulate
#print axioms Collatz.DeleteEight.no_slower
#print axioms Collatz.DeleteEight.sample
#print axioms Collatz.DeleteEight.reaches_iff
#print axioms Collatz.DeleteEight.normalize_reaches_iff
#print axioms Collatz.DeleteEight.conjecture_iff
#print axioms Collatz.DeleteEight.normalize_period
#print axioms Collatz.DeleteEight.periodic_successor
#print axioms Collatz.DeleteEight.positive_cycle_iff
#print axioms Collatz.DeleteEight.through

#print axioms Collatz.DeleteEight.replace_strong
#print axioms Collatz.DeleteFour.replace
#print axioms Collatz.DeleteFour.replace_index
#print axioms Collatz.DeleteFour.normalize_spec
#print axioms Collatz.DeleteFour.retainedStep_mem
#print axioms Collatz.DeleteFour.no_slower
#print axioms Collatz.DeleteFour.reaches_iff
#print axioms Collatz.DeleteFour.conjecture_iff
#print axioms Collatz.DeleteFour.positive_cycle_iff
#print axioms Collatz.DeleteFour.through
