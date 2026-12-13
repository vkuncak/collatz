import Collatz.JumpBand
import Collatz.Arrivals

open Collatz Collatz.Excursion Collatz.FloorRank Collatz.JumpBand

#print axioms score_bound
#print axioms growth_score
#print axioms suffix_drop
#print axioms jump_growth
#print axioms jump_prefix_score
#print axioms jump_growth_cases
#print axioms FloorRank.deadline
#print axioms first
#print axioms First.lower
#print axioms target_le
#print axioms marked
#print axioms shift
#print axioms miss_iff
#print axioms miss_grows
#print axioms cases_of_growth
#print axioms low
#print axioms low_miss
#print axioms low_source
#print axioms flat_miss

#print axioms Arrivals.persists
#print axioms Arrivals.bound
#print axioms Arrivals.weak
#print axioms Arrivals.strict
#print axioms Arrivals.unchanged_iff
#print axioms Arrivals.period_of_unchanged
#print axioms Arrivals.repeat_of_short
#print axioms Arrivals.protected_of_flat

example : Exceptional 287 ∧ jump 287 = 431 ∧ Exceptional 431 := by decide +kernel
example : rank Nat.log2 287 = (287,0,()) ∧ rank Nat.log2 431 = (29,15,()) := by
  simp only [FloorRank.rank, TupleBound.Tuple, Prod.mk.injEq, and_true]
  decide +kernel
example : Exceptional 927 ∧ jump 927 = 991 ∧ Exceptional 991 := by decide +kernel
example : rank Nat.log2 927 = (927,0,()) ∧ rank Nat.log2 991 = (991,0,()) := by
  simp only [FloorRank.rank, TupleBound.Tuple, Prod.mk.injEq, and_true]
  decide +kernel
