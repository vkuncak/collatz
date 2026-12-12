import Collatz.ShiftBridge
import Collatz.LastCopy
import Collatz.Replay
import Collatz.RecordBound
import Collatz.InducedBound
import Collatz.InducedPeriod

open Collatz
#print axioms Shifted.arbitrarily_long
#print axioms Shifted.dropH
#print axioms Shifted.least_transfer
#print axioms Shifted.excludes_nine
#print axioms Acceleration.project_least_period
#print axioms Shifted.skip
#print axioms Shifted.skipH
#print axioms Shifted.cycles
#print axioms Shifted.cyclesH
#print axioms Shifted.conjecture_iff

example : Shifted.compress.skip (Shifted.B (8^3 * 5)) = Shifted.B (9^3 * 5) :=
  (Shifted.skip (u := 5) (by decide) 3).1

#print axioms Replay.arbitrary

#print axioms Nine.step_conjecture_iff
#print axioms Nine.positive_cycle_iff
#print axioms Nine.step_growth_iff
#print axioms Nine.step_contracts
#print axioms Nine.step_sharp_iff
#print axioms Record.spec
#print axioms Record.deadline
#print axioms Record.step_conjecture_iff
#print axioms Record.excess_bound
#print axioms Record.step_growth_iff
#print axioms Record.step_contracts
#print axioms Record.step_sharp_iff
#print axioms Record.ratio_sharp_iff
#print axioms Record.edge_iff
#print axioms Record.range_test
#eval (Nine.step 21, Record.step 21, Record.first 18)

#print axioms Record.canonical
#print axioms Record.pair_bits
#print axioms Record.final_bit
#print axioms Record.canonical_suffix
#print axioms Record.least
#print axioms Record.image_iff
#print axioms Record.core_iff
#print axioms Record.no_larger
#print axioms Record.induced_conjecture_iff
#print axioms Record.positive_cycle_iff
#print axioms Record.project_least_period
#print axioms Record.same_cycle_iff

#print axioms Record.core_ratio
#print axioms Record.core_ratio_iff
#print axioms Record.induced_growth_iff
#print axioms Record.induced_reset
#print axioms Record.canonical_contraction
#print axioms Record.canonical_sharp_iff
#print axioms Record.canonical_ratio_iff
#print axioms Record.induced_cycle_iff
#print axioms Record.induced_project_least
#print axioms Record.from_induced_least
#eval (Record.core 21, Record.induced 14, Record.induced 27)

#print axioms LastCopy.last_copy
#print axioms LastCopy.window
#print axioms LastCopy.transfer

#print axioms ShiftBridge.identity
#print axioms ShiftBridge.positive
#print axioms ShiftBridge.even_bound
#print axioms ShiftBridge.bound
#print axioms ShiftBridge.after_run
#print axioms ShiftBridge.bridge
