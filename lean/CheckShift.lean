import Collatz.Replay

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
