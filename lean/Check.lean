import Collatz

open Collatz

-- Concrete examples exercise the evaluator without assuming a nontrivial cycle.
#guard ordinary 3 = 10
#guard T 3 = 5
#guard walk 5 3 = 1
#guard hitTime 20 = 0
#guard gap 20 = 6
#guard next? 20 = none
#guard next? 1 = none
#guard gap 47 = 6
#guard next? 47 = some 182
#guard next? 74 = some 20
#guard jumps 2 74 = none
#guard jumps 3 47 = some 263

-- Each additional odd step in this family stays on the 26 self-loop.
#guard hitTime (27 * 2^100 - 1) = 102

#eval [20,47,74,128,155,182,263].map fun x => (x, gap x, next? x)

#print axioms Collatz.conjecture_iff
#print axioms Collatz.edges
#print axioms Collatz.rank_drop
#print axioms Collatz.first_hit
#print axioms Collatz.one_or_twenty
#print axioms Collatz.cycle_hits_20
#print axioms Collatz.ordinary_cycle_hits_20
#print axioms Collatz.sufficient
#print axioms Collatz.gap_spec
#print axioms Collatz.first_return
#print axioms Collatz.returns_periodic
#print axioms Collatz.cycleStep_eval
#print axioms Collatz.none_iff_no_return
#print axioms Collatz.cycle_iff_return_loop
#print axioms Collatz.exists_cycle_iff
