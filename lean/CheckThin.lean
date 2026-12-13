import Collatz.FirstOverrun
import Collatz.Resets

open Collatz

#print axioms TupleBound.failure_before
#print axioms TupleBound.length_bound
#print axioms TupleBound.reaches_before
#print axioms Gap.inherited
#print axioms Gap.no_smaller
#print axioms Gap.bounded
#print axioms Gap.first
#print axioms Gap.floor
#print axioms Gap.Protected.fresh
#print axioms Gap.reduce
#print axioms Valley.last_minimum
#print axioms Valley.extract
#print axioms Capped.noCycles_of_conjecture
#print axioms Capped.escape
#print axioms Thin.Good.mark
#print axioms Thin.pick_on_escape
#print axioms Thin.transfer
#print axioms Thin.marked
#print axioms Thin.high
#print axioms Thin.separated
#print axioms Thin.global_bound
#print axioms Thin.arrive
#print axioms Thin.rank_bound
#print axioms Thin.from_selected

#print axioms TupleBound.forced
#print axioms Thin.done_of_exit
#print axioms Thin.reset_bound
#print axioms Thin.from_resets

example : Gap.Fresh (fun _ => 10) 27 := by decide +kernel
example : ¬ Gap.Fresh (fun _ => 10) 15 := by decide +kernel
example : Thin.search 63 90 2 1 = 95 := by decide +kernel
