import Collatz.BinaryCount
import Collatz.PeriodicBounds

open Collatz Collatz.Sparse Collatz.Modification

#guard (List.range 64).filter (fun x => decide (Change x)) = [3,7,11,15,23,27,31,39,47,59,63]
#guard (List.range 7).map (fun n => orbit step n 27) = [27,14,7,4,2,1,2]
#guard periodicStep 4 15 = 8
#guard periodicStep 4 4 = 2
#guard periodicStep 4 1 = 2
#eval (List.range 12).map fun i => countIn (periodicChange (i+1)) 0 (2^(i+1))
#eval (List.range 14).map fun i => orbit step i 97

#print axioms Collatz.Modification.Budget.preserve
#print axioms Collatz.Modification.Budget.converges
#print axioms Collatz.Modification.Budget.hit_bound
#print axioms Collatz.Modification.recurrentWith
#print axioms Collatz.Modification.change_iff
#print axioms Collatz.Modification.changed_iff
#print axioms Collatz.Modification.Change.odd
#print axioms Collatz.Modification.descent
#print axioms Collatz.Modification.convergence_bound
#print axioms Collatz.Modification.converges
#print axioms Collatz.Modification.periodic
#print axioms Collatz.Modification.hit_bound
#print axioms Collatz.Modification.recurrent
#print axioms Collatz.Modification.sufficient
#print axioms Collatz.Modification.binary_weight_sum
#print axioms Collatz.Modification.binary_count
#print axioms Collatz.Modification.change_interval
#print axioms Collatz.Modification.change_density
#print axioms Collatz.Modification.periodic_count
#print axioms Collatz.Modification.periodic_density_zero
#print axioms Collatz.Modification.periodicStep_changed
#print axioms Collatz.Modification.periodicStep_formula
#print axioms Collatz.Modification.periodicChange_period
#print axioms Collatz.Modification.periodicEdge_iff
#print axioms Collatz.Modification.periodic_drop
#print axioms Collatz.Modification.periodic_margin
#print axioms Collatz.Modification.periodic_closed_walk
#print axioms Collatz.Modification.periodic_bounded
#print axioms Collatz.Modification.periodic_eventual
#print axioms Collatz.Modification.periodic_repeats
#print axioms Collatz.Modification.periodic_cycle_bound
