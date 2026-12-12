import Collatz.Repetitions

open Collatz

#guard indexStep? 0 = none
#guard indexStep? 4 = none
#guard indexStep? 2 = some 0
#guard indexStep? 1 = some 6
#guard indexStep 4 = 0
#guard indexStep 113 = 4920
#guard orbit indexStep 3 7 = 0
#guard orbit landing 3 (point 7) = 20
#guard orbit landing 4 (point 7) = 1
#guard gap (peak 7) = 48
#guard (List.range 12).map indexStep = [0,6,0,0,0,9,5,8,3,24,1,3]

#eval (List.range 10).map fun k => (k, point k, gap (point k), indexStep? k, indexStep k)
#eval (List.range 9).map fun i => orbit indexStep i 1

#print axioms Collatz.landing_time_iff
#print axioms Collatz.landing_reaches_iff
#print axioms Collatz.landing_conjecture_iff
#print axioms Collatz.landing_periodic_iff
#print axioms Collatz.landing_escapes_iff
#print axioms Collatz.landing_merger_iff
#print axioms Collatz.landing_image_s
#print axioms Collatz.landing_stopping_times
#print axioms Collatz.jump_period_bound
#print axioms Collatz.gap_ge_three
#print axioms Collatz.gap_three_iff
#print axioms Collatz.short_run_iff
#print axioms Collatz.short_run_formula
#print axioms Collatz.landing_exits
#print axioms Collatz.landing_burst
#print axioms Collatz.landing_peak
#print axioms Collatz.landing_peak_large
#print axioms Collatz.landing_branch
#print axioms Collatz.landing_branch_down
#print axioms Collatz.index_exit
#print axioms Collatz.index_exact
#print axioms Collatz.index_orbit
#print axioms Collatz.index_conjecture_iff
#print axioms Collatz.index_periodic_iff
#print axioms Collatz.index_surjective
#print axioms Collatz.index_branch
#print axioms Collatz.index_short
#print axioms Collatz.index_examples
#print axioms Collatz.branch_run_iff
#print axioms Collatz.index_branch_run_iff
#print axioms Collatz.branch_run_formula
#print axioms Collatz.stress_run_iff
#print axioms Collatz.stress_run_formula
#print axioms Collatz.stress_run_bound
#print axioms Collatz.stress_run_exists
