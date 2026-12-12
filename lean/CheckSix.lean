import Collatz.Six

open Collatz

#guard (List.range 27).filter (fun k => decide (GoodIndex k)) = [6,9,15,18,24,26]
#guard (List.range 9).map expandSix = [0,6,9,15,18,24,26,33,36]
#guard (List.range 8).map (fun n => labelSix (expandSix n)) = List.range 8
#guard packedStep 0 = 0
#guard packedStep 1 = 2
#guard packedStep 2 = 5
#guard sixStep 6 = 9
#guard good_hits.gap 6 = 2
#guard good_hits.gap 9 = 1

#eval (List.range 12).map fun n =>
  (n, expandSix n, good_hits.gap (expandSix n), sixStep (expandSix n), packedStep n)
#eval (List.range 12).map fun i => orbit packedStep i 1

#print axioms Collatz.sixRank_drop
#print axioms Collatz.sixRank_bound
#print axioms Collatz.one_or_six
#print axioms Collatz.recurrent_six
#print axioms Collatz.cycle_hits_six
#print axioms Collatz.six_sufficient
#print axioms Collatz.IndexHits.spec
#print axioms Collatz.IndexHits.sample
#print axioms Collatz.IndexHits.enumerates
#print axioms Collatz.IndexHits.reaches_iff
#print axioms Collatz.IndexHits.periodic
#print axioms Collatz.good_iff
#print axioms Collatz.good_recurrent
#print axioms Collatz.good_cycle
#print axioms Collatz.good_sufficient
#print axioms Collatz.sixStep_spec
#print axioms Collatz.label_expand
#print axioms Collatz.expand_label
#print axioms Collatz.packed_zero
#print axioms Collatz.packed_orbit
#print axioms Collatz.packed_periodic
#print axioms Collatz.packed_conjecture_iff
