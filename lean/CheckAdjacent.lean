import Collatz.FourHalves

open Collatz

-- The two values have different run lengths but identical first landings.
#guard landing 560 = landing 74
#guard indexStep 20 = indexStep 2
#guard indexStep 36 < 36
#guard indexStep 4 = indexStep 0

#print axioms Collatz.adjacent_lower_iff
#print axioms Collatz.adjacent_upper_iff
#print axioms Collatz.adjacent_merger
#print axioms Collatz.adjacent_eventually
#print axioms Collatz.FourHalves.smaller
#print axioms Collatz.FourHalves.least
#print axioms Collatz.FourHalves.sufficient_iff
#print axioms Collatz.FourHalves.index_least
#print axioms Collatz.FourHalves.index_sufficient_iff
