import Collatz.SingleClass

open Collatz

-- One image, with the same odd source forced by the sharp bound.
example : indexStep 30 = 87 ∧ indexStep 4435 = 87 := by decide +kernel
example : ClassImage.representative 87 = 4435 := by decide +kernel
example : SingleClass.G 3 = 9 := by decide +kernel

#guard OddSource.direct.normalize 30 = 4435
#guard OddSource.direct.normalize 142 = 20563
#guard indexStep 142 = 180
#guard indexStep 20563 = 180
#guard OddSection.preimage 0 = 83
#guard OddSection.preimage 1 = 2163315
#guard gap (point (OddSection.preimage 3970)) = 25
#guard indexStep 7 = 8
#guard indexStep 1491 = 8
#guard SingleClass.normalize 7 = 1491
#guard SingleClass.R 339 = 1107
#guard SingleClass.R 1107 = 1875
#guard SingleClass.G 9 = 15
#guard SingleClass.G 15 = 24
#guard SingleClass.G 0 = 0
#guard Selected.H 4435
#guard Selected.direct.normalize 30 = 4435
#guard !(decide (Selected.H 83))

#print axioms Collatz.OddSection.odd
#print axioms Collatz.OddSection.land
#print axioms Collatz.OddSection.right
#print axioms Collatz.OddSection.deadline
#print axioms Collatz.OddSection.odd_steps
#print axioms Collatz.OddSection.size
#print axioms Collatz.OddSource.source_spec
#print axioms Collatz.OddSource.pick_spec
#print axioms Collatz.OddSource.replace_index
#print axioms Collatz.OddSource.universal_spec
#print axioms Collatz.OddSource.single_class
#print axioms Collatz.ClassImage.left
#print axioms Collatz.ClassImage.right
#print axioms Collatz.ClassImage.injective
#print axioms Collatz.ClassImage.avoids
#print axioms Collatz.ClassImage.image_iff
#print axioms Collatz.ClassImage.chosen
#print axioms Collatz.ClassImage.even
#print axioms Collatz.Deletion.Direct.orbit_image
#print axioms Collatz.Deletion.Direct.orbit_zero_iff
#print axioms Collatz.Deletion.Direct.normalize_bound
#print axioms Collatz.Deletion.Direct.period_iff
#print axioms Collatz.Deletion.Direct.positive_cycle_iff
#print axioms Collatz.Deletion.Direct.reaches_iff
#print axioms Collatz.OddSource.same_time
#print axioms Collatz.OddSource.odd_map
#print axioms Collatz.OddSource.bound
#print axioms Collatz.OddSource.odd_iff
#print axioms Collatz.SingleClass.bound
#print axioms Collatz.SingleClass.closed
#print axioms Collatz.SingleClass.reaches_iff
#print axioms Collatz.SingleClass.no_slower
#print axioms Collatz.SingleClass.positive_cycle_iff
#print axioms Collatz.SingleClass.through
#print axioms Collatz.SingleClass.sufficient
#print axioms Collatz.SingleClass.decode_orbit
#print axioms Collatz.SingleClass.G_zero
#print axioms Collatz.SingleClass.G_reaches
#print axioms Collatz.SingleClass.G_conjecture
#print axioms Collatz.SingleClass.G_positive_cycle
#print axioms Collatz.Selected.pick
#print axioms Collatz.Selected.closed
#print axioms Collatz.Selected.through
#print axioms Collatz.Selected.sufficient
#print axioms Collatz.Selected.unique_source
