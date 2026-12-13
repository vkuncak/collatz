import Collatz.Prefix

open Collatz

#print axioms Prefix.tree_sound
#print axioms Prefix.through
#print axioms Prefix.checked20
#print axioms Prefix.reaches20
#print axioms Prefix.ordinary20

example : Reaches T 1027431 1 :=
  Prefix.reaches20 _ (by decide) (by decide)
