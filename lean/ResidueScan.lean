/-!
# A finite budget for small starts

Below $2^{20}$ the target is to bound the sum of reciprocals
of all odd inputs up to the first 1. Use $2^{20}$ units
per whole number. Round each $2^{20}/x$ upward separately
(`ResidueBound.ticks`). The total is then an integer upper
bound, with no rounding of the trajectory itself.

The executable test (`ResidueBound.pays`) follows exact
natural-number arithmetic for at most 329 steps. It stops
on reaching 1. The remaining budget must suffice for each
new cost. Decreasing the start (`ResidueBound.test`)
requires no table of trajectories. The equality for the
whole interval is a single compiled check.
-/

namespace Collatz.ResidueBound

def ticks (x : Nat) := if x%2=0 then 0 else 1 + 1048575/x

def pays (x c : Nat) : Nat → Bool
  | 0 => x == 1
  | n+1 =>
    if x=1 then true else
    if x%2=0 then pays (x/2) c n else
    let a := 1+1048575/x
    if a ≤ c then pays ((3*x+1)/2) (c-a) n else false

def test : Nat → Bool
  | 0 => true
  | n+1 =>
    if pays (n+1) 723388 329 then test n else false

end Collatz.ResidueBound
