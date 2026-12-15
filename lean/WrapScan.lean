/-!
# Running the unsigned loop

This is a separate finite dynamical system. In particular,
this checker does **not** certify any range of the Collatz
conjecture. In `Wrap.step32` multiplication and addition use
unsigned 32-bit arithmetic. Division therefore sees a numerator
that can already have wrapped around to a smaller number.

To support induction it suffices to detect **one** visit to a
number strictly below the start (`Wrap.drops`). Try successive
starts spaced four apart (`Wrap.scan`). We will prove why just
one residue class needs this test.
-/

namespace Collatz.Wrap

@[inline] def step32 (x : UInt32) : UInt32 :=
  if x % 2 == 0 then x / 2 else (3*x+1) / 2

def drops (x y : UInt32) : Nat → Bool
  | 0 => false
  | n+1 =>
    let z := step32 y
    if z < x then true else drops x z n

def scan (x : UInt32) : Nat → Bool
  | 0 => true
  | n+1 => drops x x 214 && scan (x+4) n

end Collatz.Wrap
