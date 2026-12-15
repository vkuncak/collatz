import WrapScan

/-!
# Checking a bound on the odd count

We now need one **finite** fact to use the previous results
with $b=31$. The following program runs the auxiliary
unsigned machine from [Chapter 1A](Chapter01A.html).
There is no simulated overflow on the exact trajectory.

Keep a running score $5h-3t$. An odd input adds 2 and an
even input subtracts 3. Stop successfully at the first
nonpositive score. Reject a score above 104 or a computation
that runs out of fuel (`Wrap.audit`). A score zero after a
positive number of steps is a successful stop, since we can
start a fresh test on the next input.

To avoid signed arithmetic we form $e=s+5(x\bmod 2)$ first.
If $e\le3$, the new score would be nonpositive. Otherwise
check $e\le107$ before keeping $e-3$. The current score $s$
is at most 104, so even $e$ is at most 109. The wrapping
arithmetic in `Wrap.step32` is intentional. The score itself
cannot wrap.

One traversal (`Wrap.tally`) tests $2^{29}$ starts of the
form $3+4i$, spending at most 720 steps per test. It needs
no table of visited states.
-/

namespace Collatz.Wrap

def audit (x s : UInt32) : Nat → Bool
  | 0 => false
  | n+1 =>
    let e := s+5*(x%2)
    if e ≤ 3 then true
    else e ≤ 107 && audit (step32 x) (e-3) n

def tally (x : UInt32) : Nat → Bool
  | 0 => true
  | n+1 => audit x 0 720 && tally (x+4) n

end Collatz.Wrap
