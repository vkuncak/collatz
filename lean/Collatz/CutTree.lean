import Collatz.CoefficientSearch
import Collatz.DropBlocks

/-!
# A small check with exact integers

A typical word test compares a pair of powers.
For a small input, the added ones might matter.
Check these inputs directly, including all starts
$2\le x<2^{16}$. We can settle even starts and those
congruent to 1 modulo 4 in at most two steps.

For the rest put $x=3+4m$. After two steps we have
$8+9m$. In a general node (`DropScan.cutTree`) write
the starts as $x+Qm$ and the current values as $y+Pm$.
A drop at the bottom of the family with $P<Q$ proves
a drop throughout. While $P\ge Q$ we can keep splitting
$m$ into its even and odd choices. A contraction
without a drop would make the check fail.

At a leaf (`DropScan.strictScan`), track $y,P,Q$
one step at a time until a drop. Running out of fuel
also fails. This small check uses kernel reduction.
-/

namespace Collatz.DropScan
open WordGrowth WordComparison Lesson

def strictScan (x : Nat) : Nat → Nat → Nat → Nat → Bool
 | 0,_,_,_ => false
 | f+1,y,P,Q =>
    Nat.blt y x || (Nat.ble Q P && strictScan x f (step y) (slope y P) (2*Q))

def cutTree : Nat → Nat → Nat → Nat → Nat → Bool
 | 0,x,y,P,Q => strictScan x 256 y P Q
 | k+1,x,y,P,Q =>
   (Nat.blt P Q && Nat.blt y x) || (Nat.ble Q P &&
    cutTree k x (step y) (slope y P) (2*Q) &&
    cutTree k (x+Q) (step (y+P)) (slope (y+P) P) (2*Q))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem checkedSmall : cutTree 14 3 8 9 4=true := by decide +kernel

end Collatz.DropScan
