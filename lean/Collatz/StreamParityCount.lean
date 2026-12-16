import Collatz.StreamParityLimits
import Collatz.StreamPartner

/-!
# Replaying a small instance

Take the parity word of a 64-bit start. With no rival rises
the diagram tests exactly whether a drop has occurred. With
more rival rises the accepted set can only shrink. In the
example from [Chapter 56](Chapter56.html), the start 81,691
passes through 20 steps with a depth of seven but fails at
depth eight. We check the actual word at those two depths.
-/

namespace Collatz.Obdd

open DropScan

theorem deeper {i j x k : Nat} (l : i≤j) (a : ExactScreen j k x) :
    ExactScreen i k x :=
  fun d p v s h u => a d p v s h (by omega)

theorem decrease {w : List Bool} {i j : Nat} (a : w.length<75235) (l : i≤j)
    (h : accepts j w=true) : accepts i w=true := by
  rw [at_address,integer_iff a] at h ⊢
  exact deeper l h

def sample : List Bool := OrderWalk.digits 20 81691

theorem example_check : address sample=81691 ∧ accepts 7 sample=true ∧ accepts 8 sample=false := by
  decide +kernel

/-!
# What the 64-step diagram actually counts [NoLean]

Use no extra restriction on the initial residue modulo a power
of three. The external diagram builds from right to left.
A second program counts from left to right using integer
multipliers and minimum visitor times. Both give these counts
for the full 64-bit cube.

| Maximum competitor rises | Internal nodes | Accepted starts |
|---:|---:|---:|
| 0 | 501 | 27,542,195,013,871,668 |
| 4 | 2,817 | 19,794,435,133,341,259 |
| 8 | 33,897 | 16,151,391,531,545,618 |
| 12 | 385,190 | 15,107,022,683,661,712 |

This represents an enormous set in a small graph. A path
to yes says that the chosen tests have still left an
obligation. Many starts can share that answer and have
different final heights. For checking a larger deadline
one needs a way to continue without expanding each yes
into all the words leading to it. See the
[report](https://github.com/vkuncak/collatz/blob/main/research_report/parity_diagrams.md).

## Exercise 85.1

**Statement.** With $j\ge2$, after the parities $1,1,0$,
which ternary digits does the machine know? Would just using
$T(r)$ on the stored residue $r$ work?

<details class="proof" markdown="1">
<summary>Solution</summary>

Initially $M=1,r=0$. The first parity 1 selects 1 and
gives $2\bmod 3$. The next 1 selects 5 and gives
$8\bmod9$. Finally the even bit gives $4\bmod9$.
The starting value 3 is one example. Applying $T$ to
the initial residue 0 would incorrectly give zero.
The extra input bit selects the correct lift each time.

</details>
-/

end Collatz.Obdd
