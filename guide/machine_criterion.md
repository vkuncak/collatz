# Can a property of exact walks decide the unsigned loop?

[Chapter 57](../lean/book/Chapter57.html) ·
[Proofs](../research_report/machine_criterion.md) ·
[Lean dependencies](../lean/charge_verification.txt)

Write the exact shortcut trajectory in binary, one row
per input. Look down two columns, the ones place and
the place worth $2^{63}$. Use this score for each row.

* Add 2 if the integer is odd.
* Subtract 3 if the integer is even.

Stop counting after any number $t$ of inputs. If $h$
were odd, the total is $5h-3t$.

**The 64-bit question in exact arithmetic.** Is there a
fixed upper bound on the total on segments where bit 63
is always clear? We allow any length and any positive
starting integer, with no upper limit on its size.

Yes would mean **all** 64-bit inputs stop under the
[unsigned convention](machine_words.md). No would mean
**some** 64-bit input runs forever. Both directions
are [formalized](../lean/Collatz/ScoreBridge.lean).
The answer is still open here.

## Why it works

The low 64 bits of a path missing bit 63 follow the
unsigned loop. Conversely, a finite path on the lower
half of the machine can be reproduced on an entire
[progression of exact starts](bit_readings.md). This
preserves all parities and keeps the bit clear. The
two searches have the same largest score, or both
are unbounded.

If the program always stops, the initial part is
uniformly bounded in length by the size of the
state space. On continuing after exit, the score
cannot gain more than 2.

If it can fail, take the least failing input.
No later state is smaller. To maintain that
height, even with the added ones, the path must
have at least $32i/53$ odd inputs among its first
$i$ at **every** time $i$. Each overflow can only
make maintaining height harder. This forces the
score to grow at least as $i/53$.

## A test with interruptions

Count $H_b$ inputs with bit $b$ set. A bound $B$
when this count is zero gives
$$
                    5h\le3t+B(H_b+1)
$$
on all exact walks. Break after each set bit
and restart the low-word comparison. The
[transfer proof](digit_frequency.md) explains why the
parity of the input at the break is still counted
correctly. The best $B$ is the same in both versions.

* For **bit 31** the best $B$ is exactly 104.
  The [witness](../lean/Collatz/ExactCharges32.lean)
  is a 184-bit integer and the uniform upper bound
  uses one compiled check.
* For **bit 63**, one sufficiently strong estimate
  at a single length would suffice. Find a length
  $n$ at which every exact segment with this bit
  clear has $401h<253n$. This is
  [equivalent](../lean/Collatz/ExactCharges64.lean)
  to termination. A failure would force an entire
  class of counterexamples for every chosen length.

The [95-value result](high_band.md) restricts the two
columns next to bit 63 as well. It supplies a sharp
deadline on that smaller set. It does not by itself
bound the score on unrestricted runs missing bit 63.

For a version using only the heights of iterates, see
[the peak and first-drop tests](missing_height.md).
