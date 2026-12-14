import Collatz.SmallScores

/-!
# Running the small-band check

This is the optional `native_decide` input to the all-band
counter result. It checks the starts $1\le x<2^{18}$ using
`WordComparison.rowOK`. The value $k=0$ adds no starts.

There is an extra compiler trust assumption here. The high
band theorem, the infinite square-root family and the soundness
of the checker do not import this computation.
-/

namespace Collatz.WordComparison

theorem checked_scores : SmallCheck := by
  unfold SmallCheck
  native_decide

end Collatz.WordComparison

/-!
## One counter for all the bands

Here is the payoff. On **each row**, start a signed counter at
zero at the left end of a block. Add $232565518$ for each rise
and subtract $397573379$ for each fall. Keep the actual value at
the first largest score, including the left end. With blocks of
at most **2500** steps, the greatest value kept so far across
**all rows** is the running band maximum at every block boundary.
We can put a boundary at any requested deadline.

The counter needs only 64 signed bits. Orbit values can require
many more. The row starting at 387 through step 36 illustrates
the difference between the two maxima. We keep 872 at step 2
even though the row itself reaches 890 at step 29. By then a
different nine-bit start, 511, has already reached 19682.

For $k\ge19$ a power comparison certifies the 2500 steps.
For smaller bands the native check above supplies the remaining
input. One can use much longer blocks of $2^{33}$ steps if
we assume each intermediate row ($19\le k<64$) exits by step
2500. At 64 bits and up these longer blocks are already valid
without either input.

The [uniform theorems](results.html#r-uniform-counter) are in the
Mathlib project. There is no need for a convergence hypothesis
when using the short blocks.
-/
