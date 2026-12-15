import Collatz.BracketTime

/-!
# The exact answer through 8,192 steps

**Theorem with native checks.** For every deadline $n$
from zero through 8,192, the largest possible error in
the inverse estimate of the least starting value is
the tag of the word ending with a rise (the empty word
at zero). Arbitrarily large targets attain that error.
At time 8,192 it is **1,243 rows**.

| Shortcut steps | Rises in the chosen word | Largest error |
| ---: | ---: | ---: |
| 5 | 4 | 1 |
| 51 | 33 | 8 |
| 100 | 64 | 15 |
| 500 | 316 | 76 |
| 1,000 | 632 | 151 |
| 2,048 | 1,293 | 311 |
| 4,096 | 2,585 | 621 |
| 8,192 | 5,169 | 1,243 |

The table is from a separate program (`verify.mjs`) in
the research log for 15 December.
The general Lean theorem `Multiplier.maximum_range` uses
three `native_decide` checks. They cover the rivals,
the exponent brackets, and the starting inputs below
2,025,395. A fourth checks the last numerical value.
They add trust in compiled evaluation. [The result at
51 steps](Chapter27.html) uses kernel reduction alone.

A large error here means a discrepancy in **rows**,
at a target chosen to expose it. These targets need
not be running maxima of a given table. The winning
words at different depths need not be the path of a
single positive starting integer.
-/

namespace Collatz.Multiplier

open FirstRows

theorem wins8192 : checkOrder 8191=true := by native_decide

theorem bracket8192 : bracket 2025395 1 0 8192=true := by native_decide

theorem returns8192 : ∀ x : Fin 2025395, returnTest x.val 8192 x.val 1 1=true := by
  native_decide

theorem maximum_range {n : Nat} (d : n≤8192) (B : Nat) :
    (∀ y, excess n y≤tag (errorWord n)) ∧ ∃ y, B<y ∧ excess n y=tag (errorWord n) := by
  rw [← boundAt_eq]
  exact checked_max wins8192 bracket8192 (by decide) returns8192 d B

theorem error8192 : boundAt 8192=1243 := by native_decide

theorem maximum8192 (B : Nat) :
    (∀ y, excess 8192 y≤1243) ∧ ∃ y, B<y ∧ excess 8192 y=1243 := by
  rw [← error8192,boundAt_eq]
  exact maximum_range (Nat.le_refl _) B

/-!
**Open question** Does the order win at every deadline?
A first failure would have to pass all the restrictions
of this chapter. A finite calculation cannot exclude
failures beyond its own horizon. Even if the answer is
yes, extending the upper bound to *small* targets at
arbitrary times still needs an argument.
-/

end Collatz.Multiplier
