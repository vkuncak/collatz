import Collatz.TwelveRows

/-!
# Checking a proposed list of phases

Of the 32768 rows, 16376 meet the interval and bit
conditions. Only 32 are labelled with a phase. The
first 18 correspond to the seven rows of this table.

| Phase | Possible row | Required input |
|---:|---:|---|
| 0 | 11776–11777 | Odd |
| 1 | 17664–17665 | Odd |
| 2 | 26497–26498 | Odd |
| 3 | 6978–6979 | Odd |
| 4 | 10467–10469 | Odd |
| 5 | 15701–15703 | Odd |
| 6 | 23552–23555 | Even |

Label the other 14 with phase 7, requiring odd
inputs. Check two finite facts (`Twelve.pass`).

1. No path of 29 steps stays entirely unclassified.
2. From a classified row, allow an arrow only if
   its destination admits a further 23 steps.
   Every such arrow obeys the required parity
   and advances to the prescribed phase.

The lengths 29 and 23 are sufficient. The proof
(`Twelve.checked`) uses `native_decide`. See its
[dependencies](https://github.com/vkuncak/collatz/blob/main/lean/twelve_verification.txt)
and an [independent reproduction](https://github.com/vkuncak/collatz/blob/main/research_directions/inverse-error-2026-12-15/check_twelve.py).
-/

namespace Collatz.Twelve

theorem checked : pass=true := by native_decide

end Collatz.Twelve
