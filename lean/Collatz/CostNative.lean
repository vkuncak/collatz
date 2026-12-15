import Collatz.CostLevels
import Collatz.OrderNative

/-!
# More than a thousand different full periods

Return to [the finite search](results.html#r-worst-range)
of Chapter 28. At time 8,192 we found a winning
word with tag 1,243 (`Multiplier.error8192`).
The counting theorem therefore gives **at least
1,243 different horizons** through 8,192 needing
the entire binary period.

Here is the last new allowance witnessed by that
calculation. A short extra check evaluates the
optimal tag at 8,189 and 8,190. It rises from
1,242 to 1,243. So time 8,190 is the first horizon
at which arbitrarily large tables can need more
than 1,242 extra rows. Even deciding whether 1,242
suffice at that horizon requires eventual period
$2^{8190}$.

The counting result at 8,192 reuses two
`native_decide` checks. The result at 8,190 reuses
the order check and adds one numerical check.
Neither proof needs the earlier computations about
returns of small starts. These are 1,243
different **allowances** with different first failures.

**Answered in [Chapter 42](results.html#r-every-period).**
The cost $Q_n$ itself has least eventual period $2^n$
at every $n\ge5$, including the intervening dates.
That proof needs only the zero allowance and no
native calculation.
-/

namespace Collatz.Multiplier

theorem periods8192 : ManyPeriods 8192 1243 := by
  have v := (checked_order wins8192 (n:=8192) (by decide)).1
  have e := error8192
  rw [boundAt_eq] at e
  exact many_periods v (Nat.le_of_eq (errorWord_spec _).1) (Nat.le_of_eq e.symm)

theorem last_pair : boundAt 8189=1242 ∧ boundAt 8190=1243 := by native_decide

theorem first1243 : FirstExcess 8190 1242 := by
  obtain ⟨a,b⟩ := last_pair
  rw [boundAt_eq] at a b
  exact first_from_order (n:=8189) (checked_order wins8192 (by decide)).1
    (Nat.le_of_eq a) (Nat.lt_of_lt_of_eq (Nat.lt_succ_self 1242) b.symm)

theorem period8190 :
    LevelPeriod 8190 1242 (2^8190) ∧ ∀ p, LevelPeriod 8190 1242 p → 2^8190 ∣ p :=
  first1243.least

end Collatz.Multiplier
