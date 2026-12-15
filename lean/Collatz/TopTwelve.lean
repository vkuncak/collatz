import Collatz.TopTest
import Collatz.OverflowBits

/-!
# Two sharp constants

The result holds for any window of at least 14 values.
In Lean, `Gap.Leading` uses the number $n$ of **steps**,
so `Gap.top_twelve` has the hypothesis $n\ge13$.
Equivalently, the bitwise OR starts with 12 ones,
or consists entirely of ones if shorter
(`Gap.leading_ones`).

| Change | First value | Number of values | Maximum | Missing position |
|---|---:|---:|---:|---:|
| Use a shorter window | 164022 | 13 | 788210 | 8 |
| Ask for one more position | 14563 | 14 | 32768 | 3 |

Both counterexamples are checked by kernel reduction
(`Gap.thirteen_values`, `Gap.thirteen_bits`).

## Exercise 59.1

**Statement.** Can the second example be checked
without listing fourteen long binary expansions?

<details class="proof" markdown="1">
<summary>Solution</summary>

The path begins $14563,21845,32768$. The first
two numbers are 3 and 5 modulo 16. The remaining
twelve entries are $2^{15},2^{14},\ldots,2^4$.
Thus none of them has bit 3 set. That position is
the thirteenth from the top.

</details>

**Open question.** As we ask for more leading
positions, how does the shortest sufficient
window grow?
-/

namespace Collatz.Gap

open Digit Overflow WordShape

def Leading (k n x : Nat) : Prop :=
  ∀ b, 2^b≤height x n → height x n<2^(b+k) → (joined x n).testBit b=true

variable {b n x : Nat}

theorem top_twelve_of (ok : verifiedTop=true) (long : 13≤n) :
    Leading 12 n x := by
  intro b high low
  rw [column_spec]
  by_cases small : x<2^b
  · obtain ⟨i,s,h⟩ := crossed (t:=peakTime x n) small high
    exact ⟨i,Nat.le_trans s (peak_spec x n).1,h⟩
  apply Classical.byContradiction
  intro no
  have z : ZeroRun b n x := by
    intro i v
    have c : bit b (walk i x)≠1 := fun e => no ⟨i,v,e⟩
    unfold bit at *
    omega
  apply stop_top (b:=b) (x:=x) ok
  intro i l
  have u := Nat.le_trans l long
  exact ⟨z.high (Nat.le_of_not_lt small) _ u,
    Nat.lt_of_le_of_lt ((peak_spec x n).2.1 i u) low,z _ u⟩

theorem top_twelve (long : 13≤n) : Leading 12 n x :=
  top_twelve_of checkedTop long

theorem leading_ones (pos : 0<x) (long : 13≤n) :
    let k := (height x n).log2+1
    joined x n >>> (k-12) = (2^k-1) >>> (k-12) := by
  intro k
  have h : 0<height x n := Nat.lt_of_lt_of_le pos ((peak_spec x n).2.1 0 (by omega))
  have high : height x n<2^k := by
    apply Nat.lt_of_not_ge
    intro q
    exact Nat.not_succ_le_self _ ((Nat.le_log2 (Nat.ne_of_gt h)).mpr q)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  constructor
  · intro v
    obtain ⟨j,l,g⟩ := (column_spec ..).mp v
    apply Nat.lt_of_not_ge
    intro t
    have m := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt ((peak_spec x n).2.1 _ l) high)
      (Nat.pow_le_pow_right (by decide) t)
    rw [bit,Nat.div_eq_of_lt m] at g
    contradiction
  intro t
  refine top_twelve long _ ?_ (Nat.lt_of_lt_of_le high
    (Nat.pow_le_pow_right (by decide) (by omega)))
  exact (Nat.le_log2 (Nat.ne_of_gt h)).mp (Nat.le_of_lt_succ t)

theorem thirteen_values : height 164022 12=788210 ∧
    (joined 164022 12).testBit 8=false := by decide +kernel

theorem thirteen_bits : height 14563 13=32768 ∧
    (joined 14563 13).testBit 3=false := by decide +kernel

theorem sharp_time : ¬Leading 12 12 164022 := by
  intro h
  have a := h 8 (by decide +kernel) (by decide +kernel)
  exact Bool.noConfusion (thirteen_values.2.symm.trans a)

theorem sharp_width : ¬Leading 13 13 14563 := by
  intro h
  have a := h 3 (by decide +kernel) (by decide +kernel)
  exact Bool.noConfusion (thirteen_bits.2.symm.trans a)

end Collatz.Gap
