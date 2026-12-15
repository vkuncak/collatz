import Collatz.DigitTrace

/-!
# What can one see, and when?

For the exact map, once the threshold $2^{63}$ has been
reached, bit 63 must eventually be seen. Conversely,
seeing this bit already witnesses reaching the threshold
(`Digit.seen_below`). The Mathlib theorem `Machine.sees63`
supplies the hypothesis. Thus a question about the
largest value is equivalent to a question about one
column of the binary expansion.

Powers of two give a limit on deadlines. For
$x=2^{b+k}$ the first one in column $b$ occurs exactly
at time $k$ (`Digit.delay`). No bound $c k+C_b$ with
$c<1$ can work uniformly. The example does not require a
large additive term.

## Exercise 53.1

**Statement.** Start the 9-bit machine at 47. Its
period is 14. Can a positive integer imitate one lap
and fail to imitate two? Can an exact orbit imitate a
64-bit machine after the machine has reached zero?

<details class="proof" markdown="1">
<summary>Solution</summary>

The least starts for one and two laps are $6\,291\,503$
and $87\,189\,094\,447$ (`Digit.nine_bits`). Since the
second is larger, the first cannot imitate two laps.
After one lap the first has reached $22\,674\,991$,
which is 47 modulo 512.

For the second question take $r=6\,148\,914\,691\,236\,517\,205$.
The unsigned numerator is zero. The least start following
the machine through time eight is
$1\,574\,122\,160\,956\,548\,404\,565$.
The exact value at time eight is $2^{64}$, projecting
to zero. At time nine it is $2^{63}$, already visible
(`Digit.zero_example`).

</details>

**Open question.** Can the additive term in
`Digit.high_hit` at position 63 be made small enough
to locate a visit efficiently?
-/

namespace Collatz.Digit

theorem halves (x n : Nat) : walk n (2^n*x) = x := by
  induction n with
  | zero => simp [walk,orbit]
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,walk,orbit,T,ite_eq_left (by omega)]
    have e : 2*(2^n*x)/2=2^n*x := by omega
    rw [e]
    exact ih

theorem delay (b k : Nat) :
    let x := 2^(b+k)
    2^b ≤ x ∧ x < 2^(b+1+k) ∧ bit b (walk k x) = 1 ∧
      ∀ i < k, bit b (walk i x) = 0 := by
  dsimp only
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_lt_pow_right (by decide) (by omega),?_,?_⟩
  · rw [Nat.add_comm b k,Nat.pow_add,halves,bit,Nat.div_self (Nat.two_pow_pos _)]
  · intro i p
    have e : 2^(b+k) = 2^i*(2^b*(2*(2^(k-i-1)))) := by
      rw [← Nat.pow_succ',← Nat.pow_add,← Nat.pow_add]
      congr 1
      omega
    rw [e,halves,bit,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    omega

theorem with_bit {b x : Nat} (sep : Faithful b) (high : 2^b ≤ x) :
    ∃ t ≤ x.log2+1-(b+1)+2^(b+1), bit b (walk t x) = 1 := by
  apply high_hit sep high
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))

theorem seen_below {b x : Nat} (sep : Faithful b) :
    (∃ t, 2^b ≤ walk t x) ↔ ∃ i, bit b (walk i x) = 1 := by
  constructor
  · rintro ⟨t,l⟩
    obtain ⟨i,_,h⟩ := with_bit sep l
    exact ⟨t+i, by rw [walk,orbit_add];exact h⟩
  · rintro ⟨i,h⟩
    refine ⟨i,Nat.le_of_not_lt (fun l => ?_)⟩
    rw [bit,Nat.div_eq_of_lt l] at h
    contradiction

theorem nine_bits :
    seed 8 47 14 = 6291503 ∧ walk 14 6291503 = 22674991 ∧
    seed 8 47 28 = 87189094447 ∧ walk 28 87189094447 = 1132523918383 := by
  decide +kernel

theorem zero_example :
    seed 63 6148914691236517205 8 = 1574122160956548404565 ∧
    walk 8 1574122160956548404565 = 2^64 ∧
    walk 9 1574122160956548404565 = 2^63 := by decide +kernel

end Collatz.Digit
