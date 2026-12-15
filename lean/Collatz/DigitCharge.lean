import Collatz.DigitLedger

/-!
# Paying for an interruption

Suppose that for **every** lower-half start $r$ and every
length $t$, the machine at width $b+1$ has odd count $h$
satisfying
$$
                  m h\le \ell t+B .
$$
Call this hypothesis `Digit.Cap`. Follow the low parts of the
true trajectory up to and **including** the first input with
bit $b$ set. All the predicted input parities agree. At the
next step restart from the actual low part.

With $H$ set bits among $t$ inputs, there are at most $H+1$
pieces. Adding their bounds gives (`Digit.transfer`)
$$
                   m h\le \ell t+B(H+1).
$$
Lean keeps the two accumulated sides $a,d$ of the inequality
separate (`Digit.Credit`). The invariant says we may still
extend the current piece by any number of machine steps.
At an interruption it suffices to spend one last step.

## Removing the extra piece on a cycle

On a closed path (`Digit.close`) the sharper bound is
$m h\le \ell t+B H$. To see why, take $B+1$ laps.
All counts multiply by $B+1$, while there is only one
final allowance $B$. A violation by even one unit on
the original lap would be too much. This argument includes
the case $H=0$.
-/

namespace Collatz.Digit

def Cap (b m l B : Nat) : Prop :=
  ∀ r, r < 2^b → ∀ t, m * Wrap.odds (b+1) t r ≤ l*t+B

def Credit (b m l B x a d : Nat) : Prop :=
  ∀ k, a + m * Wrap.odds (b+1) k (x%2^b) ≤ d + l*k + B

theorem restart {b m l B : Nat} (cap : Cap b m l B) (x : Nat) :
    Credit b m l B x 0 0 := by
  intro k
  simpa only [Nat.zero_add] using cap (x%2^b) (Nat.mod_lt _ (Nat.two_pow_pos _)) k

theorem account {b m l B : Nat} {f : Nat → Nat}
    (pos : 0 < b) (agree : Matches b f) (cap : Cap b m l B)
    {x a d : Nat} (ok : Credit b m l B x a d) (t : Nat) :
    a + m * count f t x ≤ d + l*t + B*(hits b f t x+1) := by
  induction t generalizing x a d with
  | zero =>
    have q := ok 0
    change _ + m*0 ≤ _ at q
    change _ + m*0 ≤ _+_+B*(0+1)
    omega
  | succ t ih =>
    change a + m*(x%2 + count f t (f x)) ≤ d + l*(t+1) + B*(bit b x + hits b f t (f x)+1)
    rw [Nat.mul_add,Nat.mul_succ l]
    by_cases zero : bit b x = 0
    · have next : Credit b m l B (f x) (a+m*(x%2)) (d+l) := by
        intro k
        have q := ok (k+1)
        rw [Wrap.odds_succ,parity pos, Nat.mul_add, Nat.mul_succ] at q
        rw [follow pos agree zero]
        omega
      rw [zero,Nat.zero_add]
      have q := ih next
      omega
    · have cut := ok 1
      rw [Wrap.odds_succ,parity pos] at cut
      change _ + m*(_+0) ≤ _ at cut
      rw [Nat.add_zero] at cut
      have q := ih (restart cap (f x))
      have one : bit b x = 1 := by unfold bit at *; omega
      rw [one,Nat.add_assoc 1,Nat.mul_add B 1,Nat.mul_one]
      omega

theorem transfer {b m l B : Nat} {f : Nat → Nat}
    (pos : 0 < b) (agree : Matches b f) (cap : Cap b m l B) (t x : Nat) :
    m * count f t x ≤ l*t + B*(hits b f t x+1) := by
  simpa only [Nat.zero_add] using account pos agree cap (restart cap x) t

theorem close {b m l B : Nat} {f : Nat → Nat}
    (pos : 0 < b) (agree : Matches b f) (cap : Cap b m l B)
    {t x : Nat} (lap : orbit f t x = x) :
    m * count f t x ≤ l*t + B*hits b f t x := by
  have z := transfer pos agree cap ((B+1)*t) x
  unfold count hits at *
  rw [repeat_sum lap,repeat_sum lap,Nat.mul_left_comm m (B+1),Nat.mul_left_comm l (B+1),
    Nat.mul_succ B,Nat.mul_left_comm B (B+1)] at z
  apply Nat.le_of_not_lt
  intro h
  have s := Nat.mul_le_mul_left (B+1) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ,Nat.mul_add] at s
  omega

end Collatz.Digit