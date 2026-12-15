import Collatz.DigitCharge

/-!
# What does the odd count buy?

An odd step multiplies the input by $(3+1/x)/2$.
If $x\ge 2^{15}$, we can bound the small extra term by
$1/32768$. The integer comparison
$$
           98305^{253} \le 32768^{253}\,2^{401}
$$
says that the numerator multiplier $3+1/x$ costs at
most $401/253$ bits. The constants let us avoid rounded
logarithms. Every step also divides by two.

Assume all $t$ inputs satisfy this lower bound (`Digit.High`).
Multiplying the one-step inequalities (`Digit.one_cost`)
gives the following bound for the endpoint $y$ (`Digit.gain`).
$$
            2^{253t}y^{253}\le 2^{401h}x^{253}.
$$
This also works for maps whose output never exceeds the exact
shortcut of the same input.

For a positive endpoint with $x\le 2^k y$, the path lost
at most $k$ bits of height in the sense of this ratio.
Cancel $y^{253}$ and compare exponents to find
$253t\le401h+253k$ (`Digit.allowance`). A return to the
original height allows $k=0$.
-/

namespace Collatz.Digit

def High (f : Nat → Nat) (t x : Nat) : Prop :=
  ∀ i, i < t → 2^15 ≤ orbit f i x

set_option exponentiation.threshold 512 in
theorem one_cost {x y : Nat} (lo : 2^15 ≤ x) (lim : y ≤ T x) :
    2^253*y^253 ≤ 2^(401*(x%2))*x^253 := by
  rw [← Nat.mul_pow]
  unfold T at lim
  split at lim
  · rename_i h
    rw [h,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
    exact Nat.pow_le_pow_left (by omega) _
  · rw [show x%2=1 by omega, Nat.mul_one]
    have a : 32768 * (2*y) ≤ 98305*x := by omega
    have b : (98305:Nat)^253 ≤ 32768^253*2^401 := by decide +kernel
    have c := Nat.pow_le_pow_left a 253
    rw [Nat.mul_pow,Nat.mul_pow 98305 x] at c
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=253) (a:=32768) (by decide))
    rw [← Nat.mul_assoc (32768^253) (2^401)]
    exact Nat.le_trans c (Nat.mul_le_mul_right _ b)

theorem gain {f : Nat → Nat} {t x : Nat}
    (lim : ∀ z, f z ≤ T z) (hi : High f t x) :
    2^(253*t)*(orbit f t x)^253 ≤ 2^(401*count f t x)*x^253 := by
  induction t generalizing x with
  | zero => simp [count,total,orbit]
  | succ t ih =>
    have a := one_cost (hi 0 (by omega)) (lim x)
    change 2^253*(f x)^253 ≤ 2^(401*(x%2))*x^253 at a
    have b := ih (x:=f x) (fun i u => hi (i+1) (by omega))
    change 2^(253*(t+1))*(orbit f t (f x))^253 ≤ 2^(401*(x%2+count f t (f x)))*x^253
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ (2^253),Nat.mul_assoc,
      Nat.mul_add,Nat.pow_add,Nat.mul_comm (2^(401*(x%2))),Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left (2^253) b) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ a

theorem allowance {f : Nat → Nat} {t x k : Nat}
    (lim : ∀ z, f z ≤ T z) (hi : High f t x) (size : x ≤ 2^k*orbit f t x)
    (pos : 0 < orbit f t x) :
    253*t ≤ 401*count f t x + 253*k := by
  have a := Nat.le_trans (gain lim hi)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 253))
  rw [Nat.mul_pow (2^k),← Nat.mul_assoc,← Nat.pow_mul,← Nat.pow_add,
    Nat.mul_comm k] at a
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right a (Nat.pow_pos pos))

end Collatz.Digit