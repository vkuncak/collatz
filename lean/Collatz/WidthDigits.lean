import Collatz.BinaryRoot
import Collatz.DigitSpan

/-!
# Chapter overview

The 63-bit unsigned loop has a seven-step cycle
with six odd inputs. Why does the same pattern
fail at 64 bits? One extra bit changes where the
numerator wraps (`Wrap.step`).

**Theorem.** For any nonempty word of parities,
the widths at which the machine can go around a
lap with that word are eventually periodic
(`Width.eventually_periodic`). For the word
$1111110$, the widths $w\ge2$ are **exactly**
$$
                     w\equiv1,13\pmod{25}.
$$

The test uses one small integer per position of the
word, regardless of the machine width. We can also
use the same calculation to construct exact paths
that grow while many chosen bits stay clear.
The last section connects this with
[the two-bit threshold](Chapter60.html).

[Chapter 1A](Chapter01A.html) explains unsigned
arithmetic. Recall that the numerator is reduced
**before** halving. We count a machine lap whenever
the state returns with the specified parities
(`Width.Lap`). It may repeat a shorter lap. If it
goes through 0 or 1, the actual program exits.
We check separately that the seven-step example
avoids both exits.

-/

/-!
# Computing one digit of a fraction

Take $d$ odd. The low $b$ bits of $-c/d$ mean
the unique $z$ with $0\le z<2^b$ and
$2^b\mid dz+c$ (`WordGrowth.binaryRoot`). This
definition even makes sense for negative fractions.
It requires no background in 2-adic analysis.

To find the next bit, write $q=(dz+c)/2^b$.
We keep $z$ if $q$ is even, and add $2^b$ if
$q$ is odd. Thus the next bit is $q\bmod2$.
The next quotient (`Width.peel`) is
$$
                 R_d(q)=\frac{q+d(q\bmod2)}2.
$$
Begin with $q=c$ and iterate $b$ times
(`Width.carry`). The parity of this result
is bit $b$ of the fraction (`Width.digit`).
Any ordinary solution using at least $b+1$
bits has precisely that bit (`Width.reads`).
-/

namespace Collatz.Width

open Digit WordGrowth

def peel (d c : Nat) := (c+d*(c%2))/2

abbrev carry (d c b : Nat) := orbit (peel d) b c

def digit (d c b : Nat) := carry d c b%2

variable {b c d x m : Nat}

theorem even_sum (odd : d%2=1) (c : Nat) :
    2*peel d c=c+d*(c%2) := by
  have e : (c+d*(c%2))%2=0 := by
    rw [Nat.add_mod,Nat.mul_mod,odd,Nat.mod_mod]
    omega
  unfold peel
  omega

theorem residual (odd : d%2=1) (c b : Nat) :
    d*binaryRoot d c b+c=2^b*carry d c b := by
  induction b with
  | zero => simp [carry,orbit,binaryRoot]
  | succ b ih =>
    rw [binaryRoot]
    dsimp only
    rw [ih,Nat.mul_div_cancel_left _ (Nat.two_pow_pos b),
        Nat.mul_add,Nat.add_right_comm,ih,Nat.mul_left_comm d,
        ← Nat.mul_add,Nat.pow_succ,Nat.mul_assoc]
    unfold carry
    rw [orbit_succ,even_sum odd]

theorem root_bit (odd : d%2=1) (c b : Nat) :
    binaryRoot d c (b+1)=binaryRoot d c b+2^b*digit d c b := by
  rw [binaryRoot]
  dsimp only
  rw [residual odd,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rfl

theorem lower (odd : d%2=1) (c b : Nat) :
    binaryRoot d c (b+1)<2^b ↔ digit d c b=0 := by
  have h := binaryRoot_lt d c b
  rw [root_bit odd]
  constructor
  · intro l
    apply Classical.byContradiction
    intro n
    have e : digit d c b=1 := by unfold digit at *; omega
    rw [e,Nat.mul_one] at l
    omega
  intro e
  rwa [e,Nat.mul_zero,Nat.add_zero]

theorem reads (odd : d%2=1) (v : 2^(b+1)∣d*x+c) : bit b x=digit d c b := by
  have r : binaryRoot d c (b+1)=x%2^(b+1) := by
    apply (binaryRoot_eq odd (Nat.mod_lt _ (Nat.two_pow_pos _))).mpr
    rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd v
  have q := (part b x).symm.trans r.symm
  rw [root_bit odd] at q
  have h := congrArg (· / 2^b) q
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos b)),
      Nat.div_eq_of_lt (binaryRoot_lt _ _ _)] at h
  exact Nat.add_left_cancel h

end Collatz.Width
