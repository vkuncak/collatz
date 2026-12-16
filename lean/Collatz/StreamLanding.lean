import Collatz.ClassImage
import Collatz.Lift

/-!
# Chapter overview

[Chapter 64](Chapter64.html) computes each fixed power of the shortcut
map by a finite-state machine. Could the **single step** of going
straight to the next marked value be even easier? Start in the
section $27k+20$ and write $F(k)$ (`indexStep`) for the next index,
with zero for an exit. Here one step can cover an unbounded number
of shortcut steps.

We will look at a regular family of inputs (`ReturnBits.source`).
Their binary strings
have a fixed ending, preceded by any number of copies of one
two-bit block. The output on this family has a simple formula.
Even the parity of its binary length (`ReturnBits.observation`) cannot be predicted by
a finite automaton. This still holds when we promise to use
only the [sufficient class](Chapter06.html) $83\bmod128$.
-/

/-!
# Adding one copy of 10

Read these examples in ordinary written order, most significant
bit first. The inputs are $(10)^n1010011$ (`ReturnBits.source`).
The parentheses and exponent mean string repetition.

| Copies | Input | Index | Next index |
|---|---|---|---|
| 0 | 1010011 | 83 | 0 |
| 1 | 101010011 | 339 | 6 |
| 2 | 10101010011 | 1363 | 60 |
| 3 | 1010101010011 | 5459 | 546 |

When we add a block, the variable part is multiplied by four
and increased by two. This makes $3m+2$ a pure power of two.
Recall that seven steps from $27(128m+83)+20$ reach
$27(3m+2)-1$ with no earlier visit. Now every factor of two
in $3m+2$ is replaced by a three during a single climb.
-/

namespace Collatz.ReturnBits

def blocks : Nat → Nat
  | 0 => 0
  | n+1 => 4*blocks n+2

def source (n : Nat) := 128*blocks n+83

theorem forced (n : Nat) : 3*blocks n+2 = 2^(2*n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks,show 2*(n+1)+1=2*n+1+2 by omega,Nat.pow_add]
    omega

/-- The residue 26 is preserved as each factor 2 is traded for 3. -/
theorem trade (r w : Nat) (p : 0<w) :
    entry (27*(2^r*w)-1) = entry (27*(3^r*w)-1) := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    have pos := Nat.mul_pos (Nat.two_pow_pos r) p
    rw [Nat.pow_succ',Nat.mul_assoc,entry_step (by omega) (by unfold InS; omega)]
    have e : T (27*(2*(2^r*w))-1) = 27*(2^r*(3*w))-1 := by
      rw [Nat.mul_left_comm (2^r) 3]
      unfold T; split <;> omega
    rw [e,ih _ (by omega),Nat.pow_succ 3 r,Nat.mul_assoc]

theorem seven (m : Nat) :
    indexStep (128*m+83) = entry (27*(3*m+2)-1)/27 := by
  let v := 27*(3*m+2)-1
  have e : point (128*m+83)=OddSource.short v := by unfold point OddSource.short v; omega
  have h := (OddSource.short_spec (v:=v) (by unfold v; omega)).2.2.2
  rw [indexStep,e,h]

theorem exit (z : Nat) (a : z%4=3) :
    4*(entry (27*z-1)/27)+3=z := by
  have t : T (27*z-1)=(27*z-1)/2 := by unfold T; split <;> omega
  have u : T ((27*z-1)/2)=(27*z-1)/4 := by unfold T; split <;> omega
  rw [entry_step (by omega) (by unfold InS; omega),t,
      entry_step (by omega) (by unfold InS; omega),u,entry_inS (by unfold InS; omega)]
  omega

/-!
## The answer after the climb

We left $2^{2n+1}$ in the shifted input. The new factor is
$3^{2n+1}=3\cdot9^n$, which is 3 modulo 4. Two falls finish
the return. This gives an exact output law (`ReturnBits.image`).
One extra copy of 10 sends the answer $y$ to $9y+6$.
-/

theorem image (n : Nat) : 4*indexStep (source n)+3=3*9^n := by
  rw [source,seven,forced]
  have tr := trade (2*n+1) 1 (by decide)
  simp only [Nat.mul_one] at tr
  rw [tr,show 3^(2*n+1)=3*9^n by rw [Nat.pow_succ',Nat.pow_mul]]
  apply exit
  rw [Nat.mul_mod,Nat.pow_mod]
  simp

theorem grows (n : Nat) : indexStep (source (n+1))=9*indexStep (source n)+6 := by
  have a := image n
  have b := image (n+1)
  rw [Nat.pow_succ] at b
  omega

end Collatz.ReturnBits
