import Collatz.WrapCut

/-!
# Chapter overview

Pick one binary digit of an integer, counting from zero at
the right. How often does the digit in position 31 (`Digit.bit`)
equal one as we follow the **exact** shortcut (`T`)?
A nontrivial cycle of length $t$ would have to show a one at
least $31t/20852$ times (`Digit.cycle31`). The first $t$ inputs
of a positive trajectory never reaching 1 obey a related bound
with a penalty for the starting size. These are restrictions
on individual trajectories. We make no randomness assumption.

Why choose 31? When this digit is zero, the next 31 low bits
are forced by the 32-bit program in [Chapter 1A](Chapter01A.html).
A small counter on that finite machine limits how many odd
steps a long stretch of zeros can contain. Too few odd steps
mean a loss of height. This chapter uses that fact to prove a
bounded search for the first set digit or a known small value
(`Digit.first31`). The computation of $T$ itself always keeps the
full numerator.
-/

/-!
# Following one bit through a trajectory

Put $L=2^b$ with $b>0$. Write $r=x\bmod L$. If the next digit
is zero, $x=r+2Lq$ for some $q$. Both numbers have the same
parity. Their shortcuts differ by $Lq$ or $3Lq$, so
$$
            T(x)\bmod L=W_{b+1}(r).
$$
If the digit is one, the next low part differs from the
prediction by $L/2$ modulo $L$. Even then the parity of the
**current** input is still correct.

Try $b=3$. The exact path $19,29,44,22$ has low parts
$3,5,4,6$. The machine sends $3$ to $5$. It sends $5$ to $0$,
while the exact next low part is $4$. The reason is that 19
has bit 3 clear and 29 has bit 3 set.

We count **inputs**, including time zero and omitting the
endpoint. The sum (`Digit.total`) gives the number $H$ of
ones in position $b$ (`Digit.hits`) and the odd count $h$
(`Digit.count`). For the exact trajectory $h$ is the familiar
`oddCount`. The same argument works for any map whose low
output agrees with $T$ at each input (`Digit.Matches`).
This includes wider machines as well (`Digit.machine_match`).
-/

namespace Collatz.Digit

def bit (b x : Nat) := x/2^b%2

def total (f g : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => g x + total f g t (f x)

abbrev hits (b : Nat) (f : Nat → Nat) := total f (bit b)

abbrev count (f : Nat → Nat) := total f (· % 2)

theorem exact_count (t x : Nat) : count T t x = oddCount t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [count,total,oddCount,← ih]

theorem wrap_count (w t x : Nat) : count (Wrap.step w) t x = Wrap.odds w t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [count,total,Wrap.odds_succ,← ih]

theorem total_add (f g : Nat → Nat) (s t x : Nat) :
    total f g (s+t) x = total f g s x + total f g t (orbit f s x) := by
  induction s generalizing x with
  | zero => simp [total,orbit]
  | succ s ih => rw [Nat.succ_add,total,total,orbit,ih,Nat.add_assoc]

theorem repeat_sum {f : Nat → Nat} {x t : Nat} (lap : orbit f t x = x)
    (g : Nat → Nat) (k : Nat) :
    total f g (k*t) x = k*total f g t x := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm,total_add,lap,ih,Nat.succ_mul,Nat.add_comm]

def Matches (b : Nat) (f : Nat → Nat) : Prop :=
  ∀ x, (f x)%2^b = Wrap.step (b+1) x

theorem exact_match (b : Nat) : Matches b T := fun _ => rfl

theorem machine_match {b w : Nat} (lim : b < w) : Matches b (Wrap.step w) := by
  intro x
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show b ≤ w-1 by omega))

theorem parity {b : Nat} (pos : 0 < b) (x : Nat) : x%2^b%2 = x%2 :=
  Nat.mod_mod_of_dvd _ (show 2 ∣ 2^b from Nat.pow_dvd_pow 2 (show 1 ≤ b by omega))

theorem follow {b : Nat} {f : Nat → Nat} (pos : 0 < b) (agree : Matches b f)
    {x : Nat} (zero : bit b x = 0) :
    (f x)%2^b = Wrap.step (b+1) (x%2^b) := by
  have d : x%2^(b+1) = x%2^b := by
    rw [Nat.pow_succ]
    have h := Nat.mod_add_div (x%(2^b*2)) (2^b)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,show x/2^b%2=0 from zero,
      Nat.mul_zero,Nat.add_zero] at h
    exact h.symm
  rw [agree,Wrap.numerator _ _ (by omega),Wrap.numerator _ _ (by omega),parity pos]
  have e : x%2^b%2^(b+1) = x%2^b :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (by omega)))
  split
  · rw [d,e]
  · rw [Nat.add_mod, Nat.mul_mod,d, Nat.add_mod (3*(x%2^b)),Nat.mul_mod 3 (x%2^b),e]

end Collatz.Digit