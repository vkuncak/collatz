import Collatz.DigitCycle

/-!
# Chapter overview

**Theorem.** Write any **14 consecutive values** of the
exact shortcut ($T$, `T`) in binary, aligning the units
digits. Take the largest value in this window
(`WordShape.height`). In each of its **12 leading
positions**, some row has a one. If the largest number
has fewer than 12 bits, all its positions are covered.

The ones can occur on different rows. For example, the
14 values from 7 are
$$
7,11,17,26,13,20,10,5,8,4,2,1,2,1.
$$
The maximum is $26=11010_2$. Their bitwise OR
(`Overflow.joined`) is $31=11111_2$.

Neither number in the theorem can be improved with
the other fixed. We will check both counterexamples
and prove the theorem for **arbitrarily large**
starting values.

[Chapter 55](Chapter55.html) covered every digit up
to the maximum, with a deadline depending on the
start. Here we keep a fixed number of leading columns
and give a short **uniform** time. The computation
grew out of a question about unsigned arithmetic,
but there is no overflow in this theorem.

-/

/-!
# Forgetting the low digits

Suppose we discard $a$ low bits. Write $D=2^a$ and
$u=\lfloor x/D\rfloor$ (`Gap.row`). We no longer
know the parity of $x$ in general. What can we say
about the next row?

* For even $x$, the next row is $\lfloor u/2\rfloor$
  (`Gap.half`).
* For odd $x$, it is either $\lfloor3u/2\rfloor$
  or $\lfloor3u/2\rfloor+1$ (`Gap.triple`).

To see the second claim write $x=Du+r$, with
$0\le r<D$. The discarded part contributes
$(3r+1)/(2D)$, strictly less than $3/2$.
The fractional part of $3u/2$ is at most $1/2$.
Together they can carry at most one into the
integer part.
-/

namespace Collatz.Gap

def row (a x : Nat) := x/2^a

variable {x a : Nat}

theorem half (par : x%2=0) : row a (T x)=row a x/2 := by
  rw [T,ite_eq_left par,row,row,Nat.div_div_eq_div_mul,Nat.mul_comm,Nat.div_div_eq_div_mul]

theorem triple (par : x%2≠0) :
    row a (T x)=3*row a x/2 ∨ row a (T x)=3*row a x/2+1 := by
  let u := row a x
  have p : 0<2^a := Nat.two_pow_pos _
  have e := Nat.mod_add_div x (2^a)
  have v := Nat.mod_lt x p
  change x%2^a+2^a*u=x at e
  have low : 3*u/2 ≤ row a (T x) := by
    rw [row,Nat.le_div_iff_mul_le p]
    have c : 3*u/2*2 ≤ 3*u := by omega
    have f := Nat.mul_le_mul_left (2^a) c
    rw [← Nat.mul_assoc,Nat.mul_comm (2^a) (3*u/2),Nat.mul_left_comm _ 3 u] at f
    unfold T
    split <;> omega
  have high : row a (T x)<3*u/2+2 := by
    rw [row,Nat.div_lt_iff_lt_mul p]
    have c : 3*u+3 ≤ (3*u/2+2)*2 := by omega
    have f := Nat.mul_le_mul_left (2^a) c
    rw [Nat.mul_add,Nat.mul_left_comm _ 3 u,← Nat.mul_assoc (2^a),Nat.mul_comm (2^a) (_+_)] at f
    unfold T
    split <;> omega
  change row a (T x)=3*u/2 ∨ row a (T x)=3*u/2+1
  omega

end Collatz.Gap
