import Collatz.TopFraction

/-!
# What if we start only at odd numbers?

Try the eight starts from 8 through 15. After three
shortcut steps the column reads
$$
1,\ 11,\ 4,\ 13,\ 5,\ 5,\ 17,\ 53.
$$
Keeping only the odd starts gives $11,13,5,53$.
Deleting half the rows removes **three** different
values. The number of values lost never exceeds **six**,
no matter how long the column. We will prove this for
every block of $2^t$ consecutive starts beginning at
a positive multiple of $2^t$.

Recall the [digits of a path](results.html#r-fall-digits).
At each rise count the preceding falls. Read these counts
from last to first (`Fibers.levels`). For example the word
$10100$ gives $[1,0]$. A path starts at an odd number
precisely when it begins with a rise. That means its
digit list contains a zero.

We can ask the whole question with lists. Fix the fall
budget $d$ exactly. Which lists have a partner with the
same height and a zero digit? A list may be its own
partner. Use the carry test (`Fibers.pass`) with initial
carry zero. Recall that `Fibers.legal` requires weakly
decreasing digits with the first at most the budget.
-/

namespace Collatz.Fibers

def SameDigits (u v : List Nat) :=
  u.length = v.length ∧ pass u v 0 = true

def OddCopy (d : Nat) (u : List Nat) : Prop :=
  ∃ v, legal d v ∧ 0 ∈ v ∧ SameDigits u v

theorem same_digits_value {u v : List Nat} (l : u.length = v.length) :
    SameDigits u v ↔ value u % 3^u.length = value v % 3^u.length := by
  rw [SameDigits,and_iff_right l,passes l,← Int.natCast_inj,Int.natCast_emod,
    Int.natCast_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.natCast_pow]
  simp [difference,Int.dvd_iff_emod_eq_zero]

theorem SameDigits.refl (u : List Nat) : SameDigits u u :=
  (same_digits_value rfl).2 rfl

theorem SameDigits.symm {u v : List Nat} (p : SameDigits u v) : SameDigits v u := by
  rw [same_digits_value p.1.symm,← p.1]
  exact ((same_digits_value p.1).mp p).symm

theorem SameDigits.trans {u v w : List Nat} (p : SameDigits u v) (q : SameDigits v w) :
    SameDigits u w := by
  rw [same_digits_value (p.1.trans q.1),(same_digits_value p.1).mp p,p.1]
  exact (same_digits_value q.1).mp q

theorem SameDigits.cons {u v : List Nat} (p : SameDigits u v) (a : Nat) :
    SameDigits (a::u) (a::v) :=
  ⟨by simp [p.1],by rw [cancel_head]; exact p.2⟩

theorem SameDigits.oddCopy {u v : List Nat} {d : Nat}
    (p : SameDigits u v) (q : OddCopy d v) : OddCopy d u := by
  obtain ⟨w,l,z,s⟩ := q
  exact ⟨w,l,z,p.trans s⟩

theorem OddCopy.cons {a d : Nat} {u : List Nat}
    (p : OddCopy a u) (b : a≤d) : OddCopy d (a::u) := by
  obtain ⟨v,h,z,s⟩ := p
  exact ⟨a::v,⟨b,h⟩,List.mem_cons_of_mem _ z,s.cons _⟩

/-!
## How to introduce a zero

A single digit records only $2^a\bmod3$, hence only
the parity of $a$. An even final digit can be changed
to zero. A common initial segment of the two lists
leaves the carry at zero.
-/

theorem two_at_three (a : Nat) : 2^a%3=1+a%2 := by
  induction a with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih,show 2%3=2 by decide]
    by_cases h : n%2=0
    · rw [h]; omega
    · rw [show n%2=1 by omega]; omega

theorem last_parity {a b : Nat} (e : a%2=b%2) : SameDigits [a] [b] := by
  apply (same_digits_value (u:=[a]) (v:=[b]) rfl).mpr
  simpa [value,two_at_three] using e

theorem repeat_last (a n : Nat) (p : a%2=0) :
    SameDigits (List.replicate (n+1) a) (List.replicate n a ++ [0]) := by
  induction n with
  | zero => exact last_parity p
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ (n:=n),List.cons_append]
    exact ih.cons _

theorem repeat_end_legal {a d : Nat} (b : a≤d) (n : Nat) :
    legal d (List.replicate n a ++ [0]) := by
  induction n generalizing d with
  | zero => exact ⟨Nat.zero_le _,trivial⟩
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ⟨b,ih (Nat.le_refl _)⟩

theorem even_repeat {a d : Nat} (b : a≤d) (p : a%2=0) (n : Nat) :
    OddCopy d (List.replicate (n+1) a) :=
  ⟨_,repeat_end_legal b n,by simp,repeat_last a n p⟩

theorem lower_copy {b d : Nat} (l : b+2≤d) (p : b%2=0) (n : Nat) :
    OddCopy d ((b+2)::List.replicate n (b+1)) := by
  have e : SameDigits ((b+2)::List.replicate n (b+1)) (List.replicate (n+1) b) :=
    ⟨by simp,bridge ..⟩
  exact e.oddCopy (even_repeat (by omega) p n)

/-!
With two digits the test uses modulus nine. If $a\ge5$
we can always change $[a,1]$ to $[c,0]$. Take $c=a-2$
for even $a$, and $c=a-4$ for odd $a$. The difference
of the two numerators is $3+6\cdot2^c$ or $3+30\cdot2^c$.
Each is divisible by nine in its respective case.
-/

theorem two_digit_shift {a d : Nat} (b : a≤d) (p : 5≤a) :
    OddCopy d [a,1] := by
  have use (c : Nat) (l : c≤a) (e : (6+2*2^a)%9=(3+2*2^c)%9) :
      OddCopy d [a,1] := by
    refine ⟨[c,0],⟨Nat.le_trans l b,Nat.zero_le _,trivial⟩,by simp,?_⟩
    apply (same_digits_value (u:=[a,1]) (v:=[c,0]) rfl).mpr
    simpa [value,Nat.pow_add] using e
  by_cases h : a%2=0
  · obtain ⟨m,rfl⟩ : ∃ m, a=m+2 := ⟨a-2,by omega⟩
    apply use m (by omega)
    have := two_at_three m
    rw [Nat.pow_add]
    omega
  · obtain ⟨m,rfl⟩ : ∃ m, a=m+4 := ⟨a-4,by omega⟩
    apply use m (by omega)
    have := two_at_three m
    rw [Nat.pow_add]
    omega

/-!
## Spending two more units of the budget

Suppose the entire list consists of $b$'s with $b=1$ or
$b=3$. If we have two or more digits and the budget allows
$b+2$, try the following replacement. Superscripts here
denote repetition.
$$
  b^{n+2}\quad\longleftrightarrow\quad (b+2)(b+1)^n 0 .
$$
The first comparison produces the carry $2^b$. Each
middle comparison repeats it. At the very end the new
numerator is $1+2^b$, divisible by three for odd $b$.
This is where the zero comes from.
-/

theorem zero_tail {b : Nat} (odd : b=1 ∨ b=3) (n : Nat) :
    pass (List.replicate n (b+1) ++ [0]) (List.replicate (n+1) b) (offset (b+1) b) := by
  induction n with
  | zero => rcases odd with rfl|rfl <;> decide
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.replicate_succ (n:=n+1),pass,
      ite_eq_left (on_loop ..).1,(on_loop ..).2]
    exact ih

theorem raised_copy {b d : Nat} (l : b+2≤d) (odd : b=1 ∨ b=3) (n : Nat) :
    OddCopy d (List.replicate (n+2) b) := by
  refine ⟨(b+2)::(List.replicate n (b+1) ++ [0]),
    ⟨l,repeat_end_legal (by omega) _⟩,by simp,SameDigits.symm ⟨by simp,?_⟩⟩
  rw [List.replicate_succ,pass,ite_eq_left (first_carry b).1,(first_carry b).2]
  exact zero_tail odd _

/-!
## Exercise 17.2

**Statement.** Work out this replacement at $b=1$, $n=1$.
Write down both paths in chronological order for $d=3$.

<details class="proof" markdown="1">
<summary>Solution</summary>

The lists are $[1,1,1]$ and $[3,2,0]$. They give
$011100$ and $100101$. The first starts at an even
number, the second at an odd number. Both use exactly
three falls, with the last two falls of the first
path coming after all its rises.

</details>
-/

end Collatz.Fibers
