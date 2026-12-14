import Collatz.LongDigit

namespace Collatz.Fibers

/-!
# What does the last step contribute?

Fix the number of falls $d$ and rises $h$, both positive.
Partition the heights by the last step. If the last step
is a rise then the first digit in our reversed list
(`Fibers.levels`) is $d$. Otherwise at least one fall
comes after every rise, so that digit is smaller than $d$.

Within either part we may erase the common last step
before comparing heights. Erasing a common final rise removes
an equal first digit. Erasing a common final fall lowers the
ceiling by one without changing any digits.
-/

theorem cancel_head (a : Nat) (u v : List Nat) :
    pass (a::u) (a::v) 0 = pass u v 0 := by
  simp [pass,num,offset]

theorem repeat_legal {a d : Nat} (p : a ≤ d) (h : Nat) :
    legal d (List.replicate h a) := by
  induction h generalizing d with
  | zero => trivial
  | succ h ih =>
    rw [List.replicate_succ]
    exact ⟨p,ih (Nat.le_refl _)⟩

theorem repeat_pass (a b h : Nat) :
    pass (List.replicate h a) (List.replicate h b) (offset a b) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [List.replicate_succ,List.replicate_succ,pass,ite_eq_left (on_loop a b).1,
      (on_loop a b).2]
    exact ih

theorem first_carry (b : Nat) :
    3 ∣ num (b+2) b 0 ∧ num (b+2) b 0 / 3 = offset (b+1) b := by
  simp only [num,offset,Int.pow_succ]
  omega

theorem bridge (b h : Nat) :
    pass ((b+2)::List.replicate h (b+1)) (List.replicate (h+1) b) 0 := by
  rw [List.replicate_succ,pass,ite_eq_left (first_carry b).1,(first_carry b).2]
  exact repeat_pass ..

/-!
## A common height for every $d\ge2$

Here and below powers on a digit indicate runs of that digit.
Put $b=d-2$. The reverse lists
$$
 ((b+2)(b+1)^h,\ b^{h+1})
$$
have $h+1$ digits each. The first list comes from a word
ending in a rise, the second from one ending in a fall. The
first step of the comparison (`Fibers.pass`) makes the carry
$2^b$. The remaining $h$ steps just repeat it (`Fibers.bridge`).

With two falls the digit against $2$ must be $0$.
Its whole list is therefore zero. Since the new carry
is one, the opposing tail consists entirely of ones.
-/

theorem zero_digits {u : List Nat} (p : legal 0 u) :
    u = List.replicate u.length 0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [legal] at p
    obtain ⟨rfl,h⟩ : a=0 ∧ legal a u := ⟨by omega,p.2⟩
    rw [List.length_cons,List.replicate_succ,← ih h]

theorem tail_two {u v : List Nat} (x : legal 2 u) (y : legal 0 v)
    (p : pass u v 1) : u = List.replicate u.length 1 := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      rw [legal] at x y
      obtain rfl : b=0 := by omega
      have e : a=0 ∨ a=1 ∨ a=2 := by omega
      rcases e with rfl|rfl|rfl
      · simp [pass,show ¬3 ∣ num 0 0 1 by decide] at p
      · have q : pass u v 1 := by
          simpa [pass,show 3 ∣ num 1 0 1 by decide,show num 1 0 1/3=1 by decide] using p
        rw [List.length_cons,List.replicate_succ,← ih (legal_more x.2) y.2 q]
      · simp [pass,show ¬3 ∣ num 2 0 1 by decide] at p

theorem cross_two {u v : List Nat} (x : legal 2 u) (y : legal 1 v)
    (p : pass (2::u) v 0) :
    u = List.replicate u.length 1 ∧ v = List.replicate v.length 0 := by
  cases v with
  | nil => contradiction
  | cons b v =>
    rw [legal] at y
    have h : b=0 ∨ b=1 := by omega
    rcases h with rfl|rfl
    · have q : pass u v 1 := by
        simpa [pass,show 3 ∣ num 2 0 0 by decide,show num 2 0 0/3=1 by decide] using p
      exact ⟨tail_two x y.2 q,zero_digits (u:=0::v) ⟨Nat.le_refl _,y.2⟩⟩
    · simp [pass,show ¬3 ∣ num 2 1 0 by decide] at p

/-!
## A third fall leaves the common height unique

With three falls the first digits are forced to be $3$ and
$1$. At carry two, with the second list bounded by one, the
next pair must be $2,1$ or $0,1$. In the second case the
first list must stay at zero and the carry becomes one.
Neither possible opposing digit then passes the test. So
$0,1$ can occur only at the end. The second list must be
all ones in **both** cases (`Fibers.cross_three`). This fixes
the shared height even though it need not fix every witness.
-/

theorem end_three {u v : List Nat} (x : legal 0 u) (y : legal 1 v)
    (p : pass u v 1) : v = [] := by
  cases v with
  | nil => rfl
  | cons b v =>
    cases u with
    | nil => contradiction
    | cons a u =>
      rw [legal] at x y
      obtain rfl : a=0 := by omega
      have e : b=0 ∨ b=1 := by omega
      rcases e with rfl|rfl
      · simp [pass,show ¬3 ∣ num 0 0 1 by decide] at p
      · simp [pass,show ¬3 ∣ num 0 1 1 by decide] at p

theorem tail_three {u v : List Nat} (x : legal 3 u) (y : legal 1 v)
    (p : pass u v 2) : v = List.replicate v.length 1 := by
  induction v generalizing u with
  | nil => rfl
  | cons b v ih =>
    cases u with
    | nil => contradiction
    | cons a u =>
      rw [legal] at x y
      have e : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      have f : b=0 ∨ b=1 := by omega
      rcases f with rfl|rfl
      · rcases e with rfl|rfl|rfl|rfl <;>
          simp [pass,show ¬3 ∣ num 0 0 2 by decide,show ¬3 ∣ num 1 0 2 by decide,
            show ¬3 ∣ num 2 0 2 by decide,show ¬3 ∣ num 3 0 2 by decide] at p
      · rw [List.length_cons,List.replicate_succ]
        rcases e with rfl|rfl|rfl|rfl
        · have q : pass u v 1 := by
            simpa [pass,show 3 ∣ num 0 1 2 by decide,show num 0 1 2/3=1 by decide] using p
          rw [end_three x.2 y.2 q]
          rfl
        · simp [pass,show ¬3 ∣ num 1 1 2 by decide] at p
        · have q : pass u v 2 := by
            simpa [pass,show 3 ∣ num 2 1 2 by decide,show num 2 1 2/3=2 by decide] using p
          rw [← ih (legal_more x.2) y.2 q]
        · simp [pass,show ¬3 ∣ num 3 1 2 by decide] at p

theorem cross_three {u v : List Nat} (x : legal 3 u) (y : legal 2 v)
    (p : pass (3::u) v 0) : v = List.replicate v.length 1 := by
  cases v with
  | nil => contradiction
  | cons b v =>
    rw [legal] at y
    have h : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases h with rfl|rfl|rfl
    · simp [pass,show ¬3 ∣ num 3 0 0 by decide] at p
    · have q : pass u v 2 := by
        simpa [pass,show 3 ∣ num 3 1 0 by decide,show num 3 1 0/3=2 by decide] using p
      rw [List.length_cons,List.replicate_succ,← tail_three x y.2 q]
    · simp [pass,show ¬3 ∣ num 3 2 0 by decide] at p

/-!
## How many witnesses can a height have with two falls?

A word with at most one fall is determined by its height
when we know both counts. The reason is that distinct digits
in $\{0,1\}$ fail the equality test immediately. For two
falls we can erase matching initial twos until one of the
lists begins with a smaller digit. If three lists have the
same height, two of them must now be equal. Either two use
only zeros and ones, or two start with $2$ and are forced
to have the same tail by `Fibers.cross_two`.
-/

theorem legal_weaken {a d : Nat} {u : List Nat} (p : legal a u)
    (le : a≤d) : legal d u := by
  cases u with
  | nil => trivial
  | cons x u => exact ⟨Nat.le_trans p.1 le,p.2⟩

theorem one_inj {u v : List Nat} (x : legal 1 u) (y : legal 1 v)
    (p : pass u v 0) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons => contradiction
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      rw [legal] at x y
      have e : a=b := by
        apply Decidable.byContradiction
        intro ne
        have z : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
        rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · simp [pass,show ¬3 ∣ num 0 1 0 by decide] at p
        · simp [pass,show ¬3 ∣ num 1 0 0 by decide] at p
      subst b
      rw [cancel_head] at p
      rw [ih (legal_weaken x.2 x.1) (legal_weaken y.2 y.1) p]

theorem pass_swap {u v : List Nat} (x : legal 2 u) (y : legal 2 v)
    (l : u.length=v.length) (p : pass u v 0) : pass v u 0 :=
  (test_output y x l.symm).mpr ((test_output x y l).mp p).symm

theorem lower_or_two {u : List Nat} (p : legal 2 u) :
    legal 1 u ∨ ∃ v, u=2::v ∧ legal 2 v := by
  cases u with
  | nil => exact Or.inl trivial
  | cons a v =>
    rw [legal] at p
    by_cases l : a≤1
    · exact Or.inl ⟨l,p.2⟩
    · obtain rfl : a=2 := by omega
      exact Or.inr ⟨v,rfl,p.2⟩

theorem both_two {u v w : List Nat} (x : legal 2 u) (y : legal 2 v)
    (z : legal 1 w) (l : u.length=v.length)
    (p : pass (2::u) w 0) (q : pass (2::v) w 0) : 2::u=2::v := by
  rw [(cross_two x z p).1,(cross_two y z q).1,l]

theorem triple_two {u v w : List Nat}
    (x : legal 2 u) (y : legal 2 v) (z : legal 2 w)
    (l : u.length=v.length) (m : v.length=w.length)
    (p : pass u v 0) (q : pass v w 0) (r : pass u w 0) :
    u=v ∨ v=w ∨ u=w := by
  induction u generalizing v w with
  | nil =>
    exact Or.inl (List.eq_nil_of_length_eq_zero l.symm).symm
  | cons a u ih =>
    rcases lower_or_two x with ux|⟨u',e,x'⟩ <;>
      rcases lower_or_two y with vy|⟨v',rfl,y'⟩ <;>
      rcases lower_or_two z with wz|⟨w',rfl,z'⟩
    · exact Or.inl (one_inj ux vy p)
    · exact Or.inl (one_inj ux vy p)
    · exact Or.inr (Or.inr (one_inj ux wz r))
    · exact Or.inr (Or.inl (both_two y' z' ux (Nat.succ.inj m)
        (pass_swap x y l p) (pass_swap x z (l.trans m) r)))
    · exact Or.inr (Or.inl (one_inj vy wz q))
    · cases e
      exact Or.inr (Or.inr (both_two x' z' vy (Nat.succ.inj (l.trans m)) p
        (pass_swap y z m q)))
    · cases e
      exact Or.inl (both_two x' y' wz (Nat.succ.inj l) r q)
    · cases e
      rw [cancel_head] at p q r
      simpa using ih x' y' z' (Nat.succ.inj l) (Nat.succ.inj m) p q r

/-!
## Pascal's rule with a correction

Write $U_d(h)$ for the number of distinct heights. A shared
height has witnesses ending in both kinds of step. Write
$B_d(h)$ for the number of such heights. For $h,d>0$ the
[exact recursion](results.html#r-meet-rec) is
$$
\begin{aligned}
 U_d(h)+B_d(h)
  &=U_{d-1}(h)\\
  &\quad+U_d(h-1).
\end{aligned}
$$
This is inclusion and exclusion on **heights**, so a shared
height contributes one correction however many witnesses
it has.

There is no correction with one fall. With at least two,
`Fibers.bridge` gives $B_d(h)\ge1$. Subtracting one from
each $U$ now makes the same recursion an inequality in
Pascal's triangle. For every $d\ge1$ we get
$$
 U_d(h)\le1+\binom{h+d-1}d.
$$
For two and three falls the correction is exactly one
whenever $h>0$. That proves equality in this bound for
**all** $h$ in these two cases.

**When is the bound strict?** A shortfall propagates.
For instance, with $d=4$ and $h=3$ we get 15 heights
where the bound gives 16. With $d=5$ and $h=2$ we
get 6 where the bound gives 7. Every pair obtained from
either example by adding rises or falls still falls short.
The two examples account for every strict inequality.
See the [complete criterion](results.html#r-last-bound).

## Exercise 16.4

**Statement.** At time five, two rises and three falls give
ten words. Why are there only five heights? Can all the
repeated heights have exactly two witnesses?

<details class="proof" markdown="1">
<summary>Solution</summary>

The bound is attained and gives $1+\binom43=5$.
In the split by last step the lists $[3,2]$, $[3,0]$
and $[1,1]$ all give the same height. To check, compare
the first two separately with $[1,1]$. The carry starts
at zero and becomes two. Both continuations are legal.
Thus one height already has at least three witnesses.
Consequently at least one other height has only one.

</details>
-/

end Collatz.Fibers
