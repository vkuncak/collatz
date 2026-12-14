import Collatz.ZeroDigit

/-!
# The only possible exceptions

We keep the same starting block and still compare paths with
$d$ falls and $h$ rises. Call a digit list hidden if its
height has no representative beginning at an odd number.
In Lean this says that `Fibers.OddCopy` fails.

Suppose $h\ge1$. Every hidden list must give the same
height as one of just two constant lists.

* All ones, when $d=1,2$.
* All threes, when $d=3,4$ or there is just one rise and $d\ge3$.

Each permitted list really is hidden. In particular there is
at most one missing **height** per fall count, even though
several starts can reach it.
-/

namespace Collatz.Fibers

def special (d : Nat) := if d≤2 then 1 else 3

def exceptional (d h : Nat) := 0<d ∧ (d≤4 ∨ h≤1)

/-!
## Why no other possibilities remain

Write the list as $a$ followed by $u$. Study $u$ first,
with budget $a$. Any copy with a zero would work here as
well, since we could put the common $a$ back in front.
Assume then that $u$ is hidden and nonempty. By induction
we may replace it by a constant list of $b$'s.

When $a=b+1$, the [last step comparison](results.html#r-last-bound)
already takes us to a constant list of even digits, so we
can introduce a zero. When $a=b$ we can introduce a zero
if the budget allows $b+2$. The only other case has one
digit in $u$ and $a\ge5$. The two-digit calculation deals
with it.
-/

theorem hidden_constant {d a k : Nat} {u : List Nat} (l : a≤d)
    (e : SameDigits (a::u) (a::List.replicate (k+1) a))
    (b : a=1 ∨ a=3) (p : ¬OddCopy d (a::u)) :
    exceptional d (k+2) ∧ SameDigits (a::u) (List.replicate (k+2) (special d)) := by
  have s : SameDigits (a::u) (List.replicate (k+2) a) := by
    rw [List.replicate_succ]
    exact e
  have f : d<a+2 := Nat.lt_of_not_le (fun m => p (s.oddCopy (raised_copy m b k)))
  rw [show special d=a by unfold special; split <;> omega]
  exact ⟨by unfold exceptional; omega,s⟩

theorem hidden_list {d : Nat} {u : List Nat} (l : legal d u) (h : 0<u.length)
    (p : ¬OddCopy d u) :
    exceptional d u.length ∧
      SameDigits u (List.replicate u.length (special d)) := by
  induction u generalizing d with
  | nil => contradiction
  | cons a u ih =>
    rw [legal] at l
    rw [List.length_cons]
    cases eq : u.length with
    | zero =>
      have z := List.eq_nil_of_length_eq_zero eq
      subst u
      have o : a%2=1 := by
        apply Classical.byContradiction
        intro n
        exact p ⟨[0],⟨Nat.zero_le _,trivial⟩,by simp,last_parity (by omega)⟩
      refine ⟨by unfold exceptional; omega,?_⟩
      exact last_parity (b:=special d) (by unfold special; split <;> omega)
    | succ k =>
      have r : ¬OddCopy a u := fun q => p (q.cons l.1)
      obtain ⟨m,s⟩ := ih l.2 (by omega) r
      rw [eq] at m s
      have v := s.cons a
      have no : ¬OddCopy d (a::List.replicate (k+1) (special a)) :=
        fun z => p (v.oddCopy z)
      unfold exceptional at m
      by_cases big : 5≤a
      · have eqk : k=0 := by omega
        subst k
        have vv : SameDigits [a,special a] [a,1] :=
          (last_parity (by unfold special; split <;> decide)).cons a
        exact False.elim (no (vv.oddCopy (two_digit_shift l.1 big)))
      rcases (show a=1 ∨ a=2 ∨ a=3 ∨ a=4 by omega) with rfl|rfl|rfl|rfl
      · exact hidden_constant l.1 v (Or.inl rfl) p
      · exact False.elim (no (lower_copy (b:=0) l.1 rfl (k+1)))
      · exact hidden_constant l.1 v (Or.inr rfl) p
      · exact False.elim (no (lower_copy (b:=2) l.1 rfl (k+1)))

/-!
## Why the exceptions really are missing

For one rise the only list containing zero is $[0]$.
Its parity test fails against both $[1]$ and $[3]$.

For two or more rises and a budget up to two, every
digit opposing a repeated one must itself be one. With
budget three or four, a three can be met by a three or
a one. Choosing one leaves carry two and forces all
remaining digits on that side to be at most one.
The next numerator would then be $8-2^a+4$ with
$a=0$ or $1$. Neither value is divisible by three.
So a one can occur only at the very end. There is no
way to insert a zero.
-/

theorem no_after_one {v : List Nat} {n : Nat} (l : legal 1 v)
    (p : pass (List.replicate n 3) v 2) : v=[] := by
  cases v with
  | nil => rfl
  | cons a v =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [legal] at l
      rw [List.replicate_succ,pass] at p
      rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
        rw [ite_eq_right (by decide)] at p <;> contradiction

theorem no_zero_small {v : List Nat} {b n d : Nat}
    (bd : b=1 ∧ d≤2 ∨ b=3 ∧ d≤4)
    (l : legal d v) (p : pass (List.replicate n b) v 0) : 0 ∉ v := by
  induction n generalizing d v with
  | zero => cases v with
    | nil => simp
    | cons => contradiction
  | succ n ih =>
    cases v with
    | nil => contradiction
    | cons a v =>
      rw [List.replicate_succ] at p
      rw [legal] at l
      by_cases e : a=b
      · subst a
        rw [cancel_head] at p
        have q := ih (d:=b) (by omega) l.2 p
        simp [show 0≠b by omega,q]
      rw [pass] at p
      have z : b=3 ∧ a=1 := by
        split at p
        · rename_i s
          rcases bd with ⟨rfl,_⟩|⟨rfl,_⟩
          · rcases (show a=0 ∨ a=2 by omega) with rfl|rfl <;> revert s <;> decide
          rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=4 by omega) with rfl|rfl|rfl|rfl <;>
            revert s <;> decide
        · contradiction
      rcases z with ⟨rfl,rfl⟩
      rw [ite_eq_left (by decide)] at p
      have := no_after_one (n:=n) l.2 p
      simp [this]

theorem special_hidden {d h : Nat} (e : exceptional d h) :
    ¬OddCopy d (List.replicate h (special d)) := by
  rintro ⟨v,l,z,t⟩
  have len := t.1
  rw [List.length_replicate] at len
  unfold exceptional at e
  by_cases m : d≤4
  · exact no_zero_small (by unfold special; split <;> omega) l t.2 z
  obtain rfl : v=[0] := by
    cases v with
    | nil => simp at z
    | cons b v =>
      rw [List.length_cons] at len
      have eq : v=[] := List.eq_nil_of_length_eq_zero (by omega)
      simp [eq] at z
      rw [eq,z]
  rw [len,show special d=3 by unfold special; split <;> omega] at t
  exact absurd t.2 (by decide)

theorem hidden_iff {d : Nat} {u : List Nat} (l : legal d u) (h : 0<u.length) :
    ¬OddCopy d u ↔ exceptional d u.length ∧
      SameDigits u (List.replicate u.length (special d)) := by
  refine ⟨hidden_list l h,?_⟩
  rintro ⟨e,s⟩ q
  exact special_hidden e (s.symm.oddCopy q)

end Collatz.Fibers
