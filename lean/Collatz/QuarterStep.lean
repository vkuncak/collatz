import Collatz.BracketTime

/-!
# Chapter overview

For a height $y$ and deadline $n$, our estimate divides
the height by the best multiplier among arrivals by $n$
and rounds down (`Multiplier.profileStart`). How far above
the true minimum (`Multiplier.leastInput`) can this be?

[Chapter 28](Chapter28.html) determines the worst error
through step 8,192. There is no guarantee that the
[rule producing those examples](results.html#r-last-rise)
continues to win. We now ask a different question.
Can we bound the growth of the error for **every** target
as $n$ goes to infinity, even if our path loses?

The main device is to assign a weight between zero and
one to **every time** on a path from the true minimum.
Its total weight controls the error. The best possible
weights follow a rotation around a circle. This gives
a bound with a smaller leading coefficient than the
[quarter bound](results.html#r-quarter-error). We can
also tell when a path must look like the greedy example.
-/

/-!
# How to charge both kinds of step equally

Use the coordinate $4x+1$. For a shortcut step $T$ the
two rules become one identity.
$$
  2(4T(x)+1)=3^{x\bmod2}(4x+2).
$$
In either case **add one to the new coordinate before
multiplying**. For example 27 has coordinate 109.
Add one and multiply by $3/2$ to get 165, the coordinate
of 41. From 41 the next coordinate is 249. Then add one
and halve, getting 125, the coordinate of 31.

Every added one gets multiplied by the **remaining**
steps. If $w$ has length $s$ and $h$ rises, multiply
the equation by $2^s$ to keep everything integral.
The addition at time $i$ contributes $2^i3^{h-h_i}$,
where $h_i$ counts the earlier rises. Their sum is
`Multiplier.wholeCost`. Reading the word from the left
gives the recursion below.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {n x y i : Nat} {w u p : Word}

theorem quarter_step (x : Nat) : 2*(4*T x+1)=3^(x%2)*(4*x+2) := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e <;>
    simp [T,e] <;> omega

def wholeCost : Word → Nat
  | [] => 0
  | b::w => 3^ones (b::w)+2*wholeCost w

theorem whole_eq (w : Word) :
    4*C w+2^w.length=3^ones w+wholeCost w := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [C,wholeCost,before_fall,before_rise,Nat.pow_succ] <;> omega

theorem whole_path (a : Line w x y) :
    2^w.length*(4*y+1)=3^ones w*(4*x+1)+wholeCost w := by
  rw [Nat.mul_add,Nat.mul_add (3^_), Nat.mul_left_comm, Nat.mul_left_comm (3^_),
    show 2^w.length*y=3^ones w*x+C w from a]
  have h := whole_eq w
  rw [Nat.mul_add 4]
  simp only [Nat.mul_one]
  omega

/-!
# The largest permitted weight

Write $P/2^n$ for the best multiplier at the final
target (`FirstRows.profile`). Every remaining piece
of the path is itself a visit to the same target by
the deadline, possibly empty. Divide its multiplier
by the best one. The result is at most one, including
when the original path is a losing path.
-/

theorem tail_bound (a : Line (p++u) x y) (l : (p++u).length≤n) :
    2^n*3^ones u≤profile n y*2^u.length := by
  obtain ⟨z,_,r⟩ := a.split
  have t : walk u.length z=y := r.orbit_eq
  have q := profile_dom (x:=z) (s:=u.length) (t:=n) (by simp at l;omega)
  rw [path_count r,t,Nat.mul_comm (3^_)] at q
  exact q

theorem scale_bound (a : Line w x y) (l : w.length≤n) (i : Nat) :
    (2^n*3^ones w)*2^(w.take i).length≤(profile n y*2^w.length)*3^ones (w.take i) := by
  have h : Line (w.take i++w.drop i) x y := by rwa [List.take_append_drop]
  have d := tail_bound (n:=n) h (by rwa [List.take_append_drop])
  have e := congrArg ones (List.take_append_drop i w)
  have f := congrArg List.length (List.take_append_drop i w)
  rw [← e,← f,ones_append,List.length_append,Nat.pow_add,Nat.pow_add]
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_right (3^ones (w.take i)*2^(w.take i).length) d) _)
  · exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_of_eq (by ac_rfl)

/-!
## Exercise 29.1

**Statement.** From 27 the first five steps have word
11011. Compute the five weights as fractions of the
best multiplier. How is the sum related to the error?

<details class="proof" markdown="1">
<summary>Solution</summary>

The best multiplier is the actual $81/32$.
The five remaining multipliers divided by it are
$1,2/3,4/9,8/9,16/27$. They sum to $291/81$.
The initial coordinate contributes one more unit,
the terminal coordinate subtracts $32/81$, and the
result $340/81$ is four times the cost $85/81$.
Thus the integer error is one. When the path loses,
the initial contribution can be smaller. This is
what will make an upper bound possible without
a return assumption.
</details>
-/

theorem cost27 :
    let w := [true,true,false,true,true]
    Line w 27 71 ∧ C w=85 ∧ wholeCost w=291 ∧ profile 5 71=81 := by
  unfold Line
  decide +kernel

end Collatz.Multiplier
