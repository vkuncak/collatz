import Collatz.LoopSpacing

/-!
# Four falls and exactly two shared heights

When $d=4$ the [degree theorem](results.html#r-meet-degree)
says that the number of shared heights is eventually
constant. Which constant, and from what point?

Here is a short way to compute it. A comparison which can
last many steps has to survive its first few moves. At a
state $(a,b,q)$ try all pairs of digits under the ceilings
$a,b$ (`Fibers.moves`), discarding the ones giving a
nonintegral carry. Test which successors can keep going
for a given number of steps (`Fibers.survives`). At four
falls a look ahead of just two more steps forces the next
move, until only two digits are left to read.
-/

namespace Collatz.Fibers

def moves (s : PairState) : List PairState :=
  (candidates s.a).flatMap fun a =>
    (candidates s.b).filterMap fun b =>
      if 3 ∣ num a b s.q then some (nextPair s.q a b) else none

def survives : Nat → PairState → Bool
  | 0, _ => true
  | k+1, s => (moves s).any (survives k)

def staying (k : Nat) (s : PairState) := (moves s).filter (survives k)

theorem in_moves {s : PairState} {a b : Nat} (x : a≤s.a) (y : b≤s.b)
    (e : 3 ∣ num a b s.q) : nextPair s.q a b ∈ moves s := by
  rw [moves,List.mem_flatMap]
  refine ⟨a,fits.mpr x,List.mem_filterMap.mpr ⟨b,fits.mpr y,?_⟩⟩
  simp [e]

theorem pass_survives {s : PairState} {u v : List Nat} {k : Nat}
    (x : legal s.a u) (y : legal s.b v) (p : pass u v s.q)
    (long : k≤u.length) : survives k s := by
  induction k generalizing u v s with
  | zero => rfl
  | succ k ih =>
    cases u with
    | nil => simp at long
    | cons a u =>
      cases v with
      | nil => contradiction
      | cons b v =>
        rw [pass] at p
        split at p
        · rename_i ok
          rw [survives,List.any_eq_true]
          exact ⟨_,in_moves x.1 y.1 ok,ih x.2 y.2 p (Nat.le_of_succ_le_succ long)⟩
        · contradiction

theorem first_allowed {s : PairState} {u v : List Nat} {a b k : Nat}
    (x : legal s.a (a::u)) (y : legal s.b (b::v)) (p : pass (a::u) (b::v) s.q)
    (long : k≤u.length) : nextPair s.q a b ∈ staying k s := by
  rw [pass] at p
  split at p
  · rename_i ok
    exact List.mem_filter.mpr ⟨in_moves x.1 y.1 ok,pass_survives x.2 y.2 p long⟩
  · contradiction

theorem forced_after_four : staying 2 ⟨4,2,4⟩ = [⟨3,2,4⟩] := by decide +kernel

/-!
## The last two digits

The first differing pair must be $4,2$ or $4,0$.
The second choice cannot continue even one step. The first
gives carry four. The short check (`Fibers.forced_after_four`)
says that while at least three digits remain, the next
pair is $3,2$ and the carry stays four. The new ceiling
three on the first side is even stronger than the ceiling
four we used in the check.

When only two digits remain, the list on the second side
can end in $22,20,21$ or $00$. These have just two outputs.
The comparison `Fibers.pass` identifies $22$ with $20$,
and $21$ with $00$. Write `Fibers.lowEnd` for the list
of twos followed by one final one.
-/

def lowEnd (n : Nat) := List.replicate (n+1) 2 ++ [1]

theorem low_more (n : Nat) : lowEnd (n+1) = 2::lowEnd n := by
  simp only [lowEnd,List.replicate_succ,List.cons_append]

theorem low_length (n : Nat) : (lowEnd n).length=n+2 := by simp [lowEnd]

theorem low_legal (n : Nat) : legal 2 (lowEnd n) := by
  induction n with
  | zero => exact ⟨by decide,by decide,trivial⟩
  | succ n ih =>
    rw [low_more]
    exact ⟨by decide,ih⟩

theorem remaining_four {a b : Nat} {u v : List Nat}
    (x : legal 4 (a::u)) (y : legal 2 (b::v))
    (p : pass (a::u) (b::v) 4) (l : u.length=1) (r : v.length=1) :
    pass (b::v) [2,2] 0 ∨ pass (b::v) [2,1] 0 := by
  have t := first_allowed (s:=⟨4,2,4⟩) (k:=1) x y p (by omega)
  have z : (staying 1 ⟨4,2,4⟩).all (fun s => s.b==0 || s.b==2) := by decide +kernel
  have e : b=0 ∨ b=2 := by
    simpa [nextPair] using List.all_eq_true.mp z _ t
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp r
  have f : c≤b := y.2.1
  rcases e with rfl|rfl
  · obtain rfl : c=0 := by omega
    decide
  · obtain rfl|rfl|rfl : c=0 ∨ c=1 ∨ c=2 := by omega
    all_goals decide

theorem tail_four {n : Nat} {u v : List Nat} (x : legal 4 u) (y : legal 2 v)
    (p : pass u v 4) (l : u.length=n+2) (r : v.length=n+2) :
    pass v (List.replicate (n+2) 2) 0 ∨ pass v (lowEnd n) 0 := by
  induction n generalizing u v with
  | zero =>
    cases u with
    | nil => contradiction
    | cons a u =>
      cases v with
      | nil => contradiction
      | cons b v => exact remaining_four x y p (Nat.succ.inj l) (Nat.succ.inj r)
  | succ n ih =>
    cases u with
    | nil => simp at l
    | cons a u =>
      cases v with
      | nil => simp at r
      | cons b v =>
        rw [List.length_cons] at l r
        have h := first_allowed (s:=⟨4,2,4⟩) (k:=2) x y p (by omega)
        rw [forced_after_four,List.mem_singleton] at h
        obtain rfl : a=3 := congrArg PairState.a h
        obtain rfl : b=2 := congrArg PairState.b h
        have q : pass u v 4 := by
          simpa [pass,show 3 ∣ num 3 2 4 by decide,show num 3 2 4 / 3=4 by decide] using p
        rw [List.replicate_succ,low_more,cancel_head,cancel_head]
        exact ih (legal_more x.2) y.2 q (by omega) (by omega)

theorem cross_four {n : Nat} {u v : List Nat}
    (x : legal 4 u) (y : legal 3 v) (p : pass (4::u) v 0)
    (l : u.length=n+2) (r : v.length=n+3) :
    pass v (List.replicate (n+3) 2) 0 ∨ pass v (lowEnd (n+1)) 0 := by
  cases v with
  | nil => simp at r
  | cons b v =>
    rw [legal] at y
    obtain rfl|rfl|rfl|rfl : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
    · have e : pass u v 5 := by
        simpa [pass,show 3 ∣ num 4 0 0 by decide,show num 4 0 0 / 3=5 by decide] using p
      exact False.elim ((show ¬ survives 1 ⟨4,0,5⟩ by decide +kernel)
        (pass_survives x y.2 e (by omega)))
    · simp [pass,show ¬3 ∣ num 4 1 0 by decide] at p
    · have e : pass u v 4 := by
        simpa [pass,show 3 ∣ num 4 2 0 by decide,show num 4 2 0 / 3=4 by decide] using p
      rw [List.replicate_succ,low_more,cancel_head,cancel_head]
      exact tail_four x y.2 e l (Nat.succ.inj r)
    · simp [pass,show ¬3 ∣ num 4 3 0 by decide] at p

/-!
## Reaching the second height

With $h=n+3$ rises we already know one common height from
the [general construction](results.html#r-shared-height).
For the second, use these reverse lists, where an exponent
denotes repetition.
$$
  4\,3^n 1\,0,\qquad 2^{n+2}1 .
$$
The first digits give carry four, then $n$ pairs preserve
it. At the end $1,2$ gives carry two and $0,1$ gives carry
one. The second list differs from the all-twos list only
at the last digit. The final digits $1,2$ at carry zero
fail the test, proving that the heights differ.
-/

def otherFour (n : Nat) := List.replicate n 3 ++ [1,0]

theorem other_legal (n : Nat) : legal 3 (otherFour n) := by
  induction n with
  | zero => exact ⟨by decide,by decide,trivial⟩
  | succ n ih =>
    rw [otherFour,List.replicate_succ,List.cons_append]
    exact ⟨by decide,ih⟩

theorem other_length (n : Nat) : (otherFour n).length=n+2 := by simp [otherFour]

theorem other_pass (n : Nat) : pass (otherFour n) (lowEnd n) 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [otherFour,List.replicate_succ,List.cons_append,low_more,pass,
      ite_eq_left (show 3 ∣ num 3 2 4 by decide),show num 3 2 4/3=4 by decide]
    exact ih

theorem other_bridge (n : Nat) : pass (4::otherFour n) (lowEnd (n+1)) 0 := by
  rw [low_more,pass,ite_eq_left (show 3 ∣ num 4 2 0 by decide),show num 4 2 0/3=4 by decide]
  exact other_pass n

theorem four_distinct (n : Nat) :
    ¬ pass (lowEnd n) (List.replicate (n+2) 2) 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [low_more,List.replicate_succ,cancel_head]
    exact ih

/-!
## The first shortfall

Thus the [count of shared heights](results.html#r-four-falls)
is two at four falls for **every** $h\ge3$.
With only one or two rises the two groups share just one
height. Let the shortfall be the difference between the
[binomial bound](results.html#r-last-bound) and the actual
number of distinct heights. Three falls always give zero
shortfall. The last-step recurrence says that at four
falls each new rise after the second adds exactly one to
the shortfall. It is therefore $\max(0,h-2)$.

## Exercise 16.6

**Statement.** Why is it important that the two extra moves
being tested need only exist? Could we fix one particular pair
of digits for each of the two moves?

<details class="proof" markdown="1">
<summary>Solution</summary>

The test must retain every choice that could start a longer
comparison. Fixing the next two moves might exclude a valid
comparison whose digits differ from those fixed choices.
`Fibers.pass_survives` proves the implication we need. Any
accepted continuation passes all shorter existence tests.
The tests identify necessary moves without imposing a
condition on how the history must end.

</details>
-/

/-!
## What does the four-fall case predict for every larger budget?

Let $U_d(h)$ count different heights with $d$ falls and
$h$ rises. For fixed $d\ge4$ and sufficiently large $h$
consider the shortfall
$$
 D_d(h)=1+\binom{h+d-1}{d}-U_d(h).
$$
The [shortfall theorem](results.html#r-shortfall)
gives its degree $d-3$ and its leading coefficient
$1/(d-3)!$. In fact its forward difference of order
$d-3$ is identically one after the explicit cutoff.

To see why, write $\Delta f(h)=f(h+1)-f(h)$.
The recursion for shared heights gives
$$
\begin{aligned}
 \Delta D_d(h)&=D_{d-1}(h+1)\\
  &\quad+B_d(h+1)-1 .
\end{aligned}
$$
For $d\ge5$ the [degree of the overlap](results.html#r-meet-degree)
is smaller than $d-4$. Another $d-4$ differences erase
this correction. We are left with the same assertion
for one fewer fall. The case of four falls, where
$D_4(h)=h-2$ for $h\ge2$, starts the induction.

There is also a [general comparison](results.html#r-clock-difference)
with a sharp threshold. For each layer $d$ take
$d-j$ differences of $U_d$, and read the result at
$h=t-d$. This means that the initial column for each
difference table is time $t$. For example with $j=3$,
start the comparison at $d=4$. One difference in
that layer, two in the next and three in the next all
give the same value once the initial time is sufficiently
large for the layers in use. For general $j\ge1$ the
first layer from which this works for every larger
layer is $\lceil4j/3\rceil$.
-/

end Collatz.Fibers
