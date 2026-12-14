import Collatz.PairedCarries

/-!
# How much does it cost to change loops?

Consider the [carry comparison](results.html#r-fiber-carry)
of two lists that have already differed. A loop is a state
$(a,b,q)$ that can be repeated (`Fibers.Loops`). Write
$m=\min(a,b)$ for the smaller of the two current digits
(`Fibers.floorDigit`).

**Theorem.** From one loop to any different loop farther
along the same path, $m$ must decrease by **at least four**.
For the complete argument see [the Mathlib proof](results.html#r-loop-gap).

Here is the smallest example, including the intermediate
states. The carry is in the last column.

| First digit | Second digit | Carry |
|---:|---:|---:|
| 5 | 4 | 16 |
| 1 | 4 | 6 |
| 0 | 4 | $-1$ |
| 0 | 1 | $-1$ |

The first and last rows are loops. The third is still in
transit, even though its carry will stay put. The smaller
digit drops from 4 to 0. To do this many times, add a
common amount to the digits, multiply the carries by the
corresponding power of two, and interchange the two sides
when needed.
-/

namespace Collatz.Fibers

def translated (k : Nat) (s : PairState) : PairState :=
  ⟨k+s.a,k+s.b,2^k*s.q⟩

def turned (s : PairState) : PairState := ⟨s.b,s.a,-s.q⟩

theorem translated_move {s t : PairState} (m : Move s t) (k : Nat) :
    Move (translated k s) (translated k t) := by
  obtain ⟨a,b,e⟩ := m
  refine ⟨Nat.add_le_add_left a k,Nat.add_le_add_left b k,?_⟩
  simp only [translated,num,offset,Int.pow_add]
  unfold num offset at e
  rw [Int.mul_left_comm (3:Int),e,Int.mul_add,Int.mul_sub,
    Int.mul_left_comm ((2:Int)^k) 2]

theorem turned_move {s t : PairState} (m : Move s t) :
    Move (turned s) (turned t) := by
  obtain ⟨a,b,e⟩ := m
  refine ⟨b,a,?_⟩
  simp only [turned,num,offset]
  unfold num offset at e
  omega

def orient (flip : Bool) (s : PairState) := if flip then turned s else s

theorem orient_move {s t : PairState} (m : Move s t) (flip : Bool) :
    Move (orient flip s) (orient flip t) := by
  cases flip
  · exact m
  · exact turned_move m

/-!
## Repeating the example

With $k+2$ falls begin the two lists with $k+2$ and
$k$. This puts the comparison at `Fibers.entrance`.
The next digits $k+1$ and $k$ reach a loop
(`Fibers.ledge`). Each time $k\ge4$, the example takes
us to another such loop, with the sides exchanged and
$k$ replaced by $k-4$ (`Fibers.switch_loop`).

With $d$ falls this gives a chain of exactly
$1+\lfloor(d-2)/4\rfloor$ loops. The first difference
in the last-step problem puts the smaller digit at most
at $d-2$ (`Fibers.first_move`). The theorem at the start
of the lesson therefore rules out any longer chain of
different loops.
-/

def ledge (k : Nat) (flip : Bool) := orient flip ⟨k+1,k,2^k⟩

def entrance (k : Nat) : PairState := ⟨k+2,k,2^k⟩

theorem entrance_start (k : Nat) : Move ⟨k+2,k+2,0⟩ (entrance k) := by
  simp only [entrance,Move,num,offset,Int.pow_succ]
  omega

theorem entrance_move (k : Nat) : Move (entrance k) (ledge k false) := by
  simp [entrance,ledge,orient,Move,num,offset,Int.pow_succ]
  <;> omega

theorem ledge_loops (k : Nat) (flip : Bool) : Loops (ledge k flip) := by
  cases flip <;> simp [Loops,ledge,orient,turned,offset,Int.pow_succ] <;> omega

theorem ledge_floor (k : Nat) (flip : Bool) : floorDigit (ledge k flip)=k := by
  cases flip <;> simp [floorDigit,ledge,orient,turned] <;> omega

theorem switch_loop (k : Nat) (flip : Bool) :
    ∃ u v, u≠ledge (k+4) flip ∧ Move (ledge (k+4) flip) u ∧
      Move u v ∧ Move v (ledge k (!flip)) := by
  let shift := fun s => orient flip (translated k s)
  have a : Move ⟨5,4,16⟩ ⟨1,4,6⟩ := by unfold Move; decide
  have b : Move ⟨1,4,6⟩ ⟨0,4,-1⟩ := by unfold Move; decide
  have c : Move ⟨0,4,-1⟩ ⟨0,1,-1⟩ := by unfold Move; decide
  have x : ledge (k+4) flip=shift ⟨5,4,16⟩ := by
    simp only [shift,ledge,translated,Int.pow_add]
    rfl
  have y : ledge k (!flip)=shift ⟨0,1,-1⟩ := by
    cases flip <;> simp [shift,ledge,translated,orient,turned]
  rw [x,y]
  refine ⟨_,_,?_,orient_move (translated_move a k) flip,
    orient_move (translated_move b k) flip,orient_move (translated_move c k) flip⟩
  cases flip <;> simp [shift,translated,orient,turned]

/-!
## Why four?

Follow the two digit lists after a loop at digits $A,B$.
Whenever the first digit drops from $a$ to $c$, add
$2^a-2^c$ to an account $X$. Then multiply by $2/3$
even on moves where the digit is unchanged. Treat the
second list the same way with an account $Y$. Start
both at zero. The difference $X-Y$ is exactly the carry
minus the carry needed to repeat the current state.
So at the next loop we have $X=Y$.

A drop through several levels at once is a sum of unit
drops. After a positive number of unit drops and with
current digit $c$, the account has the form
$$
 X=2^c(2/3)^k P .
$$
Here $P$ starts at 1 for one unit drop. Each further
unit drop replaces it by $1+2(2/3)^j P$ for some $j\ge0$.
Call the number of unit drops its length. The [length
lemma](results.html#r-drop-length) says that this length
is determined by the number $P$ alone.

Write the smaller final digit as $c$ and the other as
$c+e$, where $e>0$. The two normalized values $P,Q$
have odd numerators over powers of three. Comparing
powers of two in $X=Y$ gives $P=3^e Q$. The length
lemma forces both candidate lengths $A-c$ and $B-c$
to be at least four unless $A=B$. Equal digits are
impossible here by [the nonzero carry](results.html#r-pair-state).
Thus the smaller digit has fallen by at least four.

## Exercise 16.5

**Statement.** Why is 9 impossible as a finite normalized
value $P$?

<details class="proof" markdown="1">
<summary>Solution</summary>

It exceeds one. If $9=1+2(2/3)^j P'$ then $9-1$
has exactly $j+1$ factors of two, since $P'$ has odd
numerator and denominator. Hence $j=2$ and $P'=9$.
This would give the same number a shorter expansion.
No finite expansion is possible.

</details>

## Counting the different heights

Fix $d\ge2$. Write $r=\lfloor(d-2)/4\rfloor$.
The [last-step intersection](results.html#r-meet-rec)
has an eventual polynomial in the number of rises,
since it is a difference of three counts from the
[polynomial theorem](results.html#r-fiber-poly).
Its **exact degree** is $r$.

To see the upper bound, remove the repetitions of states.
Only finitely many paths remain since each move now
strictly lowers the rank. A path can have at most $r+1$
places to insert repetitions. Distributing a fixed extra
length between them gives at most $O_d(h^r)$ choices.
For the lower bound we have just built a path with all
$r+1$ places available. The choices yield different
pairs of words. A height has [bounded multiplicity](results.html#r-witness-limit)
at fixed $d$, so it accounts for only a bounded number
of those pairs. See [the full counting argument](results.html#r-meet-degree).
The [upper estimate](results.html#r-loop-counts) is a
sum over possible waits. The [matching lower estimate](results.html#r-loop-waits)
uses Pascal's identity, including the case of no extra
steps. The Lean proof concludes that the degree is $r$
and the leading coefficient is positive.
-/

end Collatz.Fibers
