import Collatz.LapTimes
import Collatz.GapTest

/-!
# Chapter overview

The list $12,25,37,50,62$ in [Chapter 62](Chapter62.html)
starts a much longer pattern. This chapter explains
why it appears, and gives a way to test **any fixed
list** of missing bits by searching a smaller machine.

Here is the question about the ordinary shortcut (`T`).
Fix bit positions $S$ with smallest $a$ and largest $B$.
Number the bits starting at zero. Can the ratio
$T^t(x)/x$ become arbitrarily large while every bit in
$S$ is zero in all $t+1$ values (`Twelve.Gains`)?
The positive start and time may depend on the gain.

* Test just the cycles at width $a+1$. A cycle answers
  yes if its input parities have $3^h>2^p$ and occur
  on a cycle at **every** requested width $b+1$
  (`Twelve.criterion`). Here $h$ counts odd steps
  and $p$ counts all steps in a lap.
* If two positions differ by twelve the entire answer
  is explicit. **All** requested positions must be
  positive and congruent to 0 or 12 modulo 25
  (`Twelve.at_twelve`). This is also sufficient.
* To allow $n\ge2$ omissions, the least possible
  highest position is $\lfloor25n/2\rfloor$
  (`Twelve.capacity`). For six, we must go as high
  as bit 75. The proof of the general test works
  independently of the finite calculations for
  these two sharper conclusions.

We begin with why a gap of twelve forces one
particular cycle. You can also start at
**Finding an expanding lap** for the general test.

-/

/-!
# Why keep fifteen bits?

Consider the **unsigned** machine
$W_{B+1}(x)=T(x)\bmod 2^B$ (`Wrap.step`).
Suppose it cycles with at least one overflow and
keeps bit $b=B-12$ clear (`Twelve.Pair`).
If it ever went below $2^b$ it could never cross
that level without setting bit $b$. Thus all
states lie in $[2^b,2^B)$.

For $b\ge3$ discard $b-3$ low bits of the state
$y$. Keep the row $u=\lfloor y/2^{b-3}\rfloor$
(`Gap.row`). The row has fifteen bits, including
the three just below the forbidden position.
The discarded fraction is unknown. The possible
next rows are

* $\lfloor u/2\rfloor$ for even $y$,
* $\lfloor3u/2\rfloor$ or $\lfloor3u/2\rfloor+1$
  for odd $y$, reduced modulo $32768$.

Each arrow is a possibility. We have not required
the discarded bits to be consistent across arrows.
We only need to keep every real step. Label a short
list of rows by a proposed phase (`Twelve.mark`).
Phases 0 through 6 should advance cyclically, 7
should stay at 7 and label 8 means unclassified.
-/

namespace Collatz.Twelve

open Gap

def mark (u : Nat) : Nat :=
  if 11776≤u && u≤11777 then 0 else
  if 17664≤u && u≤17665 then 1 else
  if 26497≤u && u≤26498 then 2 else
  if 6978≤u && u≤6979 then 3 else
  if 10467≤u && u≤10469 then 4 else
  if 15701≤u && u≤15703 then 5 else
  if 23552≤u && u≤23555 then 6 else
  if (8065≤u && u≤8066) || (12098≤u && u≤12099) ||
     (18148≤u && u≤18149) || (27222≤u && u≤27223) ||
     (13796≤u && u≤13797) || (20694≤u && u≤20695) ||
     (31042≤u && u≤31043) then 7 else 8

def advance (k : Nat) := if k=7 then 7 else (k+1)%7

def away : View := { wrappedView 12 with
  keep := fun u => (wrappedView 12).keep u && decide (8≤mark u) }

def checkEdge (A : Array Bool) (u v : Nat) (odd : Bool) :=
  !look A v || (mark v==advance (mark u) && odd==decide (mark u≠6))

def stays : Bool :=
  let A := (wrappedView 12).table 23
  let out := (wrappedView 12).out
  (List.range 32768).all fun u =>
    decide (8≤mark u) ||
    (checkEdge A u (u/2) false &&
     checkEdge A u (out (3*u/2)) true &&
     checkEdge A u (out (3*u/2+1)) true)

def enters : Bool :=
  let A := away.table 29
  (List.range 32768).all fun u => !look A u

def pass := enters && stays

variable {u v : Nat}

theorem ends (ok : pass=true) (h : away.reaches 29 u=true) : False := by
  have sz := (Bool.and_eq_true _ _).mp (View.valid_of h)
  have l : u<32768 := of_decide_eq_true sz.1
  have g := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).1 u (List.mem_range.mpr l)
  simp only [Bool.not_eq_true',View.correct,h] at g
  exact Bool.noConfusion g

theorem progress (ok : pass=true) (s : u<32768) (m : mark u<8)
    (h : live 12 23 v=true) {odd : Bool}
    (e : (odd=false ∧ v=u/2) ∨
         (odd=true ∧ (v=(wrappedView 12).out (3*u/2) ∨
                      v=(wrappedView 12).out (3*u/2+1)))) :
    mark v=advance (mark u) ∧ odd=decide (mark u≠6) := by
  have g := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 u (List.mem_range.mpr s)
  simp only [decide_eq_false (Nat.not_le_of_gt m),Bool.false_or,Bool.and_eq_true] at g
  have t : checkEdge ((wrappedView 12).table 23) u v odd=true := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact g.1.1
    · exact g.1.2
    exact g.2
  unfold live at h
  simpa [checkEdge,View.correct,h] using t

end Collatz.Twelve
