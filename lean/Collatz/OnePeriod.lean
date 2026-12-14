import Collatz.RootPath

/-!
# Chapter overview

Chapter 1 asked how high a single row could climb. Chapter
13 counted the different entries in an entire table. Here
we combine those questions. **How many distinct entries lie
within a prescribed factor of the maximum?**

Use $2^t$ starts, from $0$ through $2^t-1$, and columns $0$
through $t$ of the shortcut (`T`). The upper corner is
$3^t-1$ by the [sharp growth bound](results.html#r-sharp)
and the all-odd climb. The [fixed-time maximum](results.html#r-fixed-time)
(`WordGrowth.M`) looks at a single column. The table
(`FirstRows.seen`) includes earlier values. Each counts once.

Try $t=4$. Of the 23 different values, just three reach at
least 27. They are $35,53,80$, all on the last row. We
will prove this pattern for **every** $t\ge2$. Then lower
the threshold to $3^h$. The interesting question becomes
how often many paths merge into one high value.

A second comparison brings the first discovery time back
into the picture. Add the heights of the high entries.
Then add the number of steps left at their first appearances.
We will find a [conversion between the two sums](results.html#r-time-height)
and use the [last three values](results.html#r-top-clock)
to see where that conversion breaks down.

Finally consider every value again. Count each once, then
weight it by its height, then by the square of its height.
[Which columns matter](results.html#r-three-clocks) depends
on which of these three questions we ask. At the end we
return to an individual word. Its [least starting point](results.html#r-source-digits)
will help us find the share of the squares seen for the
first time in the very last column.

These counts describe rare large excursions in a specified
amount of time. No claim about their eventual return to one
is needed.
-/

/-!
# Near the top of the table

The preceding lessons counted heights near the scale reached
by most of the **weight**. What happens much higher up? The
error in the scaled count can exceed the entire quantity we
want to measure. We return to the exact progression of a word
(`ResidueProduct.Line`).

Suppose we have $b$ complete binary periods of starts for a
word $w$ of length $i$ with $s$ rises. Its first destination
$r$ satisfies $0\le r<3^s$. Its entire list of destinations is
$$
 r,\quad r+3^s,\quad\ldots,\quad r+(b-1)3^s .
$$
In particular **every** entry is strictly below $b3^s$. The
additive ones in the shortcut do not require any error term
here.
-/

namespace Collatz.ResidueProduct

open Collatz.FirstRows

def endpoint (w : Word) (j : Nat) := residue w + 3^ones w*j

theorem endpoint_bounds (w : Word) (j : Nat) :
    3^ones w*j ≤ endpoint w j ∧ endpoint w j < 3^ones w*(j+1) := by
  have := residue_lt w
  rw [endpoint,Nat.mul_succ]
  omega

theorem endpoint_hits (w : Word) (j : Nat) : Root w (endpoint w j) := by
  rw [root_iff,endpoint,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (residue_lt w)

theorem Line.slot {w : Word} {x y b : Nat} (e : Line w x y)
    (p : x<2^w.length*b) : ∃ j<b, y=endpoint w j := by
  let j := y / 3^ones w
  have f : y=endpoint w j := by
    rw [endpoint,← (root_iff w y).mp e.root,Nat.mod_add_div]
  obtain ⟨a,g⟩ := (root_residue w).line
  have d := g.periods j
  change Line w (a+2^w.length*j) (endpoint w j) at d
  rw [← f] at d
  have h : x=a+2^w.length*j := by
    unfold Line at e d
    apply Nat.eq_of_mul_eq_mul_left (by exact Nat.pow_pos (n:=ones w) (by decide : 0<3))
    exact Nat.add_right_cancel (e.symm.trans d)
  refine ⟨j,?_,f⟩
  rw [h] at p
  exact Nat.lt_of_mul_lt_mul_left (a:=2^w.length) (by omega)

theorem endpoint_seen {w : Word} {t b j : Nat} (l : w.length≤t) (h : j<b) :
    endpoint w j ∈ seen T (2^w.length*b) t := by
  obtain ⟨x,p,e⟩ := first_and_all w
  rw [all_seen]
  refine ⟨x+2^w.length*j,w.length,?_,l,e j⟩
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_succ]
  omega

theorem endpoint_unique {v w : Word} {a b : Nat}
    (p : Credit 0 v) (q : Credit 0 w)
    (l : v.length=w.length) (h : ones v=ones w)
    (e : endpoint v a = endpoint w b) : v=w ∧ a=b := by
  have f := endpoint_hits v a
  have g := endpoint_hits w b
  unfold Root at f g
  rw [l,e,h] at f
  have t := Credit.separate p q l h (by rw [h,← f,← g])
  subst v
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3))
    (Nat.add_left_cancel e)⟩

/-!
## Building many high values

For a deadline $t=m+1$ take $b2^{m+1}$ starts. Consider
the words of length $m$ with $h$ rises. In the **second**
half of their periods every endpoint lies in
$[b3^h,2b3^h)$. The score rule (`ResidueProduct.Credit`)
makes all these values different even across words. The
statement `ResidueProduct.endpoint_unique` uses both the fixed
length and the fixed number of rises.

For instance, take $t=9$, $b=1$, $h=7$. Place the only
fall in position 4, 5, 6, 7 or 8 to keep the score strictly
positive after every step. These five words give the five
different values below. The threshold is $3^7=2187$.
-/

theorem five_witnesses :
    [359,495,415,447,383].map (orbit T 8) = [3077,4238,3554,3827,3280] := by
  decide +kernel

end Collatz.ResidueProduct
