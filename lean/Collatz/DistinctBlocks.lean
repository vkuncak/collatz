import Collatz.TightWord
import Collatz.QuietRows

/-!
# Chapter overview

How large must a start be for the inverse estimate to
come close to the [upper rate](results.html#r-error-slope)?
For each deadline $n$ and target $y$, compare the true
minimum $x$ (`Multiplier.leastInput`) with the estimate
$\lfloor y/p\rfloor$ (`Multiplier.profileStart`) from the
best multiplier $p$ by time $n$. Through step 8,192
we have [exact answers](Chapter28.html) for the worst
error over all targets. Those answers are attained even
at arbitrarily large targets. What about the errors
relevant to a table of **bounded starting values**?

[Chapter 29](Chapter29.html) showed that a path close to
the upper rate $1/(6\ln 3)$ has almost the smallest
possible number of rises at almost all times. This
makes its parity sequence predictable. We will exploit
a tension. Predictable sequences repeat short pieces,
while a first arrival needs distinct states.

Here is the conclusion. Fix any positive integer $A$.
If **any** start at most $n^A$ reaches the target by
$n$, the error per step stays a positive distance below
the upper rate for all sufficiently large $n$. The
distance can depend on $A$. This also bounds every
target on the trajectory of one fixed positive integer.
The argument does not estimate the time until it
reaches one.
-/

/-!
# Distinguish states by looking ahead

A parity block of length $k$ tells us the state modulo
$2^k$ (`Neighbors.parity_prefix`). On a path with no
repeated states (`BandRecord.Simple`), two distinct
positions with states below $2^k$ therefore have
**different** blocks. Only the two states at the start of the
blocks need to satisfy the size bound.

For example, from 27 we see $27,41,62,31,47,71,107$.
Below $2^6$ the first five states can be identified
from their next six parities, even though the orbit
soon leaves this range.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors BandRecord

variable {k i j s x y : Nat} {w : Word}

theorem identify_block (d : Simple s x) (a : i<s) (b : j<s)
    (u : walk i x<2^k) (v : walk j x<2^k)
    (e : ∀ r, r<k → walk (i+r) x%2=walk (j+r) x%2) : i=j := by
  have l : walk i x%2^k=walk j x%2^k := by
    apply parity_prefix
    intro r h
    have t := e r h
    rwa [walk,orbit_add,orbit_add] at t
  rw [Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v] at l
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (d i j h b l)
  · exact h
  · exact False.elim (d j i h a l.symm)

theorem prefix_rises (a : Line w x y) (h : i≤w.length) :
    oddCount i x = ones (w.take i) := by
  have t : Line (w.take i++w.drop i) x y := by rwa [List.take_append_drop]
  obtain ⟨_,p,_⟩ := t.split
  simpa only [List.length_take,Nat.min_eq_left h] using path_count p

theorem read_count (x i : Nat) :
    oddCount (i+1) x=oddCount i x+walk i x%2 := by
  rw [oddCount_add i 1]
  simp [oddCount]

/-!
# How many bits suffice?

At time $i$ write $X_i=T^i(x)$, $s$ for the full length,
$h_i$ for the rises so far and $h=h_s$. The target $y$
is at least $3^{h-h_i}X_i/2^{s-i}$ since the additions
on this last piece are nonnegative. Multiply through
to get the integer lemma below.

Divide both sides by the best multiplier $p$ and set
$r_i=3^{h-h_i}/(2^{s-i}p)$ as in the
[previous chapter](Chapter29.html). Then
$$
 r_i X_i\le y/p < x+E+1,
$$
where $x$ is the least start and $E$ is the error.
Thus whenever $r_i>1/3$, we have $X_i<3(x+n+1)$,
using [the quarter bound](results.html#r-quarter-error)
$4E\le n$. Precisely these positions have the
smallest possible prefix counts.
-/

theorem suffix_lower (a : Line w x y) (h : i≤w.length) :
    3^ones w * 2^i * walk i x ≤ 2^w.length * 3^ones (w.take i) * y := by
  have t : Line (w.take i++w.drop i) x y := by rwa [List.take_append_drop]
  obtain ⟨z,p,b⟩ := t.split
  have u : walk i x=z := by
    simpa only [List.length_take,Nat.min_eq_left h] using p.orbit_eq
  have g : 3^ones (w.drop i)*z≤2^(w.drop i).length*y := by
    rw [show 2^(w.drop i).length*y=_ from b]
    exact Nat.le_add_right ..
  have e := congrArg ones (List.take_append_drop i w)
  have f := congrArg List.length (List.take_append_drop i w)
  rw [ones_append] at e
  rw [List.length_append,List.length_take,Nat.min_eq_left h] at f
  rw [u,← e,← f,Nat.pow_add,Nat.pow_add]
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (3^ones (w.take i)*2^i) g) _)
  · exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_of_eq (by ac_rfl)

/-!
## Exercise 30.1

**Statement.** Write down the five six-bit blocks in the example
starting at 27. Why could we have seen a repeat with five bits?

<details class="proof" markdown="1">
<summary>Solution</summary>

In time order they are $110111$, $101111$, $011111$, $111110$,
$111101$, with 1 for an odd input. The lemma only rules out
repeated five-bit blocks for states below 32. Some of our states
are larger. In fact the five shorter blocks here are still
different. For an actual repeat take 27 and 59. They agree
modulo 32, so their first five parities agree, and the sixth
distinguishes them.

</details>
-/

end Collatz.Multiplier
