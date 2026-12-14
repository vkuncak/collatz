import Collatz.PairOffset
import Collatz.PairWeights

/-!
# From a limiting statement to a computable number

There are now two measurements at a finite time $n$.

* Square each final height. What fraction of that sum
  comes from winning rows?
* Give a word with $h$ rises mass $9^h/10^n$.
  How much mass do the winning words carry?

These two quantities approach the same number $\sigma$.
The [error bound](results.html#r-late-loss) concerns the
**second** measurement. It is enough to compute $\sigma$,
even though it gives no speed for the first limit.

Use an integer numerator for the second measurement.
The test `Multiplier.rejected` checks every rival in a
finite rectangle. We can therefore compute the numerator
(`Multiplier.winningMass`) without any real arithmetic.
At $n=4$ we get $8019/10000$. The corresponding fraction
of actual squared heights is $6969/8097$.
-/

namespace Collatz.Multiplier

open Neighbors

def winningMass (n : Nat) :=
  tally n (fun x => if rejected x n then 0 else square n x)

theorem mass_four : winningMass 4=8019 := by decide +kernel

/-!
## How many words must we test?

A direct way to turn an error bound into a program is
to choose a deadline that depends on the requested
precision, then round the finite answer down. Here is
one explicit choice. Set
$$
 B=25(8\cdot20^{20}+1),\qquad a=1-1/B.
$$
The [proof for sums of errors](results.html#r-tail-sequence)
bounds the error at $n$ by $5B^5 a^{n+1}$. Since
$a^B\le1/2$ and $5B^5<2^{480}$, taking $n=B(k+480)$
suffices for absolute error at most $2^{-k}$.

This program has an enormous running time. Even for
one bit it would attempt to build a table with
$2^{481B}$ entries. We include it to specify a total
function with a [proved accuracy](results.html#r-winning-bits).
The small example above is a sensible computation to run.
-/

def errorBlock := 25*(8*20^20+1 : Nat)

def wordDepth (k : Nat) := errorBlock*(k+480)

def winningBits (k : Nat) :=
  let n := wordDepth k
  (2^k*winningMass n)/10^n

theorem block_size : 1<errorBlock ∧ 5*errorBlock^5<2^480 := by decide +kernel

theorem bits_bracket (k : Nat) :
    winningBits k * 10^wordDepth k ≤ 2^k*winningMass (wordDepth k) ∧
    2^k*winningMass (wordDepth k) < (winningBits k+1)*10^wordDepth k := by
  have bracket (x n : Nat) (h : 0<n) : x/n*n≤x ∧ x<(x/n+1)*n :=
    ⟨Nat.div_mul_le_self ..,by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ x h⟩
  exact bracket _ _ (Nat.pow_pos (by decide : 0<10))

/-!
## Exercise 19.9

**Statement.** Rounding down costs one unit of the last
place. Why is the final error still at most $2^{-k}$
rather than twice that?

<details class="proof" markdown="1">
<summary>Solution</summary>

The finite mass is an **upper** bound. Both the true
limit and the rounded number lie between the finite
mass minus $2^{-k}$ and the finite mass.

</details>

The [analyticity theorem](results.html#r-bias-series)
says more about how the limiting probability varies
with the bias. For each bias strictly above $\log_3 2$
the limit is locally given by a convergent power series.
The proof sums the polynomials for first losses. At
the threshold this power-series description breaks down.
-/

end Collatz.Multiplier
