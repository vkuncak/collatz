import Collatz.StreamSoloGrowth
import Collatz.TwoPowers

/-!
# Which finite checks are covered?

The [comparison theorem](Chapter32.html) ties several tests
to the same multiplier decision (`Multiplier.AgreeTests`).
When it applies we recover exactly our two-clock question.
For a short deadline $t\le1024$ and $x>0$ with $1024t\le x$
we can use just the two checked gaps between powers. This
covers the upper half of a 64-bit interval at 64 steps with
room to spare.
-/

namespace Collatz.Obdd

open Multiplier WordGrowth

theorem equivalent {x t : Nat} (a : AgreeTests x t) :
    Solo t x ↔ ¬Loss x t := by
  constructor
  · intro h
    exact a.1.mpr fun v s p l _ => h t (Nat.le_refl _) v s p (.inl l)
  intro w
  exact both_clocks w ((odd_prefix_iff ..).mpr (a.2.2.mp w))

theorem short {x t : Nat} (p : 0<x) (l : t≤1024) (b : 1024*t≤x) :
    Solo t x ↔ ¬Loss x t := by
  apply equivalent
  apply tests_at p gap_pair.1 gap_pair.2 (by decide) (by omega)
  intro i m
  exact .inr (.inl (by unfold falls;omega))

/-!
# Why the count still has the classical exponent

The remaining proofs use [Lean with Mathlib](results.html#r-solo-entropy).
Here is the argument in four steps.

1. Put independent probability $p>\alpha=\log_3 2$ on a
   rise, with $p<1$. By [Chapter 19](Chapter19.html), winners
   have mass bounded below by a positive constant. The mass
   still winning at $n$ but losing later is at most $C a^n$
   with $a<1$. If **one** extension of length $m$ loses, at
   least $(1-p)^m$ of the prefix mass can be charged to this
   decrease. Choose $D$ so that $a^D<1-p$. Then for
   $m=\lfloor n/D\rfloor$ a positive mass still wins under
   **every** extension (`Survival.linear_tails` in Mathlib).
2. A positive mass at bias $p$ requires at least
   $2^{(H_2(p)-o(1))n}$ words. To see this, discard the
   vanishing mass with more than $(p+\epsilon)n$ rises
   and bound the probability of each remaining word.
   Let $p$ approach $\alpha$ from above. For each
   $\gamma<H_2(\alpha)$ we obtain at least $2^{\gamma n}$
   words, with a choice of $D$ depending on $\gamma$.
3. Each such word supplies a different start **in every
   block**, giving the lower bound for the two-clock test
   up to $n+\lfloor n/D\rfloor$. The same starts have
   grown by a factor at least $2^{\lfloor n/D\rfloor}$
   at step $n$. The [odd-stride theorem](results.html#r-solo-strides)
   even allows choosing a different progression at each width.
4. On the other side, simply avoiding a drop by step $n$
   already requires at least $\alpha n$ rises when
   $x\ge2^n$. This gives at most $2^{H_2(\alpha)n}$ starts
   in each block. Squeezing gives the exact exponential rate
   for $n$ plus any sublinear number of steps.

This is a lower bound for **listing** the survivors.
[Chapter 85](Chapter85.html) shows why a diagram for a
question can be much smaller than its list of answers.
Also, a smaller visitor may arrive later using more rises.
That kind of evidence is outside both budgets.

**Open question.** How cheaply can one check the surviving
paths symbolically when the deadline exceeds the width by a
fixed positive fraction?

## Exercise 86.1

**Statement.** We know that for some $D$ a word of length
$n$ wins for every extension of length $\lfloor n/D\rfloor$.
Does this mean it has an infinite winning extension?

<details class="proof" markdown="1">
<summary>Solution</summary>

No such conclusion follows from this finite guarantee.
Even winning at a node does not guarantee a single winning
child. An [example](Chapter31.html) is the length-17 word
from 59,135. The argument allows a different set of winning
prefixes for each $n$. Nothing here proves a never-ending
climb from an ordinary integer.

</details>
-/

end Collatz.Obdd
