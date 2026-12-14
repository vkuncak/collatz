import Collatz.PeakTail
import Collatz.Trace

/-!
# Chapter overview

The conjecture asks whether each trajectory eventually comes
down to 1. A different question is how high it can climb first.
We can ask about height even when we have no bound on the
return time. Fix a bit length $k$ (`WordGrowth.bits`) and a time
$t$. Compare the endpoints of all those starts using $M(k,t)$
(`WordGrowth.M`).

Write 1 for a step with odd input and 0 for a step with even
input. A **word** is this string in order of execution
(`Coordinated.matchesWord`). The start $2^k-1$ begins with $k$
rises and reaches $3^k-1$. This sets a natural scale
$x^{\log_2 3}$. What if we tolerate a fall, then arrange another
long climb? The output of the first climb has to supply the
low binary digits that make the second one possible.

The first nine sections put a number on this trade. Count the falls
(`WordGrowth.falls`), subtract three times this count from the
time, then subtract $k$. The result (`WordGrowth.score`) tells
us when combinations of climbs cross a specific height threshold.
A bound in **time** and a bound in **starting size** answer
different questions.

There are three further ways to use the word. Stop at the
next fall (`FallClock.step`) and [compare the highest peak
with the latest one](results.html#r-two-times). Keep only
the latest times (`FallClock.latest`) and see what they imply
about [height](results.html#r-time-envelope) and [eventual
repetition](results.html#r-clock-limits). Finally, keep the
order of the letters. It controls [where a peak occurs](results.html#r-peak-position)
and lets us [select starts](results.html#r-record-tree) for
the search in Chapter 4.
-/

/-!
# How big can the value get in a given time?

We measure time in applications of `T`. For every start $x$ and every
time $t$, `PeakTail.envelope` gives the sharp bound

$$
T^t(x)+1 \le (3/2)^t (x+1).
$$

Here $T^t$ means iteration. Even if we vary the starting point, **the
growth factor of the shifted value** is at most singly exponential in the
number of steps. This says nothing about how long a trajectory can run
before reaching 1. It supplies no bound on the global maximum as a
function of $x$ alone.

<details class="proof" markdown="1">
<summary>Proof</summary>

If $x$ is odd, then $T(x)+1=3(x+1)/2$. If $x$ is even, then
$T(x)+1=(x+2)/2<3(x+1)/2$. Use the inequality at each step. After
$t$ steps we have picked up at most $t$ factors of $3/2$. The Lean
statement multiplies by $2^t$ to avoid fractions.

</details>

## A family reaching the ceiling

Write $x+1$ as $2^{k+s}$. During the first $k$ steps we have

$$
T^k(2^{k+s}-1)+1 = 3^k 2^s .
$$

Each arrow removes one factor of 2 and introduces one factor of 3. In
binary $2^{k+s}-1$ is a row of ones. The length of that row counts the
initial increases. At $s=0$ we get a particularly simple family.
-/

namespace Collatz.Lesson

/-- Each step replaces one factor of two in the shifted start by a three. -/
theorem ones_prefix (k s : Nat) :
    walk k (2^(k+s)-1) + 1 = 3^k * 2^s := by
  apply odd_run_shift
  rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]

/-- A start with k binary ones reaches three to the k minus one at time k. -/
theorem mersenne (k : Nat) : walk k (2^k-1) = 3^k-1 := by
  have h := ones_prefix k 0
  simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at h
  omega

theorem fifteen : trajectory 15 4 = [15, 23, 35, 53, 80] := by decide

/-!
## Exercise 3.1

**Statement.** Find the smallest positive start admitting four strict
increases. What happens at the fifth arrow? Generalize the minimum to
$r \ge 1$ increases.

<details class="proof" markdown="1">
<summary>Solution</summary>

By `climb_iff` we need $16$ to divide $x+1$, so the smallest start is
$15$. Its shifted values are $16,24,36,54,81$. The last unshifted value
is 80, so it drops to 40. In general $2^r$ must divide a positive
integer $x+1$, and hence $x \ge 2^r-1$. The family above realizes this
minimum. Here is the whole run for four rises.

$
15\to23\to35\to53\to80 .
$

The next value after $3^r-1$ is always half as large.

</details>
-/

/-- Every start that rises for r steps is at least two to the r minus one. -/
theorem least_climb (r x : Nat) (h : ∀ i, i < r → walk i x < walk (i+1) x) :
    2^r-1 ≤ x := by
  have le := Nat.le_of_dvd (Nat.succ_pos x) ((PeakTail.climb_iff x r).mp h)
  omega

theorem mersenne_rises (r : Nat) :
    ∀ i, i < r → walk i (2^r-1) < walk (i+1) (2^r-1) := by
  apply (PeakTail.climb_iff _ _).mpr
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  exact Nat.dvd_refl _

/-!
## Can a fall be made up later?

For fixed $x$ and $t$ the following three statements are equivalent.

1. The shifted value reaches its exponential ceiling at time $t$.
2. The first $t$ steps all rise strictly.
3. The binary expansion of $x$ ends with at least $t$ ones, or
   equivalently $2^t\mid x+1$.

A fall at even one step therefore leaves the value strictly below
that ceiling at every subsequent finite time.

<details class="proof" markdown="1">
<summary>Proof</summary>

Equality forces $2^t$ to divide $3^t(x+1)$. Since $2^t$ and $3^t$
are coprime, all the factors of two must come from $x+1$. Conversely
write $x+1=2^t w$. After $i\le t$ steps the shifted value is
$3^i2^{t-i}w$. This rises at each step and reaches $3^t w$ at the end.

</details>
-/

/-- Equality in the exponential bound is exactly a divisibility test. -/
theorem ceiling_iff (x t : Nat) :
    2^t * (walk t x + 1) = 3^t * (x+1) ↔ 2^t ∣ x+1 := by
  constructor
  · intro h
    have cop : Nat.Coprime (2^t) (3^t) :=
      Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
    exact cop.dvd_of_dvd_mul_left ⟨walk t x + 1, h.symm⟩
  · intro h
    exact (PeakTail.climb h).2

/-- Even a single non-increasing step prevents equality at the endpoint. -/
theorem ceiling_iff_rises (x t : Nat) :
    2^t * (walk t x + 1) = 3^t * (x+1) ↔
      ∀ i, i < t → walk i x < walk (i+1) x :=
  (ceiling_iff x t).trans (PeakTail.climb_iff x t).symm

end Collatz.Lesson
