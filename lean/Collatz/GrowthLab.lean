import Collatz.PeakTail
import Collatz.Trace

/-!
# How big can the value get in a given time?

We measure time in applications of `T`. For every start $x$ and every
time $t$, `envelope` gives the sharp bound

$$
T^t(x)+1 \le (3/2)^t (x+1).
$$

Here $T^t$ means iteration. Even if we vary the starting point, **the
growth factor of the shifted value** is at most singly exponential in the
number of steps. This says nothing about how long a trajectory can run
before reaching 1. It supplies no bound on the global maximum as a
function of $x$ alone.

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

theorem ones_prefix (k s : Nat) :
    walk k (2^(k+s)-1) + 1 = 3^k * 2^s := by
  apply odd_run_shift
  rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]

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
minimum. The next value after $3^r-1$ is always half as large.

</details>
-/

theorem least_climb (r x : Nat) (h : ∀ i, i < r → walk i x < walk (i+1) x) :
    2^r-1 ≤ x := by
  have le := Nat.le_of_dvd (Nat.succ_pos x) ((PeakTail.climb_iff x r).mp h)
  omega

theorem mersenne_rises (r : Nat) :
    ∀ i, i < r → walk i (2^r-1) < walk (i+1) (2^r-1) := by
  apply (PeakTail.climb_iff _ _).mpr
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  exact Nat.dvd_refl _

end Collatz.Lesson
