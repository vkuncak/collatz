import Collatz.SameSource

/-!
# Binary periodicity and ternary periodicity

We can state the equivalence without mentioning the
multiplier competition at all. Fix a horizon $N$.

* **Binary statement.** For every $n\le N$, whether
  $T^n(x)$ first appears at cell $(x,n)$ in the
  table of rows through $x$ is periodic in $x$
  with period $2^n$ (`Multiplier.OwnRow`).
* **Ternary statement.** For every $n\le N$ the
  inverse error (`Multiplier.excess`) is periodic
  in the target with period $3^n$.

**Theorem.** These statements are equivalent. Each
one includes the initial period, starting at zero.
No claim is made that a period is the least one.

Why does the binary statement suffice? By [Chapter
25](Chapter25.html) the multiplier test holds exactly
when the cell comes first on **all positive lifts**
$x+j2^n$, $j\ge1$. If first arrival is periodic,
we can include $x$ itself. Conversely, the multiplier
test depends only on $x\bmod 2^n$, so its agreement
with first arrival implies periodicity. Now use
the previous lesson.

A single discrepancy on a row already gives an
exact place to look on the ternary side. The error
drops on shifting the target $T^n(x)$ by $3^n$.
The size of the drop is $b-a$, the gap between
the least maximizer and the actual least start.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {x n y N : Nat}

theorem binary_own_iff (n : Nat) :
    (∀ x, OwnRow (x+2^n) n ↔ OwnRow x n) ↔ (∀ x, ¬Loss x n ↔ OwnRow x n) := by
  constructor
  · intro u x
    have f (r : Nat) : OwnRow (x+2^n*r) n ↔ OwnRow x n := by
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.mul_succ,← Nat.add_assoc,u,ih]
    rw [winner_copies]
    exact ⟨fun p => (f 1).mp (p 1 (by decide)), fun p r _ => (f r).mpr p⟩
  intro u x
  rw [← u,← u,loss_step]

theorem binary_ternary (N : Nat) :
    (∀ n≤N, ∀ x, OwnRow (x+2^n) n ↔ OwnRow x n) ↔
    (∀ n≤N, ∀ y, excess n (y+3^n)=excess n y) := by
  rw [power_period_iff]
  exact ⟨fun p n l => (binary_own_iff n).mp (p n l),
    fun p n l => (binary_own_iff n).mpr (p n l)⟩

theorem period_jump (p : Preferred n y x) :
    excess n y=excess n (y+3^n)+(x-leastInput n y) := by
  obtain ⟨s,a⟩ := p.1
  have := input_le a.1 a.2.1
  have := a.le_start
  rw [p.excess_step,excess]
  omega

theorem breaks_on_row (q : ¬(¬Loss x n ↔ OwnRow x n)) :
    excess n (walk n x+3^n) < excess n (walk n x) := by
  apply Nat.lt_of_le_of_ne (excess_decreases ..)
  exact fun h => q (preferred_own ((excess_eq_iff ..).mp h))

/-!
# One more binary test

For positive starts and uniqueness under the rise budget,
use the
eventual test of [Chapter 26](Chapter26.html).
This gives another equivalence at a fixed time.
It is about periodicity of `Multiplier.OddMinimum`.
It does not assert that the two different uniqueness
tests must fail first at the same time.
-/

theorem binary_odd_iff (n : Nat) :
    (∀ x, 0<x → (OddMinimum (x+2^n) n ↔ OddMinimum x n)) ↔
    (∀ x, 0<x → (¬Loss x n ↔ OddMinimum x n)) := by
  constructor
  · intro u x p
    have f (r : Nat) : OddPrefixes (x+2^n*r) n ↔ OddMinimum x n := by
      rw [odd_prefix_iff]
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.mul_succ,← Nat.add_assoc,u _ (by omega),ih]
    rw [← odd_eventual_iff]
    constructor
    · intro g
      obtain ⟨r,_,w⟩ := g 0
      exact (f r).mp w
    exact fun p b => ⟨b,Nat.le_refl _,(f b).mpr p⟩
  intro u x p
  rw [← u _ (Nat.lt_of_lt_of_le p (Nat.le_add_right x (2^n))),← u _ p,loss_step]

end Collatz.Multiplier
