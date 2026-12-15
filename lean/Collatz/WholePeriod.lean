import Collatz.PeriodLink
import Collatz.VisitorNative

/-!
# The right row for every target

**Theorem (Lean with one native check).** For every
deadline $n\le1024$ and every nonnegative target $y$,
the least start $a$ is also the least maximizer $b$.
In particular, for **all** $y\ge0$,
$$
                E_n(y+3^n)=E_n(y).
$$
Here $E_n$ is the inverse error (`Multiplier.excess`).
This includes the shift out of the first period,
where the [earlier theorem](Chapter25.html) allowed
a decrease. Through the same range, shifting the
start by $2^n$ preserves the verdict of both the
time and rise tests for every positive start.

There is a second range with **no time restriction**.
The equality $a=b$ holds whenever the estimate $D$
is below $2^{20}$ or $a+85<2^{20}$. The latter
allowance comes from $\lfloor256/3\rfloor$ in the
previous lesson. The error can still be positive.
At $n=5$, $y=71$ we have $a=b=27$ and $D=28$.

The general argument uses the relation between clocks.
The numerical ranges use the same `Multiplier.checked_million`
as the preceding agreement theorem.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth ResidueProduct Neighbors WordComparison FallClock

variable {k v n y N : Nat}

theorem test_ranges (c : v<2^20 ∨ n≤1024) :
    ¬Loss v n ↔ OwnRow v n := by
  by_cases h : v=0
  · subst v;exact zero_walk_own n
  exact (agree_ranges (n:=n) (x:=v) (by omega) (by omega)).2.1

theorem period1024 (l : n≤1024) (y : Nat) : excess n (y+3^n)=excess n y :=
  (power_period_iff 1024).mpr (fun _ a _ => test_ranges (Or.inr a)) n l y

theorem binary1024 (l : n≤1024) (x : Nat) : OwnRow (x+2^n) n ↔ OwnRow x n :=
  (binary_own_iff n).mpr (fun _ => test_ranges (Or.inr l)) x

theorem rise_period1024 (l : n≤1024) {x : Nat} (a : 0<x) :
    OddMinimum (x+2^n) n ↔ OddMinimum x n :=
  (binary_odd_iff n).mpr (fun _ p => (agree_ranges p (Or.inr (Or.inl l))).2.2) x a

theorem always_small (l : profileStart n y<2^20 ∨ leastInput n y+85<2^20) :
    Preferred n y (leastInput n y) := by
  apply equal_if_small (2^20) (fun _ _ u => test_ranges (Or.inl u))
  rcases l with a|a
  · exact a
  have := early_estimate (checked_million ⟨leastInput n y,by omega⟩)
  omega

theorem right_path (l : n≤1024 ∨ profileStart n y<2^20 ∨ leastInput n y+85<2^20) :
    Preferred n y (leastInput n y) := by
  rcases l with a|a
  · exact (excess_eq_iff n y).mp (period1024 a y)
  exact always_small a

theorem true_cost (l : n≤1024 ∨ profileStart n y<2^20 ∨ leastInput n y+85<2^20) :
    ∃ w : Word, w.length≤n ∧ Line w (leastInput n y) y ∧ Live w ∧ excess n y=tag w :=
  preferred_error (right_path l)

/-!
# Which heights can the table see?

At any cutoff $N$ we see precisely the targets with
$a<N$. Hence testing $b<N$ is exact for $n\le1024$.
It is also exact at every deadline for $N+85\le2^{20}$.
This gives a characterization of the **running maximum**
(`WordComparison.runningMax`) by the inverse competition,
for each $k>0$ with $k\le19$ or each $n\le1024$.
Use the [connection with the band](Chapter13.html) to
pass from all starts below $2^k$ to the $k$-bit starts.

Testing the actual winning start $b$ retains strictly
more information than dividing by the best multiplier
and rounding. One can carry this extra integer in the
inverse recursion, preferring the smaller start on a
tie. The characterization does not make that recursion
cheap, and it does not characterize the height at a
single specified time.
-/

theorem preferred_seen (a : n≤1024 ∨ N+85≤2^20) :
    y∈seen T N n ↔ ∃ v, v<N ∧ Preferred n y v := by
  rw [← least_seen]
  constructor
  · intro l
    exact ⟨_,l,right_path (by omega)⟩
  rintro ⟨v,l,b⟩
  obtain ⟨s,h⟩ := b.1
  exact Nat.lt_of_le_of_lt (input_le h.1 h.2.1) l

theorem preferred_maximum (p : 0<k) (a : n≤1024 ∨ k≤19) (B : Nat) :
    runningMax k n ≤ B ↔ ∀ y v, v<2^k → Preferred n y v → y≤B := by
  have t : n≤1024 ∨ 2^k+85≤2^20 := by
    rcases a with a|a
    · exact Or.inl a
    have := Nat.pow_le_pow_right (by decide : 0<2) a
    omega
  rw [FirstRows.maximum_iff p n]
  constructor
  · exact fun h y v l r => h y ((preferred_seen t).mpr ⟨v,l,r⟩)
  intro h y l
  obtain ⟨v,w,u⟩ := (preferred_seen t).mp l
  exact h y v w u

/-!
**Open question** Can choosing the best multiplier
ever exclude the true minimum? A positive answer
would force a first failure of the time comparison.
A negative answer would give global periodicity
of the error at every deadline.
-/

end Collatz.Multiplier
