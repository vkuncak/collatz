import Collatz.RowBudget

/-!
# Counting through every change of least row

Take any $L$ consecutive dates on the trajectory
from $x>0$. Suppose they contain no visit to one.
Let $Z$ be the number of dates on which the inverse
estimate is correct (the length of `Multiplier.zeroTimes`).
If $a$ is the first least row in the block, we have
$$
        10 Z \le L+9 W(a) \le L+45x .
$$
No waiting period is required.

To see this, take a longest initial segment with
unchanged least start $a$, stopping also when we
have used $10c(a)$ dates. If it is full, the number
of correct dates is at most one tenth of its length.
Otherwise the excess of ten times the count over
the length is at most $9c(a)$. This is the last
segment or the least row drops. In the second case,
$W$ decreases by at least $c(a)$ and we can start
over. The following cutting lemma works for any
nonincreasing sequence of natural numbers.
-/

namespace Collatz.Multiplier

variable {x a n b L d : Nat}

theorem constant_piece (f : Nat → Nat) (h : ∀ {i j}, i≤j → f j≤f i) (n : Nat)
    (p : 0<b) :
    ∃ d, 0<d ∧ d≤b ∧ (∀ t, n≤t → t<n+d → f t=f n) ∧
      (d=b ∨ f (n+d)<f n) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases r : b=0
    · exact ⟨1,by omega,by omega,fun t l u => congrArg f (by omega),Or.inl (by omega)⟩
    obtain ⟨d,k,l,c,u⟩ := ih (by omega)
    by_cases w : f (n+d)<f n
    · exact ⟨d,k,by omega,c,Or.inr w⟩
    have e : d=b := u.resolve_right w
    have m := h (show n≤n+d by omega)
    refine ⟨d+1,by omega,by omega,fun t i j => ?_,Or.inl (by omega)⟩
    by_cases v : t<n+d
    · exact c t i v
    rw [show t=n+d by omega]
    omega

theorem zero_split (x n d L : Nat) :
    (zeroTimes x n (d+L)).length=(zeroTimes x n d).length+(zeroTimes x (n+d) L).length := by
  unfold zeroTimes
  rw [← List.range'_append_1,List.filter_append,List.length_append]

theorem zero_le (x n L : Nat) : (zeroTimes x n L).length≤L := by
  simpa [zeroTimes] using List.length_filter_le (fun t => decide (errorAt x t=0)) (List.range' n L)

theorem LongLaps.moving_bound (long : LongLaps) (p : 0<x)
    (nc : ∀ t, n≤t → t<n+L → walk t x≠1) :
    10*(zeroTimes x n L).length≤L+9*rowBudget (rowAt x n) := by
  induction L using Nat.strongRecOn generalizing n with
  | ind L ih =>
    by_cases pos : 0<L
    · let a := rowAt x n
      have ap : 0<a := least_positive n (walk_pos p n)
      have cp : 0<rowCost a := by unfold rowCost; omega
      have m : 0<min L (10*rowCost a) := by omega
      obtain ⟨d,r,l,c,w⟩ := constant_piece (rowAt x) (fun h => row_later x h) n m
      have cut : d≤L := by omega
      have cost : d≤10*rowCost a := by omega
      have z := long.cost (a:=a) p c (fun t i j => nc t i (by omega)) cost
      have small := zero_le x n d
      have part : 10*(zeroTimes x n d).length≤d+9*rowCost a := by omega
      by_cases last : d=L
      · have e := budget_drop ap
        rw [← last]
        change 10*_≤d+9*rowBudget a
        omega
      have tail := ih (L-d) (by omega) (n:=n+d) (fun t i j => nc t (by omega) (by omega))
      have eq := zero_split x n d (L-d)
      rw [Nat.add_sub_of_le cut] at eq
      rw [eq]
      have ne := budget_mono (row_later x (show n≤n+d by omega))
      change 10*_≤L+9*rowBudget a
      change rowBudget _≤rowBudget a at ne
      rcases w with full|drop
      · have : d=10*rowCost a := by omega
        omega
      have := budget_drop (show rowAt x (n+d)<a from drop)
      omega
    have := zero_le x n L
    omega

theorem LongLaps.linear_bound (long : LongLaps) (p : 0<x)
    (nc : ∀ t, n≤t → t<n+L → walk t x≠1) :
    10*(zeroTimes x n L).length≤L+45*x := by
  have := long.moving_bound p nc
  have := budget_bound (rowAt x n)
  have := (row_at_bounds x n).1
  omega

/-!
# Two short tables

Follow $27$ through step five. The binary word
$11011$ just misses the allowed pattern because
of its final rise. The least start stays at $27$,
but the estimate at the last step is $28$.

For $11$ the estimate is correct at all eleven
dates through the first visit to one. The least
row changes three times. Inspect the pairs
$(a_n,D_n)$ (`Multiplier.inverseTable`) below.
-/

def inverseTable (x L : Nat) :=
  (List.range L).map (fun i => (rowAt x i,profileStart i (walk i x)))

theorem table27 : inverseTable 27 6 =
    [(27,27),(27,27),(27,27),(27,27),(27,27),(27,28)] := by decide +kernel

theorem table11 : inverseTable 11 11 =
    [(11,11),(11,11),(11,11),(11,11),(11,11),(10,10),
     (3,3),(3,3),(3,3),(1,1),(1,1)] := by decide +kernel

/-!
# A known length, an unknown starting date

Put $L=5x+1$. If every estimate is right, then $Z=L$
and the inequality fails. Hence one of these dates
**is** a visit to one. Conversely once the trajectory
has reached one, any sufficiently late block works.
For a fixed positive $x$ we can thus replace the
requirement of arbitrarily long runs by one run of
known length (`Multiplier.CorrectBlock`).

For example a block of $56$ correct estimates for
$x=11$ forces a visit to one in that block. There
is no deadline here for finding such a block.
[The unconditional theorems](results.html#r-exact-window)
use the cycle estimate in the Mathlib development.
-/

def CorrectBlock (x n L : Nat) := ∀ t, n≤t → t<n+L → errorAt x t=0

theorem LongLaps.visit_of_count (long : LongLaps) (p : 0<x)
    (z : L+45*x<10*(zeroTimes x n L).length) :
    ∃ t, n≤t ∧ t<n+L ∧ walk t x=1 := by
  apply Classical.byContradiction
  intro h
  exact Nat.not_lt_of_ge (long.linear_bound p (fun t i j e => h ⟨t,i,j,e⟩)) z

theorem LongLaps.known_window (long : LongLaps) (p : 0<x)
    (f : CorrectBlock x n (5*x+1)) :
    ∃ t, n≤t ∧ t<n+(5*x+1) ∧ walk t x=1 := by
  apply long.visit_of_count p
  rw [full_block f]
  omega

theorem LongLaps.one_window (long : LongLaps) (p : 0<x) :
    Reaches T x 1 ↔ ∃ n, CorrectBlock x n (5*x+1) := by
  refine ⟨fun h => (reached_exact h).runs _,?_⟩
  rintro ⟨n,f⟩
  obtain ⟨t,_,_,e⟩ := long.known_window p f
  exact ⟨t,e⟩

/-!
## Exercise 36.2

**Statement.** A block of $100x$ dates contains no
one. Could one in five of the estimates be right?
What if the block begins very early?

<details class="proof" markdown="1">
<summary>Solution</summary>

The bound is $10Z\le 145x$. Since $x>0$, this gives
$Z<20x$ even for the very first block.

</details>

**Open question** How long can an initial run of
correct estimates be before reaching one? A family of
all-rise paths gives at least logarithmic length. The
linear bound accounts even for rows the trajectory
may never use.
-/

end Collatz.Multiplier
