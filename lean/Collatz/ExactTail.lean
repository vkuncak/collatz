import Collatz.ExactHeights

/-!
# The least row eventually stays fixed

Return to our trajectory $y_n=T^n(x)$. At each date
$n$ solve the inverse problem for $y_n$ by that date.
Let $a_n$ be the actual least starting value
(`Multiplier.rowAt`) and $E_n$ the error in rows
(`Multiplier.errorAt`). Both the deadline and the
target move. A least visit at one date can be extended
by appending the same steps to reach a later target.
Hence $a_n$ never increases and eventually equals a
constant $a$.

For positive $x$ the constant satisfies $1\le a\le x$.
We also have $a\le y_n$ for every $n$ because the
empty visit is available. This argument gives no
date by which the least start has settled.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x n t a k y : Nat}

def rowAt (x n : Nat) := leastInput n (walk n x)

def errorAt (x n : Nat) := excess n (walk n x)

theorem row_at_bounds (x n : Nat) : rowAt x n≤x ∧ rowAt x n≤walk n x :=
  ⟨input_le (Nat.le_refl n) rfl,input_le (Nat.zero_le n) (show walk 0 (walk n x)=_ from rfl)⟩

theorem row_later (x : Nat) (h : n≤t) : rowAt x t≤rowAt x n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨s,l,e⟩ := (least_spec n (walk n x)).1
  unfold rowAt
  apply input_le (Nat.add_le_add_right l d)
  unfold walk at *
  rw [orbit_add,orbit_add T n,e]

theorem value_minimum (f : Nat → Nat) (t : Nat) : ∃ N, ∀ n, f N≤f n := by
  suffices ∀ a, ∀ i, f i=a → ∃ N, ∀ n, f N≤f n from this _ t rfl
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro i e
    by_cases p : ∀ n, f i≤f n
    · exact ⟨i,p⟩
    obtain ⟨j,h⟩ := Classical.not_forall.mp p
    exact ih (f j) (by omega) j rfl

theorem settled_row (p : 0<x) :
    ∃ a N, 0<a ∧ a≤x ∧ (∀ t, a≤walk t x) ∧ ∀ t, N≤t → rowAt x t=a := by
  obtain ⟨N,g⟩ := value_minimum (rowAt x) 0
  exact ⟨rowAt x N,N,least_positive N (walk_pos p N),(row_at_bounds ..).1,
    fun t => Nat.le_trans (g t) (row_at_bounds ..).2,
    fun t b => Nat.le_antisymm (row_later x b) (g t)⟩

/-!
# What escape would do to the error

For a fixed positive $x$ take $k$ with $x<2^k$.
Whenever $E_n=0$ the current height must be below
$3^k$. Hence on an escaping path the estimate would
be wrong at **every sufficiently late date**.
Conversely, once the trajectory reaches $1$, all
later heights are $1$ or $2$. For either target the
short path from $1$ is exact as soon as we have a
budget of one step.

We still have to address the hypothetical case of
a different cycle. There are only finitely many
heights on it, so the height bound by itself cannot
finish the comparison.
-/

def EventuallyExact (x : Nat) := ∃ N, ∀ n, N≤n → errorAt x n=0

theorem escape_errors (e : Escapes T x) : ∃ N, ∀ n, N≤n → 0<errorAt x n := by
  obtain ⟨N,h⟩ := e (3^x)
  exact ⟨N,fun n l => high_error Nat.lt_two_pow_self (Nat.le_refl n) rfl (Nat.le_of_lt (h n l))⟩

theorem small_exact (n : Nat) (p : 0<n) (u : y=1 ∨ y=2) : excess n y=0 := by
  have s : profileStart n y≤1 := by
    rcases u with rfl|rfl
    · exact ExactVisit.upper (by unfold ExactVisit;decide : ExactVisit 1 0) (Nat.zero_le n) rfl
    exact ExactVisit.upper (by unfold ExactVisit;decide : ExactVisit 1 1) p rfl
  have := least_positive n (by omega : 0<y)
  unfold excess
  omega

theorem one_cycle (t : Nat) : walk t 1=1 ∨ walk t 1=2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [show walk (t+1) 1=T (walk t 1) from orbit_succ T _ _]
    rcases ih with h|h <;> rw [h] <;> decide

theorem reached_exact (u : Reaches T x 1) : EventuallyExact x := by
  obtain ⟨t,h⟩ := u
  refine ⟨t+1,fun n l => small_exact n (by omega) ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t≤n)
  unfold walk
  rw [orbit_add,h]
  exact one_cycle d

end Collatz.Multiplier
