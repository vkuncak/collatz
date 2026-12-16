import Collatz.StreamSeparation
import Collatz.PeakRecords
import Collatz.PeakTail

/-!
# Chapter overview

[Chapter 73](Chapter73.html) found a strong time bound hidden
in a question about grammars. We now ask what a bound on the
**coefficient** could tell us about the **actual all-time peak**
of a band of starts. Write $M(k,t)$ for the largest value at
time $t$ among the $k$-bit starts (`WordGrowth.M`). We want
a deadline after which the running maximum stops changing
(`WordComparison.runningMax`, `Overshoot.Final`).

We make no assumption that a first coefficient contraction
(`Overshoot.First`) at time $i$ is a real drop. The important fact is how little the result
can exceed the starting value. For a start below $2^k$, any
overshoot above $2^k$ is a small number $r$. Apply the same
coefficient test again to $r$. The low binary digits of $2^k+r$
belong to this smaller problem. The gap between powers of two
and three will only have to be at least one.
-/

/-!
# How much can we overshoot?

Let $h$ count odd inputs through time $i$. Suppose that up to
but excluding time $i$ the coefficient never contracts. The
accumulated correction in input units is at most $h/3$. Indeed
at an odd step the new contribution is $1/3$ divided by the
coefficient just before it. Every such coefficient is at least
one. At the first contraction this gives
$$
            3T^i(x)<3x+h\le 3x+i.
$$
Thus a crossing by time $L$ can overshoot a threshold above
the start by less than $L/3$. We will use this estimate twice.
-/

namespace Collatz.Overshoot

open WordGrowth Coverage

def First (x i : Nat) := 3^oddCount i x<2^i ∧ ∀ j, j<i → 2^j≤3^oddCount j x

variable {x i k L : Nat}

theorem first (h : Contracts L x) : ∃ i, i≤L ∧ First x i := by
  induction L with
  | zero =>
    obtain ⟨i,l,h⟩ := h
    simp_all [oddCount]
  | succ L ih =>
    by_cases early : Contracts L x
    · obtain ⟨i,l,p⟩ := ih early
      exact ⟨i,by omega,p⟩
    obtain ⟨i,l,p⟩ := h
    refine ⟨i,l,p,?_⟩
    intro j lt
    exact Nat.le_of_not_gt fun fail => early ⟨j,by omega,fail⟩

theorem First.pos (e : First x i) : 0<i := by
  cases i with
  | zero => simp [First,oddCount] at e
  | succ => omega

theorem correction (prior : ∀ j, j<i → 2^j≤3^oddCount j x) :
    2^i*(3*walk i x)≤3^oddCount i x*(3*x+oddCount i x) := by
  induction i with
  | zero => simp [walk,orbit,oddCount]
  | succ i ih =>
    have live := prior i (Nat.lt_succ_self _)
    have prev := ih (fun j l => prior j (by omega))
    rw [Nat.pow_succ,Nat.mul_assoc,oddCount_add,show walk (i+1) x=T (walk i x) from orbit_succ ..,
      show oddCount 1 (walk i x)=walk i x%2 from rfl]
    rcases Nat.mod_two_eq_zero_or_one (walk i x) with e|e
    · rw [e,Nat.add_zero,show 2*(3*T (walk i x))=3*walk i x by rw [T];split <;> omega]
      exact prev
    rw [e,Nat.pow_succ,show 2*(3*T (walk i x))=3*(3*walk i x+1) by rw [T];split <;> omega,
      Nat.mul_left_comm,Nat.mul_comm (3^_) 3,Nat.mul_assoc,
      Nat.mul_add (2^i),Nat.mul_one,← Nat.add_assoc,Nat.mul_add (3^_),Nat.mul_one]
    exact Nat.mul_le_mul_left 3 (Nat.add_le_add prev live)

theorem First.price (e : First x i) : 3*walk i x<3*x+i := by
  have cost := correction e.2
  have le := split_count i x
  have p := Nat.add_pos_right (3*x) e.pos
  have hi := Nat.mul_le_mul_left (3^oddCount i x) (show 3*x+oddCount i x≤3*x+i by omega)
  exact Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (Nat.le_trans cost hi) (Nat.mul_lt_mul_of_pos_right e.1 p))

end Collatz.Overshoot
