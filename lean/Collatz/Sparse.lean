import Collatz.Sparse.Density
import Collatz.Sparse.Waiting

/-!
# Nested ternary restrictions on the Collatz landing index

Read `general_theorem` as a checklist. Finite computation specifies
the sets, the record argument forces visits, and the counting argument
proves sparsity. Together they reduce the conjecture to convergence
from the adaptive set. Even a set of density zero can contain an entire
infinite sequence of exceptional points. The reduction still leaves
a pointwise problem.

`A d` lists the admissible indices in [0, 3^d) without repetitions.
`Ad d k` tests membership directly, without materializing the list.
`Adaptive` chooses d from the current index. Times in `orbit indexStep`
count landings. Times in `walk` count shortcut steps.

See `general_theorem` for the combined statement and `sparseStep` for
an executable first return. There are no hypotheses about the Collatz
conjecture or about upper bounds on cycle lengths.
-/

namespace Collatz.Sparse

theorem adaptive_iff (k : Nat) : Adaptive k ↔ k % 3^(depth k) ∈ A (depth k) :=
  (mod_mem_A (depth k) k).symm

/-- Statement of the nested and adaptive sufficient-set theorem.
The exponent 0.95 is expressed by raising both sides to the twentieth
power. Density zero is quantified by arbitrary reciprocal tolerances. -/
structure SparseTheorem : Prop where
  finite : ∀ d, (A d).Nodup ∧ ∀ k, k ∈ A d → k < 3^d
  base : A 3 = [6,9,15,18,24,26]
  nested : ∀ d e k, 3 ≤ d → d ≤ e → k ∈ A e → k % 3^d ∈ A d
  recurrent : ∀ d, 3 ≤ d → ∀ k, ¬ Reaches indexStep k 0 →
    ∀ n, ∃ i, n < i ∧ orbit indexStep i k % 3^d ∈ A d
  cycle : ∀ k p, 0 < k → 0 < p → orbit indexStep p k = k →
    ∃ i, i < p ∧ ∀ d, 3 ≤ d → orbit indexStep i k % 3^d ∈ A d
  size : ∀ d, (A d).length ^ 20 ≤ 729^20 * (3^d)^19
  fraction : ∀ m : Nat, ∃ D, ∀ d, D ≤ d → m * (A d).length < 3^d
  adaptive : ∀ k, Adaptive k ↔ k % 3^(depth k) ∈ A (depth k)
  adaptiveRecurrent : ∀ k, ¬ Reaches indexStep k 0 →
    ∀ n, ∃ i, n < i ∧ Adaptive (orbit indexStep i k)
  uniform : ∀ a n, countIn Adaptive a n ^ 20 ≤ 4374^20 * n^19
  densityZero : ∀ m : Nat, ∃ N, ∀ n, N ≤ n →
    ∀ a, m * countIn Adaptive a n < n
  sufficient : (∀ k, Adaptive k → Reaches indexStep k 0) ↔ CollatzConjecture
  waiting : ∀ x, 0 < x → ∀ d, 3 ≤ d →
    ∃ t, 0 < t ∧ t ≤ 60000000*d + 43000000000*(x.log2+2) + 1 ∧
      (walk t x = 1 ∨ (InS (walk t x) ∧ Ad d (walk t x / 27) ∧ Adaptive (walk t x / 27)))

/-- The complete theorem for the explicit reverse search in this project. -/
theorem general_theorem : SparseTheorem where
  finite d := ⟨nodup_A d, fun _ h => (mem_A.mp h).1⟩
  base := A_three
  nested _ _ _ hd he h := A_nested hd he h
  recurrent d hd _ hk := A_recurrent d hd hk
  cycle _ _ hk hp loop := A_cycle hk hp loop
  size := A_bound
  fraction := A_density_zero
  adaptive := adaptive_iff
  adaptiveRecurrent _ hk := adaptive_recurrent hk
  uniform := adaptive_bound
  densityZero := adaptive_density_zero
  sufficient := adaptive_sufficient
  waiting _ hx := joint_return hx

end Collatz.Sparse
