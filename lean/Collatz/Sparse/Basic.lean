import Collatz.Six

/-!
# A score for shortcut segments and record visits to the six classes

## From a finite table to all depths

Why should a visit have a special past? On a segment of $t$ shortcut steps
with $h$ odd inputs, set $s=317h-200t$ (`Sparse.score`). An odd input adds 117
and an even one subtracts 200. Dividing by 200 gives an approximation to the
base-two logarithm of the multiplier $3^h/2^t$.

A **record** (`Sparse.Record`) is a visit to the six classes whose score from
the start is at least as high as at every earlier such visit. Ties count. The
difference of two scores is the score of the intervening segment. Hence every
segment from an earlier visit to a record has nonnegative score. This
restriction on the past is what the backwards search will test.
-/
namespace Collatz.Sparse

/-- Add 117 at each odd input and subtract 200 at each even one to approximate
logarithmic growth. -/
def score (x t : Nat) : Int := 317 * (oddCount t x : Int) - 200 * (t : Int)

/-- Time $t$ is a visit to the six classes with score at least as high as every
earlier such visit. Ties count. -/
def Record (x t : Nat) : Prop :=
  InSix (walk t x) ∧ ∀ i, i ≤ t → InSix (walk i x) → score x i ≤ score x t

theorem score_add (x s t : Nat) : score x (s+t) = score x s + score (walk s x) t := by
  unfold score
  rw [oddCount_add]
  omega

theorem score_succ (x t : Nat) :
    score x (t+1) = score x t + (317 * ((walk t x % 2 : Nat) : Int) - 200) := by
  rw [score_add]
  simp [score,oddCount]

end Collatz.Sparse
