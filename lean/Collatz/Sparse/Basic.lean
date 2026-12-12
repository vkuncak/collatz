import Collatz.Six

/-! # A score for shortcut segments and record visits to the six classes -/
namespace Collatz.Sparse

def score (x t : Nat) : Int := 317 * (oddCount t x : Int) - 200 * (t : Int)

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
