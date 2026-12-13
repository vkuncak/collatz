import Collatz.Lift
import Collatz.Adjacent

/-!
# Certifying smaller sources with different clocks

Suppose $x$ and a smaller $p$ meet at times $k$ and $t$. To handle the
whole progression $x+2^k m$, adjust the progression through $p$ until
the two endpoint strides agree. The counts of odd inputs tell us how
many factors of three to supply. `merge22687` proves that the 22-step
image of every $22687+2^{22}m$ has a smaller positive source just 14
steps away. The different clocks are essential to this certificate.

A merger at one pair of base points gives a whole binary progression
when the comparison path needs no more factors of 3, and the source
step on its side is no larger. The source ordering is on all positives.
-/

namespace Collatz.Prefix

theorem lift_meeting {x p k t d : Nat} (hp : 0 < p) (lt : p < x)
    (meet : walk k x = walk t p)
    (odds : oddCount k x = oddCount t p + d)
    (step : 2^t * 3^d ≤ 2^k) (m : Nat) :
    let z := p + 2^t * (3^d*m)
    0 < z ∧ z < x + 2^k*m ∧ walk k (x + 2^k*m) = walk t z := by
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · rw [← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right m step)
  · rw [(walk_lift k x m).1, (walk_lift t p (3^d*m)).1, meet, odds,
        Nat.pow_add, Nat.mul_assoc]

/-- This bit is live in the published h2esieve-24 mask. A check at
time 22 closes all four of its 24-bit lifts. -/
theorem merge22687 (m : Nat) :
    ∃ z, 0 < z ∧ z < 22687 + 2^22*m ∧
      walk 22 (22687 + 2^22*m) = walk 14 z := by
  exact ⟨_, lift_meeting (x:=22687) (p:=21535) (k:=22) (t:=14) (d:=5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) m⟩

theorem reaches22687 (m : Nat)
    (ih : ∀ z, 0 < z → z < 22687 + 2^22*m → Reaches T z 1) :
    Reaches T (22687 + 2^22*m) 1 := by
  obtain ⟨z, pos, small, eq⟩ := merge22687 m
  exact reaches_one_of_merger eq (ih z pos small)

end Collatz.Prefix
