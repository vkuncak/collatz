import Collatz.Adjacent
import Collatz.Index

/-!
# The common suffix of the two inverse branches

Let $4f+3=3^d w$ with $3\nmid w$, and put $P=2^d w$. To reach $27f+20$ we can
join the path at one of two values $u$, given by $u+1=27P$ or $u+1=9P$. Both
paths begin with $d$ odd inputs. They finish with $00$ or $01$ respectively.

The suffix theorem (`MinimumTail.suffix`) checks the endpoint and rules out
every earlier stop from $u$ onwards. This second check is essential. A route
passing a section point earlier could require more than one landing to reach
the target.
-/

namespace Collatz.MinimumTail

/-- The target equality fixes the final parity, even when w is divisible
by three. No valuation maximality assumption is needed. -/
theorem suffix {b d w P f u : Nat} (bit : b ≤ 1) (scale : P = 2^d*w)
    (target : 27*(4*f+3) = 3^(d+3)*w) (source : u+1 = 3^(3-b)*P) :
    walk (d+2) u = point f ∧ ∀ i, i < d+2 → ¬ Stop (walk i u) := by
  have run : u+1 = 2^d * (3^(3-b)*w) := by
    rw [source,scale,Nat.mul_left_comm]
  have res (i : Nat) (le : i ≤ d) : walk i u % 9 = 8 := by
    have split : u+1 = 2^i * (2^(d-i)*(3^(3-b)*w)) := by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le le,run]
    have step := odd_run_shift split
    have mult : 3^(3-b) = 9 * 3^(1-b) := by
      rw [show 9 = 3^2 from rfl,← Nat.pow_add,show 2+(1-b) = 3-b by omega]
    rw [mult,Nat.mul_assoc 9,Nat.mul_left_comm (2^(d-i)) 9,
        Nat.mul_left_comm (3^i) 9] at step
    omega
  have last := odd_run_shift run
  have value : walk d u + 1 = 27*(4*f+3) ∨ 3*(walk d u + 1) = 27*(4*f+3) := by
    rw [last,target,← Nat.mul_assoc,← Nat.pow_add]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact .inl rfl
    · right
      rw [← Nat.mul_assoc,← Nat.pow_succ']
  have half : walk (d+1) u = walk d u / 2 := by
    rw [show walk (d+1) u = T (walk d u) from orbit_succ T _ _,T,
        ite_eq_left (by omega)]
  constructor
  · rw [show walk (d+2) u = T (walk (d+1) u) from orbit_succ T _ _,half,T,point]
    split <;> omega
  · intro i hi
    unfold Stop InS
    by_cases le : i ≤ d
    · have := res i le
      omega
    rw [show i = d+1 by omega, half]
    have := res d (Nat.le_refl _)
    omega

end Collatz.MinimumTail
