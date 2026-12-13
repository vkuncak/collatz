import Collatz.LandingBalance

/-!
# Shifted growth between landings

The shifted coordinate $x+1$ is exact on odd steps. On even steps
$2(T(x)+1)=x+2$. A lower bound $M>0$ on the shifted inputs therefore
bounds the extra factor per even step by $(M+1)/M$. The proof of
`shifted_cost` clears denominators so it also works directly with
natural numbers.

For the shifted state x+1, an odd step has exact ratio 3/2.
Only even steps need an allowance for the additive term.
-/

namespace Collatz.LandingBalance

private theorem one_step {x M : Nat} (lo : M ≤ x+1) :
    2 * M^(1-x%2) * (T x + 1) ≤ 3^(x%2) * (M+1)^(1-x%2) * (x+1) := by
  by_cases even : x%2 = 0
  · have e : 2*(T x+1) = (x+1)+1 := by rw [T,ite_eq_left even]; omega
    rw [even,Nat.sub_zero,Nat.pow_one,Nat.pow_zero,Nat.pow_one,Nat.one_mul,
        Nat.mul_comm 2 M,Nat.mul_assoc,e,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega
  · rw [show x%2 = 1 by omega,Nat.sub_self,Nat.pow_zero,Nat.pow_one,Nat.pow_zero,
        Nat.mul_one,Nat.mul_one,T,ite_eq_right even]
    omega

private theorem count_bound (t x : Nat) : oddCount t x ≤ t := by
  induction t generalizing x with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [oddCount]
    have := ih (T x)
    omega

theorem shifted_cost {x t M : Nat} (floor : ∀ i, i < t → M ≤ walk i x + 1) :
    let h := oddCount t x
    let e := t-h
    2^t * M^e * (walk t x + 1) ≤ 3^h * (M+1)^e * (x+1) := by
  dsimp only
  induction t generalizing x with
  | zero => simp [oddCount,walk,orbit]
  | succ t ih =>
    have step := one_step (x := x) (M := M) (floor 0 (Nat.succ_pos _))
    have tail := ih (x := T x) (fun i hi => floor (i+1) (Nat.succ_lt_succ hi))
    let h := oddCount t (T x)
    let e := t-h
    have split : t+1-(x%2+h) = 1-x%2+e := by
      have := count_bound t (T x)
      unfold e h
      omega
    rw [oddCount,split,Nat.pow_succ',Nat.pow_add,Nat.pow_add,Nat.pow_add,
        show walk (t+1) x = walk t (T x) from rfl]
    calc
      _ = 2 * M^(1-x%2) * (2^t * M^e * (walk t (T x)+1)) := by ac_rfl
      _ ≤ 2 * M^(1-x%2) * (3^h * (M+1)^e * (T x+1)) := Nat.mul_le_mul_left _ tail
      _ = 3^h * (M+1)^e * (2 * M^(1-x%2) * (T x+1)) := by ac_rfl
      _ ≤ 3^h * (M+1)^e * (3^(x%2) * (M+1)^(1-x%2) * (x+1)) :=
        Nat.mul_le_mul_left _ step
      _ = _ := by unfold h; ac_rfl

private theorem even_before {x t : Nat} (start : x%3 = 2) (pos : 0 < t)
    (hit : InS (walk t x)) : oddCount t x < t := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    rw [oddCount]
    by_cases even : x%2 = 0
    · have := count_bound t (T x)
      omega
    have res : T x % 9 = 8 := by rw [T,ite_eq_right even]; omega
    have positive : 0 < t := by
      apply Nat.pos_of_ne_zero
      intro z
      subst t
      change T x % 27 = 20 at hit
      omega
    have := ih (x := T x) (by omega) positive hit
    omega

/-- A positive return to the section must include a halving. -/
theorem has_even {x : Nat} (start : InS x) (hit : InS (landing x)) :
    oddCount (gap x) x < gap x :=
  even_before (by unfold InS at start; omega) (Nat.succ_pos _) hit

end Collatz.LandingBalance
