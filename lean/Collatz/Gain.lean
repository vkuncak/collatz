import Collatz.StripOne

/-!
# Growth at an equal-balance meeting

If two arms have the same final balance, the longer one has equally
many extra odd and extra even inputs. Each extra pair contributes
$3/4$ to the multiplicative part. The preceding floor bound controls
the additive corrections, giving a limit on how large the shorter
rival can start.

## Exercise 9.1

**Statement.** One path has length 11 and balance 3. A matching rival
has length 7. Count the odd and even inputs in each. What is the ratio
of their pure multipliers, longer divided by shorter?

<details class="proof" markdown="1">
<summary>Solution</summary>

Solve $2h-t=3$. We obtain seven odd and four even inputs versus five
odd and two even inputs. The ratio is $3^2/2^4=9/16$. The additive
terms still have to be included before comparing actual endpoints.

</details>

One arm stays above a positive floor N. The additive correction on each
odd step costs at most a factor (3N+1)/(3N). The extra steps on that arm
appear in pairs, each of which can be absorbed using 3N+1 ≤ 4N.
-/

namespace Collatz.Optimum

private theorem upper {N x : Nat} (big : ∀ i, N ≤ walk i x) (t : Nat) :
    2^t * N^(oddCount t x) * walk t x ≤ (3*N+1)^(oddCount t x) * x := by
  induction t generalizing x with
  | zero => simp [walk,orbit,oddCount]
  | succ t ih =>
    have b := ih (x := T x) (fun i => big (i+1))
    have here : N ≤ x := big 0
    have step : 2 * N^(x%2) * T x ≤ (3*N+1)^(x%2) * x := by
      by_cases even : x%2 = 0
      · rw [T,ite_eq_left even,even,Nat.pow_zero,Nat.pow_zero]
        omega
      · rw [show x%2 = 1 by omega,Nat.pow_one,Nat.pow_one,
          Nat.mul_comm 2 N,Nat.mul_assoc,show 2 * T x = 3*x+1 by unfold T; split <;> omega,
          Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
        rw [Nat.mul_left_comm N 3,← Nat.mul_assoc]
        omega
    rw [oddCount,Nat.pow_succ,Nat.pow_add,Nat.pow_add]
    calc
      _ = 2*N^(x%2) * (2^t * N^(oddCount t (T x)) * walk t (T x)) := by
        rw [show walk (t+1) x = walk t (T x) from rfl]
        ac_rfl
      _ ≤ 2*N^(x%2) * ((3*N+1)^(oddCount t (T x)) * T x) := Nat.mul_le_mul_left _ b
      _ = (3*N+1)^(oddCount t (T x)) * (2*N^(x%2) * T x) := by ac_rfl
      _ ≤ (3*N+1)^(oddCount t (T x)) * ((3*N+1)^(x%2)*x) := Nat.mul_le_mul_left _ step
      _ = _ := by ac_rfl

private theorem lower (u y : Nat) :
    3^(oddCount u y) * y ≤ 2^u * walk u y := by
  induction u generalizing y with
  | zero => simp [walk,orbit,oddCount]
  | succ u ih =>
    have step : 3^(y%2) * y ≤ 2 * T y := by
      by_cases even : y%2 = 0
      · rw [T,ite_eq_left even,even,Nat.pow_zero]; omega
      · rw [T,ite_eq_right even,show y%2 = 1 by omega,Nat.pow_one]; omega
    rw [oddCount,Nat.pow_add,Nat.pow_succ',Nat.mul_comm (3^(y%2)),
        Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ step)
      (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 2 (ih (T y)))

/-- The shorter competitor's odd count suffices for the correction,
including when the two paths have distinct lengths. -/
theorem gain {N x y t u : Nat} (pos : 0 < N) (big : ∀ i, N ≤ walk i x)
    (meet : walk u y = walk t x) (bal : Record.excess u y = Record.excess t x)
    (le : u ≤ t) :
    (3*N)^(oddCount u y) * y ≤ (3*N+1)^(oddCount u y) * x := by
  unfold Record.excess at bal
  let a := oddCount u y
  obtain ⟨r,len,num⟩ : ∃ r, t = u+2*r ∧ oddCount t x = a+r :=
    ⟨oddCount t x-a,by unfold a; omega,by unfold a; omega⟩
  have b := upper big t
  rw [← meet,num,len,Nat.pow_add,Nat.pow_mul,Nat.pow_add,Nat.pow_add] at b
  have pairs := Nat.pow_le_pow_left (show 3*N+1 ≤ 2^2*N by omega) r
  rw [Nat.mul_pow] at pairs
  have factor : 0 < (2^2)^r * N^r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos pos)
  apply Nat.le_of_mul_le_mul_left _ factor
  calc
    _ = ((2^2)^r * N^r * N^a) * (3^a*y) := by rw [Nat.mul_pow]; unfold a; ac_rfl
    _ ≤ ((2^2)^r * N^r * N^a) * (2^u * walk u y) := Nat.mul_le_mul_left _ (lower u y)
    _ = (2^u * (2^2)^r) * (N^a * N^r) * walk u y := by ac_rfl
    _ ≤ ((3*N+1)^a * (3*N+1)^r) * x := b
    _ = (3*N+1)^r * ((3*N+1)^a * x) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ pairs

end Collatz.Optimum
