import Std

/-!
Each odd input $x\ge N>0$ contributes a factor $1+1/(3x)\le1+1/(3N)$ beyond
pure multiplication by $3/2$. With at most $Nk$ such inputs, the product of
corrections is at most $2^k$ (`Optimum.inflation`). Clearing denominators
expresses the estimate entirely in integer powers. We use it when comparing
paths whose values stay above a known minimum.
-/

namespace Collatz.Optimum

/-- One block costs strictly less than a factor of 3/2. -/
private theorem block {N : Nat} (pos : 0 < N) :
    2 * (3*N+1)^N < 3 * (3*N)^N := by
  have aux (i : Nat) (hi : i ≤ N) :
      (3*N-i) * (3*N+1)^i + i ≤ 3*N * (3*N)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := ih (by omega)
      have b : (3*N-(i+1)) * (3*N+1) < (3*N-i) * (3*N) := by
        rw [Nat.mul_succ, show 3*N-i = 3*N-(i+1)+1 by omega, Nat.succ_mul (3*N-(i+1)) (3*N)]
        omega
      have c := Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (by omega) :
        0 < (3*N+1)^i)
      have d := Nat.mul_le_mul_left (3*N) a
      have e := Nat.le_mul_of_pos_left i (show 0 < 3*N by omega)
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (3*N) (3*N-i),
          ← Nat.pow_succ', Nat.succ_eq_add_one] at d
      rw [Nat.pow_succ', ← Nat.mul_assoc]
      omega
  have h := aux N (by omega)
  rw [show 3*N-N = 2*N by omega, Nat.mul_comm 2 N, Nat.mul_assoc,
      show 3*N * (3*N)^N = N*(3*(3*N)^N) by ac_rfl] at h
  exact Nat.lt_of_mul_lt_mul_left (by omega :
    N * (2 * (3*N+1)^N) < N * (3 * (3*N)^N))

theorem inflation_strict {N a k : Nat} (pos : 0 < N) (le : a ≤ N*k) (hk : 0 < k) :
    2^k * (3*N+1)^a < 3^k * (3*N)^a := by
  have h := Nat.pow_lt_pow_left (block pos) (Nat.ne_of_gt hk)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.add_sub_of_le le, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc,
      ← Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ (3*N)) _)) h)

theorem inflation {N a k : Nat} (pos : 0 < N) (le : a ≤ N*k) :
    (3*N+1)^a ≤ 2^k * (3*N)^a := by
  by_cases hk : 0 < k
  · have h := inflation_strict pos le hk
    have h' := Nat.mul_le_mul_right ((3*N)^a)
      (Nat.pow_le_pow_left (show 3 ≤ 2*2 by decide) k)
    rw [Nat.mul_pow 2 2 k, Nat.mul_assoc] at h'
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_lt h) h') (Nat.pow_pos (by decide))
  · have := Nat.eq_zero_of_not_pos hk
    subst k
    simp at le
    simp [le]

end Collatz.Optimum
