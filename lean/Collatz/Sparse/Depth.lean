import Collatz.Sparse.Basic

/-!
# The depth chosen from the size of the index

We can ask each index for a number of ternary digits appropriate to its own
size. The depth (`Sparse.depth`) is $d(k)=\max(3,\lfloor\log_3 k\rfloor)$ for
$k>0$ and $d(0)=3$. Thus 80 uses depth 3 and 81 uses depth 4. A later record
might be larger, so we must compare the increase in requested depth with the
accumulated number of odd steps.
-/
namespace Collatz.Sparse

/-- Floor of the base-three logarithm, with value zero at zero. -/
def logThree (k : Nat) : Nat :=
  if k < 3 then 0 else logThree (k / 3) + 1
termination_by k
decreasing_by omega

theorem logThree_lt (k : Nat) : k < 3^(logThree k + 1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [logThree]
    split
    · omega
    · have a := ih (k/3) (by omega)
      rw [Nat.pow_succ 3 (logThree (k/3)+1)]
      omega

theorem logThree_le {k : Nat} (hk : 0 < k) : 3^(logThree k) ≤ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [logThree]
    split
    · omega
    · have a := ih (k/3) (by omega) (by omega)
      rw [Nat.pow_succ]
      omega

theorem le_logThree {k d : Nat} (h : 3^d ≤ k) : d ≤ logThree k := by
  by_cases e : logThree k+1 ≤ d
  · have lt := logThree_lt k
    have := Nat.pow_le_pow_right (show 0 < 3 by decide) e
    omega
  · omega

/-- The adaptive test uses the larger of 3 and the ternary order of magnitude. -/
def depth (k : Nat) : Nat := max 3 (logThree k)

theorem min_depth (k : Nat) : 3 ≤ depth k := Nat.le_max_left _ _

theorem depth_ge {k d : Nat} (h : 3^d ≤ k) : d ≤ depth k :=
  Nat.le_trans (le_logThree h) (Nat.le_max_right _ _)

theorem logThree_le_log2 (x : Nat) : logThree x ≤ x.log2 := by
  by_cases e : x = 0
  · subst x; rw [logThree]; simp
  have a := Nat.le_trans
    (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (logThree x)) (logThree_le (by omega : 0 < x))
  have b := Nat.lt_log2_self (n := x)
  by_cases h : x.log2 + 1 ≤ logThree x
  · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    omega
  · omega

/-- Each odd step multiplies the current value by at most two. -/
theorem walk_le_twos (x t : Nat) : walk t x ≤ 2^(oddCount t x) * x := by
  induction t generalizing x with
  | zero => simp [walk,orbit,oddCount]
  | succ t ih =>
    have h : T x ≤ 2^(x%2) * x := by
      unfold T
      split
      · rename_i e; rw [e]; omega
      · rw [show x%2=1 by omega]; omega
    rw [oddCount, Nat.pow_add, Nat.mul_comm (2^(x%2)), Nat.mul_assoc]
    exact Nat.le_trans (ih (T x)) (Nat.mul_le_mul_left _ h)

private theorem absorb (x o : Nat) (h : 3*(x.log2+1) ≤ o) : 2^o*x ≤ 3^o := by
  let q := x.log2+1
  have a : x ≤ 3^q :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_left (by decide) _)
  have b : 2^(3*q) * x ≤ 3^(3*q) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left _ a)
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have e : o = (o-3*q) + 3*q := by unfold q; omega
  rw [e, Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) b

/-- Enough history is available for the variable-depth test, with a
threshold depending only on the value at the start of the history. -/
theorem depth_covered {x t : Nat} (ho : 3*(x.log2+1) ≤ oddCount t x) :
    depth (walk t x / 27) ≤ oddCount t x := by
  have h := Nat.le_trans (walk_le_twos x t) (absorb x (oddCount t x) ho)
  apply Nat.max_le_of_le_of_le (by omega)
  by_cases zero : walk t x / 27 = 0
  · rw [zero,show logThree 0 = 0 by rw [logThree]; simp]; omega
  · have a := logThree_le (show 0 < walk t x / 27 by omega)
    by_cases b : oddCount t x < logThree (walk t x / 27)
    · have := Nat.pow_lt_pow_right (show 1 < 3 by decide) b
      omega
    · omega

/-- Threshold extraction from a finite prefix, using only the six visits. -/
theorem record_in_prefix {x n : Nat} (hn : InSix (walk n x)) :
    ∃ t, t ≤ n ∧ Record x t ∧ score x n ≤ score x t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, i ≤ n ∧ InSix (walk i x) ∧ score x n < score x i
    · obtain ⟨i,le,hit,gt⟩ := h
      have lt : i < n := by
        by_cases e : i = n
        · subst i; omega
        · omega
      obtain ⟨t,ht,r,s⟩ := ih i lt hit
      exact ⟨t,by omega,r,by omega⟩
    · exact ⟨n,Nat.le_refl _,⟨hn,fun i le hi => by
        by_cases e : score x i ≤ score x n
        · exact e
        · exact False.elim (h ⟨i,le,hi,by omega⟩)⟩,Int.le_refl _⟩

end Collatz.Sparse
