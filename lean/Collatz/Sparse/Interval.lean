import Collatz.Sparse.Counting
import Collatz.Sparse.Depth

/-!
# From periodic covers to a uniform bound on arbitrary intervals

A set may use a different depth at each index. Suppose that, for every
$d\ge3$, members at least $3^d$ must fall in at most $729(3^d)^{19/20}$
residue classes modulo $3^d$. Then in any interval $[a,a+n)$ the number of
members is at most $4374 n^{19/20}$ (`Sparse.interval_bound`).

Choose a power of three comparable to the **length** $n$. Count full and
partial periods on the part above the threshold. Handle the smaller indices by
induction on the ternary scale. After division by $n>0$ the bound is
$4374 n^{-1/20}$, which tends to zero uniformly in $a$.
-/

namespace Collatz.Sparse

private theorem pair_bound {x y H : Nat} (hx : x^20 ≤ H) (hy : y^20 ≤ H) :
    (x+y)^20 ≤ 2^20 * H := by
  rcases Nat.le_total x y with h | h
  · apply Nat.le_trans (Nat.pow_le_pow_left (show x+y ≤ 2*y by omega) _)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ hy
  · apply Nat.le_trans (Nat.pow_le_pow_left (show x+y ≤ 2*x by omega) _)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ hx

private theorem small_interval (P : Nat → Prop) [DecidablePred P]
    {a n C : Nat} (h : n ≤ C^20) :
    countIn P a n ^ 20 ≤ C^20 * n^19 := by
  apply Nat.le_trans (Nat.pow_le_pow_left (countIn_le P a n) 20)
  rw [show n^20 = n * n^19 from Nat.pow_succ']
  exact Nat.mul_le_mul_right _ h

section
variable (P : Nat → Prop) [DecidablePred P]
    (A : Nat → Nat → Prop) [∀ d, DecidablePred (A d)]
    (ha : ∀ d k, 3 ≤ d → 3^d ≤ k → P k → A d (k % 3^d))
    (hb : ∀ d, 3 ≤ d → countIn (A d) 0 (3^d) ^ 20 ≤ 729^20 * (3^d)^19)

include ha hb

/-- An interval with length at most three periods above the depth threshold. -/
private theorem high_interval {d a n : Nat} (hd : 3 ≤ d) (lo : 3^d ≤ a)
    (len : n ≤ 3 * 3^d) :
    countIn P a n ^ 20 ≤ 2187^20 * (3^d)^19 := by
  have h := count_period_local P (A d) a n (3^d) (Nat.pow_pos (by decide)) len
    (fun k hk _ => ha d k hd (Nat.le_trans lo hk))
  apply Nat.le_trans (Nat.pow_le_pow_left h 20)
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (hb d hd))
  rw [← Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.le_refl _

/-- Both the earlier prefix and the new block satisfy the bound for the
previous scale. Doubling this estimate costs less than the scale increase. -/
private theorem prefix_bound (d : Nat) :
    countIn P 0 (3^d) ^ 20 ≤ 2187^20 * (3^d)^19 := by
  induction d with
  | zero => exact small_interval P (by decide)
  | succ d ih =>
    by_cases hd : 3 ≤ d
    · have h := high_interval P A ha hb (d := d) (a := 3^d) (n := 2*3^d)
        hd (Nat.le_refl _) (by omega)
      have sum := pair_bound ih h
      rw [show 3^(d+1) = 3^d + 2*3^d by rw [Nat.pow_succ]; omega, countIn_add, Nat.zero_add]
      apply Nat.le_trans sum
      rw [show 3^d + 2*3^d = 3*3^d by omega, Nat.mul_pow, Nat.mul_left_comm (2^20)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
    · exact small_interval P (Nat.le_trans
        (Nat.pow_le_pow_right (by decide : 0 < 3) (show d+1 ≤ 3 by omega)) (by decide))

/-- The count is at most 4374 times n^(19/20), independently of the
location of the interval. The statement includes the empty interval. -/
theorem interval_bound (a n : Nat) :
    countIn P a n ^ 20 ≤ 4374^20 * n^19 := by
  by_cases hn : 27 ≤ n
  · let d := logThree n
    have hd : 3 ≤ d := le_logThree hn
    have size : 3^d ≤ n := logThree_le (by omega)
    have len : n < 3 * 3^d := by
      have h := logThree_lt n
      rw [Nat.pow_succ'] at h
      exact h
    let cut := 3^d - a
    have low : countIn P a cut ^ 20 ≤ 2187^20 * (3^d)^19 := by
      by_cases early : a ≤ 3^d
      · have sub : countIn P a cut ≤ countIn P 0 (3^d) := by
          apply countIn_mono (Nat.zero_le _) (by unfold cut; omega)
          exact fun _ _ _ hp => hp
        exact Nat.le_trans (Nat.pow_le_pow_left sub 20) (prefix_bound P A ha hb d)
      · apply Nat.le_trans (Nat.pow_le_pow_left (countIn_le P a cut) 20)
        rw [show cut = 0 by unfold cut; omega]
        simp
    have hi := high_interval P A ha hb (d:=d) (a:=a+cut) (n:=n-cut) hd
      (by unfold cut; omega) (by omega)
    have sum := pair_bound low hi
    rw [← countIn_add, Nat.add_sub_of_le (by unfold cut; omega),
        ← Nat.mul_assoc, ← Nat.mul_pow] at sum
    exact Nat.le_trans sum (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 19))
  · exact small_interval P (Nat.le_trans (show n ≤ 27 by omega) (by decide))

end

/-- Turn a twentieth-power cardinality estimate into a quantitative
density-zero assertion with any prescribed reciprocal threshold. -/
theorem density_bound {c n C m : Nat} (h : c^20 ≤ C^20*n^19) (hn : (m*C)^20 < n) :
    m*c < n := by
  have strict : (m*c)^20 < n^20 := by
    rw [Nat.mul_pow, show n^20 = n * n^19 from Nat.pow_succ']
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
    rw [← Nat.mul_assoc, ← Nat.mul_pow]
    exact Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by omega))
  by_cases le : n ≤ m*c
  · exact False.elim ((Nat.not_le_of_gt strict) (Nat.pow_le_pow_left le 20))
  · exact Nat.lt_of_not_le le

end Collatz.Sparse
