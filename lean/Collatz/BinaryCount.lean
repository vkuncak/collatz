import Collatz.Modification
import Collatz.BinaryWords
import Collatz.Sparse.Interval

/-!
# Uniform sparsity of the binary modification

## What if we change the map?

Call $x\ge2$ exceptional if its first $\lfloor\log_2 x\rfloor$
shortcut steps never go below $x$. This is the test `Change`. There
are at most $7n^{19/20}$ exceptional inputs in any interval of length
$n$. A starting point can be exceptional and still converge. The
following counting tools explain how a local parity condition gives
a bound uniform in the location of the interval.

Why is the estimate uniform in the starting position
(`Modification.change_interval`)? At a fixed binary scale $t$, exceptional
inputs above the small cases must have many odd inputs in the first $t$ steps.
This is a condition on remainders modulo $2^t$. Count the surviving
remainders, then sum the estimates over the relevant binary scales.
-/

namespace Collatz.Modification

open Collatz.Sparse

set_option exponentiation.threshold 317

private theorem step200 {x : Nat} (big : 16384 ≤ x) :
    2^200 * (T x)^200 ≤ 2^(317*(x%2)) * x^200 := by
  by_cases e : x%2 = 0
  · have step : 2*T x = x := by rw [T,ite_eq_left e]; omega
    rw [← Nat.mul_pow,step,e,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_refl _
  · have step : 16384*(2*T x) ≤ 49153*x := by rw [T,ite_eq_right e]; omega
    have p := Nat.pow_le_pow_left step 200
    rw [Nat.mul_pow, Nat.mul_pow 2, Nat.mul_pow 49153] at p
    rw [show x%2 = 1 by omega, Nat.mul_one]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 16384) (n := 200) (by decide))
    apply Nat.le_trans p
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)

private theorem segment200 {x t : Nat} (h : Change x) (big : 16384 ≤ x)
    (ht : t ≤ x.log2) :
    2^(200*t) * (walk t x)^200 ≤ 2^(317*oddCount t x) * x^200 := by
  induction t with
  | zero => simp [walk, orbit, oddCount]
  | succ t ih =>
    have le := Nat.le_trans (Nat.le_succ _) ht
    have step := step200 (Nat.le_trans big (h.walk_le le))
    have a := Nat.mul_le_mul_left (2^(200*t)) step
    have b := Nat.mul_le_mul_left (2^(317*(walk t x % 2))) (ih le)
    rw [Nat.mul_left_comm (2^(200*t)) (2^(317*(walk t x % 2)))] at a
    have e : oddCount (t+1) x = oddCount t x + walk t x % 2 := by
      rw [oddCount_add]
      simp [oddCount]
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_assoc, e, Nat.mul_add, Nat.pow_add,
        Nat.mul_comm (2^(317*oddCount t x)), Nat.mul_assoc, walk, orbit_succ]
    exact Nat.le_trans a b

/-- A changed input must pass the odd-count test at every eligible scale.
The hypothesis that all earlier prefixes stay above x controls every
additive correction, even if the very next step would descend. -/
theorem change_score {x t : Nat} (h : Change x) (big : 16384 ≤ x) (ht : t ≤ x.log2) :
    200*t ≤ 317*oddCount t x := by
  have bound := Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h.walk_le ht) 200))
    (segment200 h big ht)
  have p := Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (by omega))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp p

private theorem change_high {t a n : Nat} (ht : 14 ≤ t)
    (lo : 2^t ≤ a) (len : n ≤ 3 * 2^t) :
    countIn Change a n ^ 20 ≤ 3^20 * (2^t)^19 := by
  have h := count_period_local Change (fun x => 200*t ≤ 317*oddCount t x)
    a n (2^t) (Nat.pow_pos (by decide)) len (by
      intro k hk _ hc
      have atScale := Nat.le_trans lo hk
      have big : 16384 ≤ k := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ht) atScale
      rw [binary_odd_mod]
      exact change_score hc big ((Nat.le_log2 (by omega : k ≠ 0)).mpr atScale))
  apply Nat.le_trans (Nat.pow_le_pow_left h 20)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm t 19]
  exact Nat.mul_le_mul_left _ (binary_count t)

/-- Combine bounds with constants four and three by comparing x/4 with y/3. -/
private theorem sum_bound {x y H : Nat} (hx : x^20 ≤ 4^20 * H)
    (hy : y^20 ≤ 3^20 * H) : (x+y)^20 ≤ 7^20 * H := by
  rcases Nat.le_total (4*y) (3*x) with h | h
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4^20)
    rw [← Nat.mul_pow]
    apply Nat.le_trans (Nat.pow_le_pow_left (show 4*(x+y) ≤ 7*x by omega) 20)
    rw [Nat.mul_pow, Nat.mul_left_comm (4^20)]
    exact Nat.mul_le_mul_left _ hx
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3^20)
    rw [← Nat.mul_pow]
    apply Nat.le_trans (Nat.pow_le_pow_left (show 3*(x+y) ≤ 7*y by omega) 20)
    rw [Nat.mul_pow, Nat.mul_left_comm (3^20)]
    exact Nat.mul_le_mul_left _ hy

private theorem change_small {a n C : Nat} (hn : n ≤ C^20) :
    countIn Change a n ^ 20 ≤ C^20 * n^19 := by
  apply Nat.le_trans (Nat.pow_le_pow_left (countIn_le Change a n) 20)
  rw [show n^20 = n * n^19 from Nat.pow_succ']
  exact Nat.mul_le_mul_right _ hn

private theorem change_prefix (t : Nat) :
    countIn Change 0 (2^t) ^ 20 ≤ 4^20 * (2^t)^19 := by
  induction t with
  | zero => exact change_small (by decide)
  | succ t ih =>
    by_cases ht : 14 ≤ t
    · have block := change_high (t := t) (a := 2^t) (n := 2^t)
        ht (Nat.le_refl _) (by omega)
      have h := sum_bound ih block
      rw [show 2^(t+1) = 2^t + 2^t by rw [Nat.pow_succ]; omega,
          countIn_add, Nat.zero_add]
      apply Nat.le_trans h
      rw [show 2^t + 2^t = 2*2^t by omega, Nat.mul_pow, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    · exact change_small (Nat.le_trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ 14 by omega)) (by decide))

/-- Every interval of length n contains at most 7 n^(19/20) changes. -/
theorem change_interval (a n : Nat) : countIn Change a n ^ 20 ≤ 7^20 * n^19 := by
  by_cases hn : 16384 ≤ n
  · let t := n.log2
    have ht : 14 ≤ t := (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
    have size : 2^t ≤ n := Nat.log2_self_le (by omega)
    have len : n < 2 * 2^t := by
      have e := Nat.lt_log2_self (n := n)
      rw [Nat.pow_succ'] at e
      exact e
    let cut := 2^t - a
    have low : countIn Change a cut ^ 20 ≤ 4^20 * (2^t)^19 := by
      by_cases early : a ≤ 2^t
      · have sub : countIn Change a cut ≤ countIn Change 0 (2^t) := by
          apply countIn_mono (Nat.zero_le _) (by unfold cut; omega)
          exact fun _ _ _ hp => hp
        exact Nat.le_trans (Nat.pow_le_pow_left sub 20) (change_prefix t)
      · apply Nat.le_trans (Nat.pow_le_pow_left (countIn_le Change a cut) 20)
        rw [show cut = 0 by unfold cut; omega]
        simp
    have high := change_high (t := t) (a := a+cut) (n := n-cut) ht
      (by unfold cut; omega) (by omega)
    have sum := sum_bound low high
    rw [← countIn_add, Nat.add_sub_of_le (by unfold cut; omega)] at sum
    exact Nat.le_trans sum (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 19))
  · exact change_small (Nat.le_trans (show n ≤ 16384 by omega) (by decide))

/-- A single length threshold works for every starting position. -/
theorem change_density (a n m : Nat) (hn : (7*m)^20 < n) :
    m * countIn Change a n < n := by
  rw [Nat.mul_comm] at hn
  exact density_bound (change_interval a n) hn

end Collatz.Modification
