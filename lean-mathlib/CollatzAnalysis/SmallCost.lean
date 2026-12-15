import CollatzAnalysis.ScoreLog
import Collatz.ResidueNative
import Collatz.ResidueDrop

/-!
# The checked interval and a quantitative first drop

Below $2^{20}$ use the upward-rounded bill. From there
through $2^{32}$, successive strict drops use the potential
$223500/x$. The constant is $500$ times the deadline $447$.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz ResidueBound

theorem tick_bound {x : ℕ} (p : 0 < x) :
    1048576 * odd x ≤ ticks x := by
  by_cases a : x%2=0
  · simp [ticks,odd,a]
  have h : 1048576 ≤ (1+1048575/x)*x := by
    have d := Nat.mod_add_div 1048575 x
    have m := Nat.mod_lt 1048575 p
    rw [add_mul,one_mul,mul_comm (1048575/x)]
    omega
  have v : (1048576:ℝ) ≤ (ticks x:ℝ) * x := by
    exact_mod_cast (show 1048576 ≤ ticks x*x by rwa [ticks,ite_eq_right a])
  rw [odd,ite_eq_left (by omega),weight]
  have px : (0:ℝ)<x := by exact_mod_cast p
  field_simp
  linarith only [v]

theorem cost_ticks {x : ℕ} (p : 0 < x) (t : ℕ) :
    1048576 * path odd t x ≤ bill t x := by
  induction t generalizing x with
  | zero => simp [path,bill]
  | succ t ih =>
    rw [bill,Nat.cast_add,path_head,mul_add]
    exact add_le_add (tick_bound p) (ih (T_pos p))

theorem small {x t : ℕ} (p : 0 < x) (lo : x ≤ 2^20) (a : Before t x) :
    path odd t x < 69/100 := by
  have v : (bill t x:ℝ) ≤ 723388 := by exact_mod_cast (cost20 p lo a).2
  linarith only [v,cost_ticks p t]

theorem charge_drop {x j t : ℕ} (a : First x j) (h : j ≤ 447) (l : t ≤ j) :
    path odd t x ≤ 447*weight x := by
  open Finset in
    calc
      _ ≤ ∑ _i ∈ range t, weight x := by
        apply sum_le_sum
        intro i v
        have hi := a.2 i (by have := mem_range.mp v;omega)
        have p : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le _) a.1
        exact (odd_le _).trans (one_div_le_one_div_of_le (by exact_mod_cast p) (by exact_mod_cast hi))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_range]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show t ≤ 447 by omega)) (nonneg _)

theorem credit {x y : ℕ} (q : 0 < y) (shrunk : 500*y ≤ 499*x) :
    447*weight x + 223500*weight x ≤ 223500*weight y := by
  have p : (0:ℝ) < x := by exact_mod_cast (show 0<x by omega)
  have s : (0:ℝ) < y := by exact_mod_cast q
  have v : (500:ℝ)*y ≤ 499*x := by exact_mod_cast shrunk
  unfold weight
  field_simp
  linarith only [s,v]

end CollatzAnalysis.ScoreBound
