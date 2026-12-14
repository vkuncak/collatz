import CollatzAnalysis.HeightProducts

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# The squared differences between consecutive entries

Shifting the interval by one drops T^n(0)=0 and inserts
T^n(2^n)=1. This gives a finite identity with a single
boundary term. It survives normalization by the sum of
squares and yields a limit separated from zero.
-/

def changes (n : ℕ) : ℝ :=
  ∑ x ∈ range (2^n), ((Collatz.walk n (x+1):ℝ)-Collatz.walk n x)^2

theorem edge_rows (n : ℕ) : Collatz.walk n 0 = 0 ∧ Collatz.walk n (2^n) = 1 := by
  induction n with
  | zero => simp [Collatz.walk,orbit]
  | succ n ih =>
    simp only [Collatz.walk,orbit,pow_succ]
    rw [show T 0=0 by decide,show T (2^n*2)=2^n by rw [T]; split <;> omega]
    exact ih

theorem changes_exact (n : ℕ) :
    changes n = 2 * (unscaled 0 n:ℝ) + 1 - 2 * (unscaled 1 n:ℝ) := by
  let f := fun x => (Collatz.walk n x:ℝ)^2
  have g := sum_range_succ' f (2^n)
  rw [sum_range_succ,show f 0=0 by simp [f,(edge_rows n).1],
    show f (2^n)=1 by simp [f,(edge_rows n).2],add_zero] at g
  have eq : (unscaled 0 n:ℝ) = ∑ x ∈ range (2^n), f x := by
    simp only [unscaled,Nat.cast_sum,add_zero,Nat.cast_mul,f,sq]
  have v (x : ℕ) : ((Collatz.walk n (x+1):ℝ)-Collatz.walk n x)^2 =
      f (x+1)+f x-2*((Collatz.walk n x:ℝ)*Collatz.walk n (x+1)) := by
    unfold f
    ring
  rw [changes,eq]
  simp only [v,sum_sub_distrib,sum_add_distrib,← mul_sum,← g]
  rw [unscaled,Nat.cast_sum]
  simp only [Nat.cast_mul]
  ring

theorem changes_limit :
    Tendsto (fun n => changes n / (unscaled 0 n:ℝ))
      atTop (𝓝 (2*(1-rho 1))) := by
  have e := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<10)).const_div_atTop 1
  have v := (((one_column.const_mul 2).add e).sub
    ((cross_limit 1).const_mul 2)).div one_column (by norm_num)
  rw [show (2*((1:ℝ)/3)+0-2*(rho 1*(1/3)))/(1/3) = 2*(1-rho 1) by ring] at v
  apply v.congr
  intro n
  rw [Pi.div_apply,cross_exact,cross_exact,changes_exact,← mul_div_assoc,← add_div,
    ← mul_div_assoc,← sub_div,div_div_div_cancel_right₀ (by positivity)]

theorem changes_bounds : 218/125 ≤ 2*(1-rho 1) ∧ 2*(1-rho 1) ≤ 991/500 := by
  obtain ⟨a,b⟩ := adjacent_bounds
  constructor <;> linarith

end

end CollatzAnalysis.Pairs
