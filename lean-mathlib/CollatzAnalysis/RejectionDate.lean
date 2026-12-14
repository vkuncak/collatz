import CollatzAnalysis.ColumnIntercept

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# Time of first rejection by the earlier cutoff

At power one give the hidden fraction v distribution function
v² on [0,1]. The probability retained after i bits is twice
the integral mean. A retained word can lose weight through a
larger earlier ratio before it ceases to win. We charge this
loss to the next date, starting at one. Infinite dates are
omitted in the first moment.
-/

open Real Mixing

def rejectAt (i : ℕ) := 2*(finiteMean 1 i-finiteMean 1 (i+1))

def lowerIntercept (n : ℕ) := Table.weight n-(n+1:ℝ)*finiteMean 1 n

theorem reject_nonneg (i : ℕ) : 0≤rejectAt i :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (finite_anti zero_lt_one (Nat.le_succ i)))

theorem reject_total (n : ℕ) :
    ∑ i ∈ range n, rejectAt i=1-2*finiteMean 1 n := by
  simp only [rejectAt,← mul_sum,sum_range_sub',finite_start _ zero_lt_one]
  ring

theorem reject_probability :
    HasSum rejectAt (1-2*firstMean 1) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg reject_nonneg _).mpr
  simp only [reject_total]
  exact ((finite_tendsto zero_lt_one).const_mul 2).const_sub 1

theorem reject_mean (n : ℕ) :
    ∑ i ∈ range n, (i+1:ℝ)*rejectAt i=2*lowerIntercept n := by
  induction n with
  | zero =>
    rw [lowerIntercept,weight_start,finite_start _ zero_lt_one]
    norm_num
  | succ n ih =>
    have e : Table.weight (n+1)=Table.weight n+finiteMean 1 (n+1) := by
      rw [weight_series,weight_series,sum_range_succ]
    rw [sum_range_succ,ih,lowerIntercept,lowerIntercept,e,Nat.cast_succ,rejectAt]
    ring

theorem last_gap_vanish :
    Tendsto (fun n : ℕ => (n+1:ℝ)*(finiteMean 1 n-firstMean 1)) atTop (𝓝 0) := by
  obtain ⟨B,r,_,p,u,g⟩ := first_gaps
  have z := ((tendsto_self_mul_const_pow_of_lt_one p.le u).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one p.le u)).const_mul B
  rw [zero_add,mul_zero] at z
  refine squeeze_zero (fun n => mul_nonneg (by positivity) (g n).1) ?_ z
  intro n
  refine (mul_le_mul_of_nonneg_left (g n).2 (show 0≤(n+1:ℝ) by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem lower_tendsto : Tendsto lowerIntercept atTop (𝓝 intercept) := by
  have t := model_intercept.sub last_gap_vanish
  rw [sub_zero] at t
  apply t.congr
  intro n
  rw [lowerIntercept,← profile_series zero_lt_one,profile_one]
  ring

theorem rejection_moment :
    HasSum (fun i : ℕ => (i+1:ℝ)*rejectAt i) (2*intercept) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => mul_nonneg
    (show (0:ℝ) ≤ i+1 by positivity) (reject_nonneg i))]
  simp only [reject_mean]
  exact lower_tendsto.const_mul _

theorem lower_increasing : Monotone lowerIntercept := by
  apply monotone_nat_of_le_succ
  intro n
  have h := reject_mean (n+1)
  rw [sum_range_succ,reject_mean] at h
  linarith [mul_nonneg (show (0:ℝ)≤n+1 by positivity) (reject_nonneg n)]

theorem lower_bound (n : ℕ) : lowerIntercept n ≤ intercept :=
  lower_increasing.ge_of_tendsto lower_tendsto n

theorem retained_area (n : ℕ) :
    2*finiteMean 1 n=(draw (odds_positive 1) n).mean (fun w => 1-(barrier w)^2) := by
  rw [finiteMean,testMean,← Law.lmul]
  apply Law.cong
  intro w _
  norm_num [clipped]
  ring

theorem reject_interval (i : ℕ) :
    rejectAt i=(draw (odds_positive 1) (i+1)).mean
      (fun w => (barrier w)^2-(barrier (w.take i))^2) := by
  rw [rejectAt,mul_sub,retained_area,retained_area,← prefix_mean _
    (Nat.le_succ i) (fun w => 1-(barrier w)^2),← Law.sub]
  apply Law.cong
  intro w _
  ring

end

end CollatzAnalysis.Survival
