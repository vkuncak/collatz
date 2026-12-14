import CollatzAnalysis.CalibratedSlope

namespace CollatzAnalysis.Survival

open Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Visits

/-!
# The constant term at power one

If a sequence approaches its limit from above with a geometric
error bound, the sum through n differs from (n+1) copies of its
limit by a convergent nonnegative correction. The proof also gives
a geometric remainder for the model. The actual table has an
additional error coming from source mixing.
-/

def remainderSum (a : ℕ → ℝ) (L : ℝ) := ∑' i, (a i-L)

variable {a : ℕ → ℝ} {r B L : ℝ}

theorem geometric_gaps (p : 0≤r) (u : r<1)
    (g : ∀ i : ℕ, a i-L ∈ Set.Icc (0:ℝ) (B*r^i)) :
    Summable (fun i => a i-L) :=
  Summable.of_nonneg_of_le (fun i => (g i).1) (fun i => (g i).2)
    ((summable_geometric_of_lt_one p u).mul_left B)

theorem gap_remainder (p : 0≤r) (u : r<1)
    (g : ∀ i : ℕ, a i-L ∈ Set.Icc (0:ℝ) (B*r^i)) (k : ℕ) :
    remainderSum a L-((∑ i ∈ range k, a i)-k*L) ∈
      Set.Icc (0:ℝ) (B*r^k/(1-r)) := by
  have s := geometric_gaps p u g
  have f := s.sum_add_tsum_nat_add k
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at f
  rw [remainderSum,← f,add_sub_cancel_left]
  refine ⟨tsum_nonneg fun i => (g (i+k)).1,?_⟩
  have b := (hasSum_geometric_of_lt_one p u).mul_left (B*r^k)
  rw [div_eq_mul_inv,← b.tsum_eq]
  apply Summable.tsum_le_tsum _ ((summable_nat_add_iff k).mpr s) b.summable
  intro i
  simpa only [pow_add,mul_assoc,mul_comm (r^i)] using (g (i+k)).2

theorem gap_limit (s : Summable fun i => a i-L) :
    Tendsto (fun k : ℕ => (∑ i ∈ range k, a i)-k*L) atTop (𝓝 (remainderSum a L)) := by
  simpa only [remainderSum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] using
    s.hasSum.tendsto_sum_nat

def intercept := remainderSum (finiteMean 1) (firstMean 1)

theorem first_gaps : ∃ B r : ℝ, 0<B ∧ 0<r ∧ r<1 ∧
    ∀ i : ℕ, finiteMean 1 i-firstMean 1 ∈ Set.Icc (0:ℝ) (B*r^i) := by
  obtain ⟨C,r,p,q,l,h⟩ := first_rate criticalPower_lt_one
  refine ⟨C*r,r,mul_pos p q,q,l,fun i =>
    ⟨sub_nonneg.mpr (first_le_finite zero_lt_one i),?_⟩⟩
  refine (le_abs_self _).trans ((h i).trans ?_)
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem gap_series : Summable fun i => finiteMean 1 i-firstMean 1 := by
  obtain ⟨B,r,_,p,q,g⟩ := first_gaps
  exact geometric_gaps p.le q g

theorem intercept_lower : (7:ℝ)/24 ≤ intercept := by
  have t := gap_series.le_tsum 0 fun i _ => sub_nonneg.mpr (first_le_finite zero_lt_one i)
  rw [finite_start _ zero_lt_one] at t
  have b := first_le_finite (s:=1) zero_lt_one 1
  rw [finite_one_one] at b
  unfold intercept remainderSum
  linarith

theorem model_intercept :
    Tendsto (fun n : ℕ => seriesSum 1 n-(n+1:ℝ)*firstMean 1) atTop (𝓝 intercept) := by
  have h := (gap_limit gap_series).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,seriesSum,factor_one,one_pow,one_mul,Nat.cast_add,
    Nat.cast_one,intercept] using h

theorem intercept_rate : ∃ C r : ℝ, 0<C ∧ 0<r ∧ r<1 ∧ ∀ n : ℕ,
    intercept-(weight n-(n+1:ℝ)*firstMean 1) ∈ Set.Icc (0:ℝ) (C*r^(n+1)) := by
  obtain ⟨B,r,p,q,l,g⟩ := first_gaps
  refine ⟨B/(1-r),r,div_pos p (sub_pos.mpr l),q,l,fun n => ?_⟩
  rw [weight_series,div_mul_eq_mul_div]
  simpa only [Nat.cast_add,Nat.cast_one,intercept] using gap_remainder q.le l g (n+1)

variable {c : ℝ} {A : ℕ → ℕ}

theorem total_intercept (hc : 0<c) (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) :
    Tendsto (fun n : ℕ => (heightSum (A n) n:ℝ)/(A n:ℝ)^2-(n+1:ℝ)*firstMean 1)
      atTop (𝓝 intercept) := by
  have e := (table_comparison zero_lt_one hc h).add model_intercept
  simp only [factor_one,one_pow,div_one,sub_add_sub_cancel,zero_add] at e
  simpa only [Powers.total,Powers.mass,Powers.scale,heightSum,Nat.cast_sum,
    Real.rpow_one,pow_two] using e

theorem difference_limit {D : ℕ → ℕ} {d : ℝ}
    (hc : 0<c) (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n)
    (hd : 0<d) (k : ∀ᶠ n in atTop, d≤spanPeriods (D n) n) :
    Tendsto (fun n : ℕ => (heightSum (A n) n:ℝ)/(A n:ℝ)^2-
      (heightSum (D n) n:ℝ)/(D n:ℝ)^2) atTop (𝓝 0) := by
  simpa only [sub_sub_sub_cancel_right,sub_self] using
    (total_intercept hc h).sub (total_intercept hd k)

end

end CollatzAnalysis.Survival
