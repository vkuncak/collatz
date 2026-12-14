import CollatzAnalysis.DiscountTail
import CollatzAnalysis.ProfileIdentity

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# The omitted tail for powers below one

The sum normalized by the starting scale tends to a positive
constant. We determine the signed difference even on the shrinking
scale of a single late column. At and below the smaller threshold
the coefficient of this term vanishes.
-/

open Real

def allColumns (s : ℝ) := ∑' i : ℕ, Powers.factor s^i*finiteMean s i

def tailCoefficient (s : ℝ) := Powers.factor s*firstMean s/(1-Powers.factor s)

variable {s c : ℝ} {A : ℕ → ℕ}

theorem finite_nonneg (hs : 0<s) (i : ℕ) : 0≤finiteMean s i := (finite_mem hs i).1

theorem columns_summable (hs : 0<s) (l : s<1) :
    Summable (fun i : ℕ => Powers.factor s^i*finiteMean s i) :=
  discount_sum (a:=finiteMean s) (Powers.positive s) (Powers.below hs l) (finite_nonneg hs) (finite_anti hs)

theorem columns_start (hs : 0<s) (l : s<1) : 1/(1+s)≤allColumns s := by
  have z := Powers.positive s
  have d := (columns_summable hs l).le_tsum 0 fun i _ =>
    mul_nonneg (pow_nonneg z.le i) (finite_nonneg hs i)
  rw [pow_zero,one_mul,finite_start _ hs] at d
  exact d

theorem columns_positive (hs : 0<s) (l : s<1) : 0<allColumns s :=
  lt_of_lt_of_le (show (0:ℝ)<1/(1+s) by positivity) (columns_start hs l)

theorem below_bounds (hs : 0<s) (l : s<1) (n : ℕ) :
    (allColumns s-seriesSum s n)/Powers.factor s^n ∈ Set.Icc (tailCoefficient s)
      (Powers.factor s*finiteMean s (n+1)/(1-Powers.factor s)) :=
  discount_bounds (a:=finiteMean s) (Powers.positive s) (Powers.below hs l) (finite_nonneg hs)
    (finite_anti hs) (first_le_finite hs) n

theorem series_below (hs : 0<s) (l : s<1) :
    Tendsto (fun n => (allColumns s-seriesSum s n)/Powers.factor s^n)
      atTop (𝓝 (tailCoefficient s)) :=
  discount_limit (a:=finiteMean s) (Powers.positive s) (Powers.below hs l) (finite_nonneg hs)
    (finite_anti hs) (finite_tendsto hs)

theorem total_tail (hs : 0<s) (l : s<1) (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) :
    Tendsto (fun n => (allColumns s-Powers.total s (A n) n/Powers.scale s (A n))/
      Powers.factor s^n) atTop (𝓝 (tailCoefficient s)) := by
  simpa only [← sub_div,sub_sub_sub_cancel_right,sub_zero] using
    (series_below hs l).sub (table_comparison hs hc h)

theorem total_below (hs : 0<s) (l : s<1) (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) :
    Tendsto (fun n => Powers.total s (A n) n/Powers.scale s (A n))
      atTop (𝓝 (allColumns s)) := by
  have p := Powers.positive s
  have d := (total_tail hs l hc h).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one p.le (Powers.below hs l))
  simpa only [div_mul_cancel₀ _ (pow_ne_zero _ p.ne'),mul_zero,sub_zero,sub_sub_cancel]
    using d.const_sub (allColumns s)

theorem tail_positive (a : criticalPower<s) (l : s<1) : 0<tailCoefficient s :=
  div_pos (mul_pos (Powers.positive s) (first_positive a))
    (sub_pos.mpr (Powers.below (criticalPower_pos.trans a) l))

theorem tail_zero (hs : 0<s) (a : s≤criticalPower) : tailCoefficient s=0 := by
  simp only [tailCoefficient,first_zero hs a,mul_zero,zero_div]

theorem below_eventually (a : criticalPower<s) (l : s<1) (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) :
    ∀ᶠ n in atTop, Powers.total s (A n) n/Powers.scale s (A n)<allColumns s := by
  have t := total_tail (criticalPower_pos.trans a) l hc h
  filter_upwards [t.eventually (lt_mem_nhds (tail_positive a l))] with n e
  exact sub_pos.mp ((lt_div_iff₀ (pow_pos (Powers.positive s) n)).mp e |>
    fun d => by simpa using d)

end

end CollatzAnalysis.Survival
