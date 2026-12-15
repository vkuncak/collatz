import CollatzAnalysis.VisitorSize
import CollatzAnalysis.BackwardSum
import Collatz.FallDuration

/-!
# Summing over all odd depths

For each value $e$ of the fall count, bound the number of
possible depths by `lastDepth e`. At each depth bound the
weighted mass by `depthPrice e`. The product is summable
because $(5/3)(9/16)<1$. The same estimate works if we
multiply the mass by its depth and then pass to the limit.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

def lastDepth (e : ℕ) := (5^e*(3*(e+7)))/3^e+1

noncomputable def depthPrice (e : ℕ) : ℝ :=
  2^343 * (e:ℝ) * (9/16:ℝ)^e

theorem zero_after_last {e h : ℕ} (a : lastDepth e ≤ h) : exceptionalWeight h e = 0 := by
  have r : exceptions h e = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x z
    have v := (mem_exceptions.mp z).short power_below
    rw [mul_comm] at v
    have := (Nat.le_div_iff_mul_le (by positivity : 0<3^e)).mpr v
    unfold lastDepth at a
    omega
  simp [exceptionalWeight,r]

theorem lastDepth_bound (e : ℕ) :
    (lastDepth e:ℝ) ≤ (5/3:ℝ)^e * (3*((e:ℝ)+7)+1) := by
  have t : ((5^e*(3*(e+7))/3^e:ℕ):ℝ)*(3:ℝ)^e ≤ 5^e*(3*((e:ℝ)+7)) := by
    exact_mod_cast Nat.div_mul_le_self (5^e*(3*(e+7))) (3^e)
  have l := (le_div_iff₀ (by positivity : (0:ℝ)<3^e)).mpr t
  rw [mul_div_right_comm,← div_pow] at l
  unfold lastDepth
  rw [Nat.cast_add,Nat.cast_one,mul_add _ _ 1,mul_one]
  exact add_le_add l (one_le_pow₀ (by norm_num))

set_option exponentiation.threshold 350 in
theorem depth_total : Summable (fun e : ℕ => (lastDepth e:ℝ) * depthPrice e) := by
  have l : ‖(15/16:ℝ)‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (by norm_num)];norm_num
  have t := ((summable_pow_mul_geometric_of_norm_lt_one 2 l).mul_left (3:ℝ)).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 l).mul_left (22:ℝ))
  apply Summable.of_nonneg_of_le (fun e => by unfold depthPrice;positivity) _
    (t.mul_left (2^343:ℝ))
  intro e
  apply (mul_le_mul_of_nonneg_right (lastDepth_bound e)
    (show 0≤depthPrice e by unfold depthPrice; positivity)).trans
  simp only [depthPrice,← show ((5/3:ℝ)*(9/16))=15/16 by norm_num, mul_pow]
  exact le_of_eq (by ring)

/-!
## A triangular sum with one deadline for each column

Take a nonnegative array $a(h,e)$ whose $e$th column is
bounded by $b(e)$ and vanishes from row $R(e)$ on.
If the sums of the rectangle areas $R(e)b(e)$ converge,
then the triangular row sums are summable. Multiplying
a row sum by its index still gives a null sequence.
The second conclusion uses convergence in each column
and does not follow from summability alone.
-/

theorem column_deadlines {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {R : ℕ → ℕ}
    (lb : ∀ e, 0≤b e) (lo : ∀ h e, 0≤a h e) (up : ∀ h e, a h e≤b e)
    (stop : ∀ h e, R e≤h → a h e=0)
    (price : Summable fun e => (R e:ℝ)*b e) :
    Summable (fun h => ∑ e ∈ range h, a h e) ∧
    Tendsto (fun h : ℕ => (h:ℝ)*(∑ e ∈ range h, a h e)) atTop (𝓝 0) := by
  constructor
  · refine summable_of_sum_range_le (c:=∑' e, (R e:ℝ)*b e)
      (fun h => sum_nonneg fun e _ => lo h e) ?_
    intro n
    calc
      _ ≤ ∑ h ∈ range n, ∑ e ∈ range n, a h e :=
        sum_le_sum fun h t => sum_le_sum_of_subset_of_nonneg
          (range_mono (mem_range.mp t).le) (fun e _ _ => lo h e)
      _ = ∑ e ∈ range n, ∑ h ∈ range n, a h e := sum_comm
      _ ≤ ∑ e ∈ range n, (R e:ℝ)*b e := by
        apply sum_le_sum
        intro e _
        calc
          _ ≤ ∑ h ∈ range n, if h<R e then b e else 0 := by
            apply sum_le_sum
            intro h _
            split
            · exact up h e
            · exact (stop h e (by omega)).le
          _ = ∑ h ∈ (range n).filter (·<R e), b e := (sum_filter ..).symm
          _ ≤ ∑ _ ∈ range (R e), b e := sum_le_sum_of_subset_of_nonneg
              (fun h t => mem_range.mpr (mem_filter.mp t).2) (fun _ _ _ => lb e)
          _ = _ := by simp
      _ ≤ _ := price.sum_le_tsum _ (fun e _ => mul_nonneg (Nat.cast_nonneg _) (lb e))
  let u := fun h e : ℕ => if e<h then (h:ℝ)*a h e else 0
  have z : Tendsto (fun h => ∑' e, u h e) atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence price
    · intro e
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (R e)] with h j
      simp [u,stop h e j]
    filter_upwards with h e
    rw [Real.norm_eq_abs]
    by_cases t : h<R e
    · unfold u
      split
      · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (lo h e))]
        exact mul_le_mul (by exact_mod_cast t.le) (up _ _) (lo _ _) (Nat.cast_nonneg _)
      · simpa using mul_nonneg (Nat.cast_nonneg (α:=ℝ) (R e)) (lb e)
    simpa [u,stop h e (by omega)] using mul_nonneg (Nat.cast_nonneg (α:=ℝ) (R e)) (lb e)
  rw [tsum_zero] at z
  apply z.congr'
  filter_upwards with h
  rw [tsum_eq_sum (s:=range h) (fun e t => by simp [u,show ¬e<h from mt mem_range.mpr t]),mul_sum]
  exact sum_congr rfl fun e t => ite_eq_left (mem_range.mp t)

/-!
## Even allowing both target parities

The argument bounds all the possible failures, including
even endpoints. Requiring an odd endpoint then gives the
result for the odd map. The only logarithm estimate used
in the unconditional proof is the one proved in the project.
-/

theorem exception_series :
    Summable (fun h : ℕ => 2^h * exceptionalMass h) ∧
    Tendsto (fun h : ℕ => (h:ℝ)*(2^h * exceptionalMass h)) atTop (𝓝 0) := by
  have t := column_deadlines (a:=fun h e => 2^h * exceptionalWeight h e)
    (fun e => show 0≤depthPrice e by unfold depthPrice; positivity)
    (fun h e => by unfold exceptionalWeight; positivity)
    weighted_visitors (fun h e j => by rw [zero_after_last j,mul_zero]) depth_total
  simpa only [exceptionalMass,Finset.mul_sum] using t

theorem odd_series_total :
    Summable (fun h : ℕ => 2^h * oddMass h) ∧
    Tendsto (fun h : ℕ => (h:ℝ)*(2^h * oddMass h)) atTop (𝓝 0) := by
  have f (h : ℕ) := mul_nonneg (show 0≤(2:ℝ)^h by positivity) (odd_mass_le h).1
  have g (h : ℕ) := mul_le_mul_of_nonneg_left (odd_mass_le h).2 (show 0≤(2:ℝ)^h by positivity)
  exact ⟨Summable.of_nonneg_of_le f g exception_series.1,
    squeeze_zero (fun h => mul_nonneg (Nat.cast_nonneg _) (f h))
      (fun h => mul_le_mul_of_nonneg_left (g h) (Nat.cast_nonneg _)) exception_series.2⟩

end CollatzAnalysis.Survival
