import CollatzAnalysis.CriticalScore

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# A bounded total for low visits

When the expected exponential factor is greater than one,
the potential drops by at least that excess times the
expected exponential weight on the surviving ballot paths.
Thus this weight has a bounded sum over **all** times.
This remains true at zero drift.
-/

def lowWeight (r : ℝ) (w : Word) := flag Ballot w - pot r w
def visits (z r : ℝ) (n : ℕ) := mass z Ballot n - value z r n

variable {z r : ℝ}

theorem low_exact (r : ℝ) (w : Word) :
    lowWeight r w = if Ballot w then exp (-r*(1+score w)) else 0 := by
  unfold lowWeight flag pot
  split <;> ring

theorem low_nonneg (r : ℝ) (w : Word) : 0≤lowWeight r w := by
  rw [low_exact]; split <;> positivity

theorem visits_mean (hz : 0<z) (r : ℝ) (n : ℕ) :
    visits z r n=(draw hz n).mean (lowWeight r) := by
  rw [visits,mass_mean hz,value_mean hz,← Law.sub]
  rfl

theorem visits_nonneg (hz : 0<z) (r : ℝ) (n : ℕ) : 0≤visits z r n := by
  rw [visits_mean hz]
  exact Law.ge _ (fun _ _ => low_nonneg ..)

theorem visits_drop (hz : 0<z) (hr : 0<r) (n : ℕ) :
    (tilt z r-1)*visits z r n≤value z r n-value z r (n+1) := by
  rw [visits]
  linarith [value_step hz hr n]

theorem visits_sum (hz : 0<z) (hr : 0<r) (t : 1<tilt z r) (n : ℕ) :
    partialSum (visits z r) n ≤ 1/(tilt z r-1) := by
  rw [le_div_iff₀ (by linarith),mul_comm,partialSum,mul_sum]
  apply (sum_le_sum (s:=range n) (fun i _ => visits_drop hz hr i)).trans
  rw [sum_range_sub',value_zero]
  linarith [value_nonneg hz hr n,exp_pos (-r)]

theorem visits_front (hz : 0<z) (hr : 0<r) (m g : ℕ) :
    mass z (front g) m≤exp r*exp r^g*visits z r m := by
  rw [mass_mean hz,visits_mean hz,← Law.lmul]
  apply Law.mono
  intro w _
  rw [flag]
  split
  · next h =>
      rw [low_exact,ite_eq_left h.1,← exp_natCast_mul,← exp_add,← exp_add,one_le_exp_iff]
      nlinarith [h.2]
  exact mul_nonneg (by positivity) (low_nonneg ..)

theorem critical_rates (hz : 0<z) (d : drift z=0) :
    ∃ r, 0<r ∧ r<log 2 ∧ shrink z r<1 ∧ 1<tilt z r := by
  have h : 1<z := by
    rw [drift_eq hz,div_eq_zero_iff] at d
    have a := d.resolve_right (by positivity)
    nlinarith [kappa_bounds.2]
  have s : shrink z 0<1 := by
    rw [shrink,exp_zero,mul_one,div_lt_iff₀ (by positivity)]
    linarith
  have t : ContinuousAt (shrink z) 0 := by unfold shrink;fun_prop
  have a : ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x := self_mem_nhdsWithin
  obtain ⟨x,b,c,g⟩ := (a.and (eventually_nhdsWithin_of_eventually_nhds
    ((gt_mem_nhds (log_pos (by norm_num : (1:ℝ)<2))).and
      (t.eventually (gt_mem_nhds s))))).exists
  exact ⟨x,b,c,g,tilt_critical hz d b⟩

end

end CollatzAnalysis.Survival
