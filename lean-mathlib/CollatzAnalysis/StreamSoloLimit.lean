import CollatzAnalysis.StreamSoloStride

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology Real
open scoped Classical
noncomputable section
open Obdd

/-!
# A sublinear number of extra steps

Here $r(n)=o(n)$ is expressed with integer comparisons.
For every positive integer $D$, eventually $D r(n)\le n$.
The high part $A(n)$ may also change with $n$.
-/

def SmallExtra (r : ℕ → ℕ) := ∀ D : ℕ, 0<D → ∀ᶠ n : ℕ in atTop, D*r n ≤ n

def tested (A r : ℕ → ℕ) (n : ℕ) := blockRows n (A n) (Solo (n+r n))

variable {A r : ℕ → ℕ}

theorem extra_bounds (extra : SmallExtra r) (pos : ∀ n, 0<A n)
    {s : ℝ} (l : s<wordEntropy) :
    ∀ᶠ n : ℕ in atTop, s≤log ((tested A r n).card:ℝ)/n ∧
      log ((tested A r n).card:ℝ)/n≤wordEntropy := by
  obtain ⟨D,p,bound⟩ := two_tests l
  filter_upwards [eventually_gt_atTop (0:ℕ),bound,extra D p] with n hn h g
  have u : r n≤n/D := (Nat.le_div_iff_mul_le p).mpr (by rw [Nat.mul_comm];exact g)
  obtain ⟨w,m,v⟩ := h (A n) (n+r n) (pos n) (by omega) (by omega)
  have up := (Nat.cast_le.mpr m).trans v
  have np : 0<(n:ℝ) := by positivity
  have cp : 0<((tested A r n).card:ℝ) := lt_of_lt_of_le (by positivity) w
  have b := log_le_log (by positivity) w
  have a := log_le_log cp up
  rw [log_pow,log_exp] at b a
  rw [le_div_iff₀ np,div_le_iff₀ np]
  exact ⟨by simpa only [tested,mul_comm] using b,by simpa only [tested,mul_comm] using a⟩

theorem solo_entropy (extra : SmallExtra r) (pos : ∀ n, 0<A n) :
    Tendsto (fun n => log ((tested A r n).card:ℝ)/n) atTop (𝓝 wordEntropy) := by
  apply tendsto_order.mpr
  constructor
  · intro a h
    obtain ⟨s,l,u⟩ := exists_between h
    filter_upwards [extra_bounds extra pos u] with n hn
    exact l.trans_le hn.1
  intro a h
  filter_upwards [extra_bounds extra pos (show wordEntropy-1<wordEntropy by linarith)]
    with n hn
  exact hn.2.trans_lt h

theorem binary_rate (extra : SmallExtra r) (pos : ∀ n, 0<A n) :
    Tendsto (fun n => logb 2 ((tested A r n).card:ℝ)/n) atTop (𝓝 (wordEntropy/log 2)) := by
  convert (solo_entropy extra pos).div_const (log 2) using 1
  ext n
  exact div_right_comm ..

end
end CollatzAnalysis.Survival
