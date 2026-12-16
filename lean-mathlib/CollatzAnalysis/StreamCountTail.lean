import CollatzAnalysis.StreamAllowanceTail

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# An error on the exponential scale for ordinary counts

Normalize by the extra ternary range. Every lost cell
came from a ballot path. Its weight at the critical
odds is therefore at least $\exp(-Hd)$ times its
contribution to the normalized count. Sum first over
the cells lost at a given refinement, then telescope.
-/

def tally (d r : ℕ) := ((cells d r).card:ℝ)/3^r

variable {d r m : ℕ}

theorem fair_scale (d r : ℕ) : tally d r=2^d*quota 1 d r := by
  simp only [tally,quota,coin,one_pow,one_add_one_eq_two,sum_const,nsmul_eq_mul]
  field_simp

theorem cell_payment {x : ℕ} (u : x ∈ changes d r) :
    2^d * coin 1 d (r+1) x ≤ exp wordEntropy^d * coin edgeOdds d (r+1) x := by
  simp only [changes,mem_filter] at u
  obtain ⟨w,rfl,e⟩ := path_word x d
  have f : Live w := (live_iff e).mpr (ordinary u.2.1)
  have b := heavy_weight (w:=w) f.bound
  rw [exp_neg,inv_pow,inv_le_iff_one_le_mul₀ (by positivity),mul_comm] at b
  calc
    _ = 1 / (3:ℝ)^(r+1) := by
      rw [coin,one_pow,one_add_one_eq_two]
      field_simp
    _ ≤ (exp wordEntropy^w.length * wt edgeOdds w)/3^(r+1) :=
      div_le_div_of_nonneg_right b (by positivity)
    _ = _ := by rw [coin,path_count e,wt];ring

theorem step_count (d r : ℕ) :
    tally d r-tally d (r+1) ≤
      exp wordEntropy^d * (quota edgeOdds d r - quota edgeOdds d (r+1)) := by
  rw [fair_scale,fair_scale,← mul_sub,← charge_mass,← charge_mass,
    measured,measured,mul_sum,mul_sum]
  exact sum_le_sum fun _ h => cell_payment h

theorem edge_difference (l : r≤m) (d : ℕ) :
    tally d r-tally d m≤exp wordEntropy^d * (quota edgeOdds d r-quota edgeOdds d m) := by
  induction m,l using Nat.le_induction with
  | base => simp
  | succ k _ ih => linarith only [ih,step_count d k]

theorem fair_tail (l : r≤m) (d : ℕ) :
    tally d r-tally d m≤exp wordEntropy^d * ((2000/3)*(997/1000)^(r+1)) := by
  have u := edge_inside
  have g := general_tail u.1.le u.2.le l d
  have q : wins edgeOdds d≤1 := mass_le_one (by linarith : 0<edgeOdds) Live d
  apply (edge_difference l d).trans
  apply mul_le_mul_of_nonneg_left (g.trans _) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) q) (by positivity)

end

end CollatzAnalysis.Extra
