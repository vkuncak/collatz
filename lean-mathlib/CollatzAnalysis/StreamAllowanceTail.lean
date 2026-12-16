import CollatzAnalysis.StreamAllowanceStep

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# Bounding the entire unexamined tail

The comparison is simultaneous for all larger finite
tables. A bound for the limiting mass follows as well.
It does not exchange this limit with a density over
integer starts.
-/

variable {z a : ℝ} {r m : ℕ}

theorem charge_bound (p : 1≤z) (q : 0≤a) (h : (1+z)^8≤(3*z*a)^5) (d r : ℕ) :
    quota z d r-quota z d (r+1)≤2 * (a^(r+1) * wins z d) := by
  apply (new_cost (by linarith) d r).trans
  simpa only [Nat.sub_self,quota_zero] using per_rise p q h d (r+1) (r+1)

theorem telescope {f : ℕ → ℝ} {C : ℝ} (g : 0≤C) (q : 0≤a) (t : a<1)
    (s : ∀ i, f i-f (i+1)≤C*a^(i+1)) (l : r≤m) :
    f r-f m ≤ C/(1-a)*a^(r+1) := by
  have w : f r-f m ≤ C/(1-a)*(a^(r+1)-a^(m+1)) := by
    induction m, l using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have h : C/(1-a)*(a^(r+1)-a^(k+1+1)) =
          C/(1-a)*(a^(r+1)-a^(k+1)) + C*a^(k+1) := by
        rw [pow_succ _ (k+1)]
        have p : 0<1-a := by linarith
        field_simp
        ring
      rw [h]
      linarith only [ih,s k]
  exact w.trans (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg q (m+1)])
    (div_nonneg g (by linarith)))

theorem tail (p : 1≤z) (q : 0≤a) (t : a<1) (h : (1+z)^8≤(3*z*a)^5)
    (l : r≤m) (d : ℕ) :
    quota z d r-quota z d m≤2*wins z d/(1-a)*a^(r+1) := by
  have u := (quota_zero z d) ▸ quota_nonneg (by linarith : 0<z) d 0
  exact telescope (by positivity) q t (fun i => by
    rw [mul_right_comm 2,mul_assoc]
    exact charge_bound p q h ..) l

theorem explicit_tail (l : r≤m) (d : ℕ) :
    quota 2 d r-quota 2 d m≤(200/3)*wins 2 d*(97/100)^(r+1) := by
  have g := tail (by norm_num : (1:ℝ)≤2) (a:=97/100) (by norm_num)
    (by norm_num) (by norm_num) l d
  convert g using 1
  ring

theorem general_tail (lo : 5/3≤z) (hi : z≤2) (l : r≤m) (d : ℕ) :
    quota z d r-quota z d m≤(2000/3)*wins z d*(997/1000)^(r+1) := by
  have g := tail (by linarith : 1≤z) (by norm_num) (by norm_num) (budget_band lo hi) l d
  convert g using 1
  ring

end

end CollatzAnalysis.Extra
