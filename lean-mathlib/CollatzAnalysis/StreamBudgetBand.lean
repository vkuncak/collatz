import CollatzAnalysis.StreamPaymentBound

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# A range containing the critical odds

Only a little slack is needed. We prove a uniform
inequality over an interval of odds containing the
critical value. At odds two the bound is a bit simpler.
The constants serve to make the statement quantitative.
-/

variable {z : ℝ}

theorem range_estimate {b t : ℝ} (p : 0<z)
    (l : 1+z≤3*z*t) (u : 1+z≤b) (a : b^3*t^5≤((997:ℝ)/1000)^5) :
    (1+z)^8≤(3*z*(997/1000))^5 := by
  have w := mul_le_mul (pow_le_pow_left₀ (by positivity) u 3)
    (pow_le_pow_left₀ (by positivity) l 5) (by positivity)
    (pow_nonneg (by linarith) _)
  calc
    _ = (1+z)^3*(1+z)^5 := by ring
    _ ≤ b^3*(3*z*t)^5 := w
    _ = (3*z)^5*(b^3*t^5) := by ring
    _ ≤ (3*z)^5*((997:ℝ)/1000)^5 := by gcongr
    _ = _ := (mul_pow ..).symm

theorem budget_band (l : 5/3≤z) (u : z≤2) : (1+z)^8≤(3*z*(997/1000))^5 := by
  have p : 0<z := by linarith
  rcases le_total z (11/6) with b|b
  · exact range_estimate (b:=17/6) (t:=8/15) p
      (by linarith) (by linarith) (by norm_num)
  exact range_estimate (b:=3) (t:=17/33) p
    (by linarith) (by linarith) (by norm_num)

theorem band_share (l : 5/3≤z) (u : z≤2) (d r : ℕ) :
    (3/2000)*wins z d≤quota z d r := by
  have h := fixed_share (by linarith : 1≤z) (by norm_num) (by norm_num)
    (budget_band l u) d r
  linarith only [h]

theorem explicit_share (d r : ℕ) : (3/200)*wins 2 d≤quota 2 d r := by
  have h := fixed_share (by norm_num : (1:ℝ)≤2) (a:=97/100) (by norm_num)
    (by norm_num) (by norm_num) d r
  linarith only [h]

theorem edge_inside : 5/3<edgeOdds ∧ edgeOdds<2 := by
  have h := lg_strict (Nat.pow_pos (by decide : 0<3) (n:=5)) (by decide : 3^5<2^8)
  rw [lg_pow,lg_pow,lg_two] at h
  change (5:ℕ)*kappa < (8:ℕ)*(1:ℝ) at h
  push_cast at h
  have q : 0<kappa-1 := by linarith [kappa_strict.1]
  rw [edgeOdds,lt_div_iff₀ q,div_lt_iff₀ q]
  constructor <;> linarith [kappa_strict.1]

theorem all_dates (l : 5/3≤z) (u : z≤2) (d : 0<drift z) :
    ∃ c : ℝ, 0<c ∧ ∀ n r, c≤quota z n r := by
  obtain ⟨v,p,h⟩ := positive_share (by linarith : 0<z) d
  exact ⟨(3/2000)*v,by positivity,fun n r =>
    (mul_le_mul_of_nonneg_left (h n) (by norm_num)).trans (band_share l u n r)⟩

end

end CollatzAnalysis.Extra
