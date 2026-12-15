import CollatzAnalysis.ScorePotential

/-!
# Why an unflagged start pays

If every earlier potential exceeds 18, multiply the
single-step estimates. A return of the score suffices for
a payment, even if the potential could have paid sooner.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Collatz.Score Finset

theorem until_paid {x t : ℕ} (p : 0 < x) (hi : ∀ i < t, 2^32 ≤ walk i x)
    (no : ∀ i < t, 0 < i → ¬ Pays i x) :
    2^t * potential t x ≤ (317/100:ℝ)^(oddCount t x) * 18 := by
  induction t with
  | zero => simp [initial p,oddCount]
  | succ t ih =>
    have d := ih (fun i l => hi i (by omega)) (fun i l => no i (by omega))
    have large : 18 ≤ potential t x := by
      by_cases e : t=0
      · rw [e,initial p]
      exact le_of_not_ge (fun a => no t (by omega) (by omega) ((pays_iff p _).mpr a))
    have m := mul_le_mul_of_nonneg_left (boost large (hi t (by omega)))
      (show (0:ℝ) ≤ 2^(t+1) by positivity)
    have b := mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ (317/100)^(walk t x%2) by positivity)
    rw [(Modification.binary_lifts t x).1,pow_add _ (oddCount t x), pow_succ (2:ℝ)]
    rw [pow_succ (2:ℝ)] at m
    linarith only [b,m]

theorem ratio_le {h t : ℕ} (l : 5*h ≤ 3*t) : (317/100:ℝ)^h ≤ 2^t := by
  have d : ((317/100:ℝ)^h)^3 ≤ ((2:ℝ)^t)^3 := by
    rw [← pow_mul, mul_comm h,pow_mul,← pow_mul (2:ℝ),mul_comm t]
    exact (pow_le_pow_left₀ (by norm_num) (show (317/100:ℝ)^3 ≤ 2^5 by norm_num) h).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) l)
  exact le_of_not_gt fun c => not_lt_of_ge d (pow_lt_pow_left₀ c (by positivity) (by norm_num))

theorem payment {x m : ℕ} (size : 2^32 ≤ x) (hi : ∀ i < m, 2^32 ≤ walk i x)
    (fails : ¬ live m x) : ∃ t ≤ m, 0 < t ∧ Pays t x := by
  classical
  by_contra no
  apply fails
  intro t h pos
  have p : 0 < x := by omega
  have b := until_paid (t:=t) p (fun i v => hi i (by omega))
    (fun i v j a => no ⟨i,by omega,j,a⟩)
  by_contra! l
  have u := mul_le_mul_of_nonneg_right (ratio_le l) (show (0:ℝ) ≤ 18 by norm_num)
  have a := le_of_mul_le_mul_left (b.trans u) (show (0:ℝ) < 2^t by positivity)
  exact no ⟨t,by omega,pos,(pays_iff p t).mpr a⟩

end CollatzAnalysis.ScoreBound
