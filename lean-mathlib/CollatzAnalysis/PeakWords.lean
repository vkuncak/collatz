import CollatzAnalysis.PeakInterior

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# Good witnesses for large isolated heights

Keep a window wholly within the first period and retain only
words satisfying the three numerical tests. The squared heights
of these witnesses still account for a fixed positive fraction
of 10^n.
-/

def retained (e : ℝ) (R n : ℕ) := (words n).filter fun w =>
  inside e R n (firstSource w) ∧ safe w

def paid (n y : ℕ) : ℝ := (y:ℝ)^2 / 10^n

theorem paid_nonneg (n y : ℕ) : 0 ≤ paid n y := by unfold paid; positivity

theorem paid_row {n : ℕ} {w : Word} (l : w.length=n) :
    paid n (residue w) = (draw nine n).mass w * Mixing.endpoint w ^ 2 := by
  have p := square_row l
  rw [(row_data l).2] at p
  exact p

theorem center_split (e : ℝ) (R n : ℕ) :
    innerMass e R n ≤ (∑ w ∈ retained e R n, paid n (residue w)) + (draw nine n).mean (loss n) := by
  rw [innerMass,← period_total,retained,sum_filter,Law.mean,
    show (draw nine n).support = words n from rfl,← sum_add_distrib]
  apply sum_le_sum
  intro w hw
  have l := mem_words.mp hw
  have a := mul_nonneg ((draw nine n).nonneg w) (loss_nonneg n w)
  have f : columnSquare n (firstSource w) = paid n (residue w) := by
    rw [columnSquare,(row_data l).2,paid]
  by_cases p : inside e R n (firstSource w)
  · by_cases s : safe w
    · simp [p,s,f,a]
    simp only [p,s,and_false,ite_true,ite_false,f,zero_add,paid_row l]
    exact mul_le_mul_of_nonneg_left (loss_covers l s) ((draw nine n).nonneg w)
  simpa only [p,ite_false,false_and,zero_add] using a

theorem retained_mass (R : ℕ) {e : ℝ} (p : 0<e) (q : e≤1) :
    ∀ᶠ n in atTop, 3/500 < ∑ w ∈ retained e R n, paid n (residue w) := by
  filter_upwards [inside_lower R p q,eventually_gt_atTop 0] with n h hn
  linarith [center_split e R n,loss_mean hn]

theorem retained_data {e : ℝ} {R n : ℕ} {w : Word}
    (h : w ∈ retained e R n) :
    w.length=n ∧ inside e R n (firstSource w) ∧ safe w := by
  obtain ⟨l,g⟩ := mem_filter.mp h
  exact ⟨mem_words.mp l,g⟩

theorem retained_band {e : ℝ} {R n : ℕ} {w : Word}
    (h : w ∈ retained e R n) :
    3^ones w ≤ 27 * residue w ∧ residue w < 3^ones w := by
  refine ⟨?_,residue_lt w⟩
  have p := (retained_data h).2.2.2.2
  rw [Mixing.endpoint,div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm _ (27:ℝ)] at p
  exact_mod_cast p

end

end CollatzAnalysis.Pairs
