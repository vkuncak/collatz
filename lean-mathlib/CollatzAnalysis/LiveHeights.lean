import CollatzAnalysis.PrefixLimit
import Collatz.WinningColumn
import CollatzAnalysis.HeightProducts

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier Mixing Pairs

/-!
# Different heights that win every deadline comparison

Look in one column, at exactly $n$ steps from the
$2^n$ smallest starts. Retain a row if no path of at
most $n$ steps to its final height has a larger multiplier
or ties from a smaller start. The competition includes
starts of **all sizes**.

These retained rows have distinct heights. Count each
height once. What share of the sum of squares of the
whole column do they carry? Weighting a parity word
by $9^h/10^n$ turns its squared height into its squared
normalized endpoint. The prefix limit then supplies
the same factor of $1/3$ in the retained and full sums.
-/

def winningRows (n : ℕ) := (range (2^n)).filter (fun x => ¬rejected x n)

def winningValues (n : ℕ) := (winningRows n).image (Collatz.walk n)

def winningSquares (n : ℕ) := ∑ y ∈ winningValues n, y*y

def allSquares (n : ℕ) := ∑ x ∈ range (2^n), Collatz.walk n x * Collatz.walk n x

theorem mem_rows {x n : ℕ} :
    x ∈ winningRows n ↔ x<2^n ∧ ¬Loss x n := by
  simp only [winningRows,mem_filter,mem_range,rejected_iff_loss]

theorem winning_injective (n : ℕ) : Set.InjOn (Collatz.walk n) ↑(winningRows n) := by
  intro v hv w hw e
  exact one_per_height (mem_rows.mp hv).2 (mem_rows.mp hw).2 e

theorem winning_count (n : ℕ) :
    (winningValues n).card=(winningRows n).card :=
  card_image_of_injOn (winning_injective n)

theorem winning_sum (n : ℕ) :
    winningSquares n = ∑ x ∈ winningRows n, Collatz.walk n x * Collatz.walk n x :=
  sum_image (winning_injective n)

theorem normalized_winners (n : ℕ) :
    (winningSquares n:ℝ)/10^n =
      observed nine Live (fun w => Mixing.endpoint w^2) n := by
  rw [winning_sum,winningRows,sum_filter]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero,Finset.sum_div]
  rw [← period_total]
  apply sum_congr rfl
  intro w hw
  have l := mem_words.mp hw
  change ((if ¬rejected (firstSource w) n then
    (Collatz.walk n (firstSource w):ℝ)*Collatz.walk n (firstSource w) else 0)/10^n) =
    (draw nine n).mass w * (flag Live w * Mixing.endpoint w ^ 2)
  have q : (¬rejected (firstSource w) n) ↔ Live w := by rw [rejected_iff_loss,Live,l]
  by_cases e : Live w
  · rw [ite_eq_left (q.mpr e),← pow_two,square_row l,flag,ite_eq_left e,one_mul]
  rw [ite_eq_right (mt q.mp e),zero_div,flag,ite_eq_right e,zero_mul,mul_zero]

theorem squared_share :
    Tendsto (fun n => (winningSquares n:ℝ)/allSquares n) atTop (𝓝 (share 9 Live)) := by
  have q := (live_square nine).div one_column (by norm_num)
  rw [mul_div_cancel_right₀ _ (by norm_num : (1/3:ℝ) ≠ 0)] at q
  apply q.congr
  intro n
  have t : unscaled 0 n=allSquares n := by simp [unscaled,allSquares]
  rw [Pi.div_apply,← normalized_winners,cross_exact,t,div_div_div_cancel_right₀ (by positivity)]

theorem positive_square_limit :
    0<share 9 Live ∧
      Tendsto (fun n => (winningSquares n:ℝ)/10^n) atTop (𝓝 (share 9 Live/3)) := by
  constructor
  · obtain ⟨c,p,h⟩ := squares_survive
    exact p.trans_le (le_ciInf (f:=mass 9 Live) h)
  simp_rw [normalized_winners,show share 9 Live/3=share 9 Live*(1/3) by ring]
  exact live_square nine

theorem two_rises_only (w : Word) (l : w.length=2) (h : Live w) : w=[true,true] := by
  have f := h.bound
  rw [l] at f
  obtain _|⟨i,_|⟨j,_|v⟩⟩ := w
  · simp at l
  · simp at l
  · cases i <;> cases j <;> first | rfl | contradiction
  simp at l

theorem share_bounds : 1/80 < share 9 Live ∧ share 9 Live ≤ 81/100 := by
  have h : Real.exp (Real.log 2)=2 := Real.exp_log (by norm_num)
  have a : tilt 9 (Real.log 2)=4/5 := by rw [tilt,h,factor_two];norm_num
  have b : shrink 9 (Real.log 2)=2/5 := by rw [shrink,h];norm_num
  have s := positive_floor nine (Real.log_pos (by norm_num : (1:ℝ)<2)) le_rfl
    (by rw [a];norm_num) (by rw [b];norm_num) (k:=8) (by rw [factor_two,a];norm_num)
  constructor
  · refine lt_of_lt_of_le ?_ (le_ciInf (f:=mass 9 Live) s)
    rw [a,b,riseChance]
    norm_num
  have e : pool Live 2 ⊆ ({[true,true]} : Finset Word) := by
    intro w hw
    obtain ⟨l,p⟩ := mem_pool.mp hw
    exact mem_singleton.mpr (two_rises_only w l p)
  have q := le_of_tendsto (probability_limit nine live_closed)
    ((eventually_ge_atTop 2).mono fun _ k => probability_anti nine live_closed k)
  refine q.trans (le_trans
    (sum_le_sum_of_subset_of_nonneg (f:=wt 9) e (fun w _ _ => wt_nonneg nine w)) ?_)
  norm_num [wt,ones]

end

end CollatzAnalysis.Survival
