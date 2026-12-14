import CollatzAnalysis.RelativeHeight

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# A positive share of the squares comes from isolated heights

Fix finitely many shifts and one center among them. Exclude a
row if any other height is at least a prescribed fraction of
the central height. The share excluded is at most the sum of
the probabilities of these events. The limiting upper bound
is independent of the fraction and the number of comparisons.
-/

def apart (e : ℝ) (S : Finset ℕ) (i n x : ℕ) : Prop :=
  ∀ j ∈ S.erase i, (Collatz.walk n (x+j):ℝ) < e * Collatz.walk n (x+i)

def isolated (e : ℝ) (S : Finset ℕ) (i n : ℕ) := ∑ x ∈ range (2^n),
  if apart e S i n x then columnSquare n (x+i) else 0

def isolatedShare (e : ℝ) (S : Finset ℕ) (i n : ℕ) := isolated e S i n / entry i i n

theorem enough (e : ℝ) (S : Finset ℕ) (i n : ℕ) :
    entry i i n ≤ isolated e S i n + ∑ j ∈ S.erase i, probe (above e) i j n := by
  unfold entry isolated probe
  rw [sum_comm (s := S.erase i),← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have nonneg (j : ℕ) : 0 ≤ if above e (Collatz.walk n (x+i)) (Collatz.walk n (x+j))
      then columnSquare n (x+i) else 0 := by
    split
    · unfold columnSquare; positivity
    exact le_rfl
  split
  · rw [← sq]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => nonneg j)
  next h =>
    rw [zero_add]
    simp only [apart,not_forall,not_lt] at h
    obtain ⟨j,hj,b⟩ := h
    apply le_trans _ (single_le_sum (fun k _ => nonneg k) hj)
    rw [ite_eq_left (show above e _ _ from b),columnSquare,sq]

theorem excluded_limit (S : Finset ℕ) (i : ℕ) {e : ℝ} (p : 0<e) (q : e≤1) :
    Tendsto (fun n => ∑ j ∈ S.erase i, share (above e) i j n) atTop
      (𝓝 (∑ j ∈ S.erase i, rho (gap i j))) :=
  tendsto_finsetSum _ fun j _ => above_share p q i j

theorem excluded_bound (S : Finset ℕ) {i : ℕ} (hi : i ∈ S) :
    ∑ j ∈ S.erase i, rho (gap i j) ≤ 592/625 := by
  apply le_of_eq_of_le _ (row_bound i S hi)
  rw [← sum_erase_add S (off i) hi,show off i i = 0 by simp [off],add_zero]
  apply sum_congr rfl
  intro j hj
  exact (ite_eq_right (Ne.symm (mem_erase.mp hj).1)).symm

theorem isolated_lower (S : Finset ℕ) {i : ℕ} (hi : i ∈ S)
    {e b : ℝ} (p : 0 < e) (q : e ≤ 1) (l : b < 33/625) :
    ∀ᶠ n in atTop, b < isolatedShare e S i n := by
  have t := excluded_limit S i p q
  have h : (∑ j ∈ S.erase i, rho (gap i j)) < 1-b := by linarith [excluded_bound S hi]
  filter_upwards [t.eventually (gt_mem_nhds h),
    (same_limit i).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/3))] with n hn a
  have f := div_le_div_of_nonneg_right (enough e S i n) a.le
  rw [div_self a.ne',add_div,sum_div] at f
  change 1 ≤ isolatedShare e S i n + ∑ j ∈ S.erase i, share (above e) i j n at f
  linarith

end

end CollatzAnalysis.Pairs
