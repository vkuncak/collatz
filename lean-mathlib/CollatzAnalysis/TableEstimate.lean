import CollatzAnalysis.WordBudget

/-!
# A comparison for actual finite tables

We start at $0,\ldots,N-1$ and use columns zero through $t$.
The set of distinct states is `destinations`. For each
nonnegative increasing test $f$, the following result compares
its sum on this set with the corresponding average computed
from the inverse profile, including the full effect of overlaps.
It requires no divisibility assumption on $N$.
-/

namespace CollatzAnalysis.Table

open Collatz Collatz.FirstRows Collatz.ResidueProduct Visits Tilt Finset
open scoped Classical

def destinations (N t : ℕ) := (seen T N t).toFinset

theorem lineEnd_iff (N y : ℕ) (w : Word) :
    (y:ℝ)<lineEnd N w ↔ 2^w.length*y < 3^ones w*N+C w := by
  rw [lineEnd,gain,shift,← mul_div_assoc,← add_div,lt_div_iff₀ (by positivity),
    mul_comm (y:ℝ),mul_comm (N:ℝ)]
  norm_cast

theorem mem_table (N t y : ℕ) :
    y ∈ destinations N t ↔ (y:ℝ) < cap (upto t) (lineEnd N) y := by
  rw [destinations,List.mem_toFinset,seen_word,lt_cap (by positivity)]
  simp only [mem_upto,lineEnd_iff]

theorem total_table (N t L : ℕ) (f : ℝ → ℝ)
    (b : ∀ w ∈ upto t, lineEnd N w < L) :
    total f L (upto t) (lineEnd N) = ∑ y ∈ destinations N t, f y := by
  have sub : destinations N t ⊆ range L := by
    intro i h
    rw [mem_table,lt_cap (by positivity)] at h
    obtain ⟨v,e,_,l⟩ := h
    exact mem_range.mpr (by exact_mod_cast l.trans (b v e))
  rw [total]
  simp only [tick,← mem_table]
  rw [← sum_filter]
  congr 1
  exact filter_mem_eq_inter.trans (inter_eq_right.mpr sub)

theorem straight_cap (N t y : ℕ) :
    cap (upto t) (fun w => N * gain w) y = N * U t y := by
  apply le_antisymm
  · have u : 0 ≤ N * U t y :=
      mul_nonneg (by positivity) (zero_le_one.trans (one_le_U t y))
    rw [cap,fold_max_le]
    refine ⟨u,?_⟩
    intro w l
    split
    · exact mul_le_mul_of_nonneg_left (root_gain ‹Root w y› (mem_upto.mp l)) (by positivity)
    exact u
  obtain ⟨w,l,r,eq⟩ := profile_witness t y
  have g : U t y = gain w := by
    rw [U,gain,div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm _ ((2:ℝ)^t)]
    exact_mod_cast eq.symm
  rw [g]
  exact le_cap (mem_upto.mpr l) r

variable {f F : ℝ → ℝ}

theorem Test.table (h : Test f F) (N t : ℕ) :
    |(∑ y ∈ destinations N t, f y) - average t (fun y => F (N * U t y))| ≤
      5 * ∑ w ∈ upto t, f (lineEnd N w) := by
  have nz : (upto t).Nonempty := ⟨[],mem_upto.mpr (Nat.zero_le _)⟩
  obtain ⟨w,_,e⟩ := exists_max_image _ (lineEnd N) nz
  obtain ⟨L,l⟩ := exists_nat_gt (lineEnd N w)
  have b (v : Word) (m : v∈upto t) : lineEnd N v < L := (e v m).trans_lt l
  have a := h.compare (A:=fun w => N*gain w) (fun _ m => ones_bound m) b
    (fun w _ => lineEnd_data N w)
  simpa only [total_table N t L f b,model,straight_cap] using a

/-- Count destinations at least $s$ times the cutoff, including equality. -/
noncomputable def count (N t : ℕ) (s : ℝ) :=
  ((destinations N t).filter (fun y : ℕ => N*s ≤ (y:ℝ))).card

theorem count_error (N t : ℕ) {s : ℝ} (p : 0≤s) :
    |(count N t s:ℝ) - N * excess t s| ≤
      5 * ∑ w ∈ upto t, high (N*s) (lineEnd N w) := by
  have h := (test_high (show 0≤N*s by positivity)).table N t
  have eq : (∑ y ∈ destinations N t, high (N*s) y) = (count N t s:ℝ) := by
    simp only [high,count,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have q (y : ℕ) : max (N*U t y-N*s) 0 = N * max (U t y-s) 0 := by
    rw [← mul_sub,mul_max_of_nonneg _ _ (by positivity : 0≤(N:ℝ)),mul_zero]
  simp only [eq,q,average_scale] at h
  exact h

/-- Sum the different destinations, once each. -/
def heightSum (N t : ℕ) := ∑ y ∈ destinations N t, y

/-- The average of the squared best multipliers. -/
noncomputable def square (t : ℕ) := average t (fun y => (U t y)^2)

theorem height_error (N t : ℕ) :
    |(heightSum N t:ℝ) - (N:ℝ)^2/2*square t| ≤ 5*(N+(t:ℝ)/4)*2^(t+1) := by
  have h := test_height.table N t
  have q (y : ℕ) : (N * U t y)^2/2 = (N:ℝ)^2/2*(U t y)^2 := by ring
  simp only [q,average_scale,id_eq] at h
  rw [heightSum,Nat.cast_sum,square,mul_assoc 5]
  exact h.trans (mul_le_mul_of_nonneg_left (lineEnd_le _ _) (by norm_num))

end CollatzAnalysis.Table
