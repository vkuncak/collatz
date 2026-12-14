import CollatzAnalysis.PeakBand

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# Distinct isolated heights in a specified band

All witnesses and all their neighbors now lie below 2^n.
The public set of values uses the height interval and the
neighbor inequalities only. The previous restrictions on words
serve for a lower bound and do not occur in its definition.
-/

def peaks (e : ℝ) (r n : ℕ) := ((range (2^n)).filter (fun x =>
    inside e r n x ∧ InBand n (Collatz.walk n x))).image (Collatz.walk n)

theorem peak_iff {e : ℝ} {r n y : ℕ} : y ∈ peaks e r n ↔ InBand n y ∧
    ∃ x : ℕ, r ≤ x ∧ x+r < 2^n ∧ Collatz.walk n x = y ∧
      ∀ z : ℕ, x-r ≤ z → z ≤ x+r → z ≠ x → (Collatz.walk n z:ℝ) < e*y := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨⟨l,b,t⟩,a⟩ := (mem_filter.mp hx).2
    refine ⟨a,x,l,b,rfl,?_⟩
    intro z lo' hi' ne
    have j : z-(x-r) ∈ (window r).erase r :=
      mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
    have p := t _ j
    rw [Nat.add_sub_of_le lo', Nat.sub_add_cancel l] at p
    exact p
  rintro ⟨a,x,l,b,rfl,h⟩
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),⟨l,b,?_⟩,a⟩,rfl⟩
  intro j hj
  obtain ⟨t,k⟩ := mem_erase.mp hj
  have := mem_range.mp k
  rw [Nat.sub_add_cancel l]
  exact h _ (by omega) (by omega) (by omega)

theorem inside_restrict {e : ℝ} {r R n x : ℕ} (l : r≤R) (p : inside e R n x) :
    inside e r n x := by
  obtain ⟨a,b,h⟩ := p
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  obtain ⟨t,k⟩ := mem_erase.mp hj
  have := mem_range.mp k
  have s := h (R-r+j) (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩)
  rw [Nat.sub_add_cancel (l.trans a)]
  rwa [show x-R+(R-r+j) = x-r+j by omega,Nat.sub_add_cancel a] at s

theorem included {e : ℝ} {r R n : ℕ} (l : r≤R) :
    destinations e R n ⊆ peaks e r n := by
  intro y hy
  have b := destination_window hy
  obtain ⟨w,h,rfl⟩ := mem_image.mp hy
  obtain ⟨k,p,_⟩ := retained_data h
  have t := (row_data k).2
  rw [← t] at b
  have u := inside_restrict l p
  exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_range.mpr (by have := u.2.1; omega), u,b⟩, t⟩

theorem peak_mass (r : ℕ) {e : ℝ} (p : 0<e) (q : e≤1) :
    ∀ᶠ n in atTop, 1/500 < ∑ y ∈ peaks e r n, paid n y := by
  filter_upwards [distinct_lower (R := r+100) (by omega) p q] with n h
  exact lt_of_lt_of_le h (sum_le_sum_of_subset_of_nonneg (included (by omega))
    fun y _ _ => paid_nonneg ..)

theorem peak_upper (e : ℝ) (r n : ℕ) : ∑ y ∈ peaks e r n, paid n y ≤ 1 := by
  apply le_trans (sum_image_le_of_nonneg fun _ _ => paid_nonneg ..)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => paid_nonneg ..))
  rw [← period_total]
  apply le_trans _ (draw nine n).total.le
  apply sum_le_sum
  intro w hw
  have t := mem_words.mp hw
  rw [(row_data t).2,paid_row t]
  obtain ⟨a,b⟩ := endpoint_mem w
  exact mul_le_of_le_one_right ((draw nine n).nonneg w) (by nlinarith)

theorem peak_count (r : ℕ) {e : ℝ} (p : 0<e) (q : e≤1) :
    ∀ᶠ n in atTop,
      (10:ℝ)^n / (500*9^hi n) < (peaks e r n).card ∧
      ((peaks e r n).card:ℝ) ≤ 729*10^n / 9^lo n := by
  filter_upwards [peak_mass r p q] with n hn
  exact count_by_mass n _ (fun _ h => (peak_iff.mp h).1) hn (peak_upper ..)

end

end CollatzAnalysis.Pairs
