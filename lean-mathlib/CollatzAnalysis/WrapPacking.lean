import CollatzAnalysis.WrapHarmonic

/-!
# How much can the exceptional states contribute?

Let $j=\lfloor x/2^{32}\rfloor$. Each marked state has
a different pair $(j,x\bmod2^{32})$ if the states are
distinct. Assign the pair the upper bound $1/(2^{32}j)$
on the state's reciprocal weight. Sum over all possible
pairs (`Machine.slots`). The product of the count of low
parts and the harmonic bound on high parts gives a total
below $1.83$ (`Machine.capacity`).
-/

namespace CollatzAnalysis.Machine

open Finset
noncomputable section

def slots : Finset (ℕ×ℕ) := Ico 1 (2^31) ×ˢ tags

def val (u : ℕ×ℕ) := wt u.1 / 2^32

def code (x : ℕ) : ℕ × ℕ := (x / 2^32,x % 2^32)

theorem code_inj : Function.Injective code := by
  intro x y e
  simp only [code, Prod.mk.injEq] at e
  omega

theorem fits {x : ℕ} (lo : 2^32 < x) (hi : x < 2^63) (m : marked x) :
    code x ∈ slots := by
  simp only [code,slots,mem_product,mem_Ico]
  exact ⟨⟨by omega,by omega⟩,tag_mod m⟩

theorem price {x : ℕ} (lo : 2^32 < x) : wt x ≤ val (code x) := by
  change (1:ℝ)/x ≤ (1:ℝ)/(↑(x/2^32 : ℕ))/2^32
  rw [div_div]
  have e : 0 < x/2^32 * 2^32 := by omega
  have v : x/2^32 * 2^32 ≤ x := by omega
  exact one_div_le_one_div_of_le (by exact_mod_cast e) (by exact_mod_cast v)

theorem capacity : ∑ u ∈ slots, val u ≤ 183/100 := by
  have h := harmonic 30
  rw [slots, sum_product]
  change ∑ j ∈ Ico 1 (2^31), ∑ _i ∈ tags, wt j / 2^32 ≤ 183/100
  simp only [sum_const,nsmul_eq_mul,count32,← mul_sum,div_eq_mul_inv,← sum_mul]
  norm_num at h ⊢
  linarith only [h]

def largeShare (x : ℕ) := if marked x then wt x else 0

theorem pack_aux {U : Finset (ℕ×ℕ)}
    (allfit : ∀ {x}, 2^32 < x → x < 2^63 → marked x → code x ∈ U)
    (small : ∑ u ∈ U, val u ≤ 183/100) {t : ℕ} {z : ℕ → ℕ}
    (band : ∀ i < t, 2^32 < z i ∧ z i < 2^63)
    (inj : Set.InjOn z (range t : Finset ℕ)) :
    ∑ i ∈ range t, largeShare (z i) ≤ 183/100 := by
  let S := (range t).filter (fun i => marked (z i))
  have inc : S.image (fun i => code (z i)) ⊆ U := by
    apply Finset.image_subset_iff.mpr
    intro i hi
    have a := band i (mem_range.mp (mem_filter.mp hi).1)
    exact allfit a.1 a.2 (mem_filter.mp hi).2
  have un : Set.InjOn (fun i => code (z i)) S := by
    intro i hi j hj e
    exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 (code_inj e)
  simp only [largeShare,← sum_filter]
  apply le_trans (b:=∑ u ∈ S.image (fun i => code (z i)), val u)
  · rw [sum_image un]
    apply sum_le_sum
    intro i a
    exact price (band i (mem_range.mp (mem_filter.mp a).1)).1
  · exact (sum_le_sum_of_subset_of_nonneg inc (fun u _ _ =>
      div_nonneg (wt_nonneg _) (by positivity))).trans small

attribute [local irreducible] slots

theorem pack {t : ℕ} {z : ℕ → ℕ}
    (band : ∀ i < t, 2^32 < z i ∧ z i < 2^63)
    (inj : Set.InjOn z (range t : Finset ℕ)) :
    ∑ i ∈ range t, largeShare (z i) ≤ 183/100 :=
  pack_aux (U:=slots) (fun a b c => fits a b c) capacity band inj

end
end CollatzAnalysis.Machine