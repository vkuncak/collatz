import CollatzAnalysis.ScoreMass

/-!
# The reciprocal contribution in one size interval

Split $x$ at bit $m$, four places below its leading bit.
The upper part belongs to $[16,32)$ and the lower part
of a flagged value belongs to the pool at depth $m$.
Charge the pair $(j,r)$ the amount $1/(j2^m)$.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Collatz.Score Finset

noncomputable section

def weight (x : ℕ) := (1:ℝ)/x

def marked (x : ℕ) := if flagged x then weight x else 0

theorem nonneg (x : ℕ) : 0 ≤ weight x := by unfold weight; positivity

theorem harm : ∑ i ∈ Ico 16 32, weight i ≤ 71/100 := by
  rw [sum_Ico_eq_sum_range]
  norm_num [weight,sum_range_succ]

def keys (m : ℕ) := Ico 16 32 ×ˢ pool m

def encode (m x : ℕ) : ℕ × ℕ := (x / 2^m, x % 2^m)

def price (m : ℕ) (a : ℕ×ℕ) := weight a.1 / 2^m

theorem injective (m : ℕ) : Function.Injective (encode m) := by
  intro x y eq
  simp only [encode, Prod.mk.injEq] at eq
  calc
    x = x%2^m + 2^m*(x/2^m) := (Nat.mod_add_div _ _).symm
    _ = y := by rw [eq.1,eq.2,Nat.mod_add_div]

theorem pair {x m : ℕ} (h : 16*2^m ≤ x) (l : x < 32*2^m) (p : live m x) :
    encode m x ∈ keys m ∧ weight x ≤ price m (encode m x) := by
  have pos := Nat.two_pow_pos m
  have lo := (Nat.le_div_iff_mul_le pos).mpr h
  have hi := (Nat.div_lt_iff_lt_mul pos).mpr l
  constructor
  · exact mem_product.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x pos),(live_mod x m).mpr p⟩⟩
  change (1:ℝ)/x ≤ (1:ℝ)/↑(x/2^m : ℕ)/2^m
  rw [div_div]
  have u : 0 < x/2^m * 2^m := Nat.mul_pos (by omega) pos
  have v := Nat.div_mul_le_self x (2^m)
  exact one_div_le_one_div_of_le (by exact_mod_cast u) (by exact_mod_cast v)

theorem capacity (m : ℕ) : ∑ a ∈ keys m, price m a ≤ 71/100 * share m := by
  rw [keys, sum_product]
  change ∑ j ∈ Ico 16 32, ∑ _i ∈ pool m, weight j / 2^m ≤ _
  simp only [sum_const,nsmul_eq_mul,← mul_sum,div_eq_mul_inv,← sum_mul,share]
  have t := mul_le_mul_of_nonneg_right harm (show 0 ≤ (#(pool m):ℝ)/2^m by positivity)
  convert t using 1 <;> ring

theorem band_cost {m : ℕ} {S : Finset ℕ}
    (band : ∀ x ∈ S, 16*2^m ≤ x ∧ x < 32*2^m ∧ live m x) :
    ∑ x ∈ S, weight x ≤ 71/100 * share m := by
  have h (x : ℕ) (a : x ∈ S) := pair (band x a).1 (band x a).2.1 (band x a).2.2
  have inc : S.image (encode m) ⊆ keys m := image_subset_iff.mpr fun x a => (h x a).1
  apply le_trans (b:=∑ u ∈ S.image (encode m),price m u)
  · rw [sum_image (injective m).injOn]
    exact sum_le_sum fun x a => (h x a).2
  exact (sum_le_sum_of_subset_of_nonneg inc fun a _ _ =>
    div_nonneg (nonneg _) (by positivity)).trans (capacity m)

end
end CollatzAnalysis.ScoreBound
