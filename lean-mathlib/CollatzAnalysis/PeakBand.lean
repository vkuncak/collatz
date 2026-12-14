import CollatzAnalysis.PeakTags

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# A square root window for the logarithm of the height

All chosen endpoints lie between explicit powers of three.
Squaring the comparison and applying the mass bounds counts
different heights, with no further multiplicity factor.
-/

def lo (n : ℕ) := (9/10:ℝ)*n - 6*Real.sqrt n
def hi (n : ℕ) := (9/10:ℝ)*n + 6*Real.sqrt n

theorem rise_interval {n : ℕ} {w : Word} (l : w.length=n) (h : typical w) :
    lo n ≤ ones w ∧ (ones w:ℝ) ≤ hi n := by
  rw [typical,centered,l] at h
  have s := Real.sq_sqrt (show (0:ℝ)≤n by positivity)
  have a : |10*(ones w:ℝ)-9*n| ≤ 60*Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith
  obtain ⟨u,v⟩ := abs_le.mp a
  unfold lo hi
  constructor <;> linarith

def InBand (n y : ℕ) : Prop := (3:ℝ)^lo n / 27 ≤ y ∧ (y:ℝ) < 3^hi n

theorem window_from_word {n : ℕ} {w : Word} (l : w.length=n) (h : typical w)
    (f : 3^ones w ≤ 27*residue w) : InBand n (residue w) := by
  have ⟨a,b⟩ := rise_interval l h
  have i := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) a
  have j := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) b
  rw [Real.rpow_natCast] at i j
  constructor
  · rw [div_le_iff₀ (by norm_num),mul_comm]
    exact i.trans (by exact_mod_cast f)
  exact lt_of_lt_of_le (by exact_mod_cast residue_lt w) j

theorem destination_window {e : ℝ} {R n y : ℕ} (p : y ∈ destinations e R n) :
    InBand n y := by
  obtain ⟨w,h,rfl⟩ := mem_image.mp p
  exact window_from_word (retained_data h).1 (retained_data h).2.2.1 (retained_band h).1

theorem square_rpow (x : ℝ) : ((3:ℝ)^x)^2 = (9:ℝ)^x := by
  rw [show (9:ℝ) = 3*3 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),sq]

theorem paid_interval {n y : ℕ} (p : InBand n y) :
    (9:ℝ)^lo n / (729*10^n) ≤ paid n y ∧ paid n y ≤ (9:ℝ)^hi n / 10^n := by
  have ⟨a,b⟩ := p
  have l := pow_le_pow_left₀ (by positivity) a 2
  have u := pow_le_pow_left₀ (by positivity) b.le 2
  rw [div_pow,square_rpow] at l
  rw [square_rpow] at u
  rw [paid]
  constructor
  · rw [← div_div]
    exact div_le_div_of_nonneg_right (by norm_num at l; exact l) (by positivity)
  exact div_le_div_of_nonneg_right u (by positivity)

theorem count_by_mass (n : ℕ) (S : Finset ℕ)
    (m : ∀ y ∈ S, InBand n y)
    (h : 1/500 < ∑ y ∈ S, paid n y) (g : ∑ y ∈ S, paid n y ≤ 1) :
    (10:ℝ)^n / (500*9^hi n) < S.card ∧
      (S.card:ℝ) ≤ 729*10^n / 9^lo n := by
  have l : ∑ _ ∈ S, (9:ℝ)^lo n / (729*10^n) ≤ ∑ y ∈ S, paid n y :=
    sum_le_sum fun y hx => (paid_interval (m y hx)).1
  have u : ∑ y ∈ S, paid n y ≤ ∑ _ ∈ S, (9:ℝ)^hi n / 10^n :=
    sum_le_sum fun y hx => (paid_interval (m y hx)).2
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at u l
  constructor
  · have v := (div_lt_div_iff₀ (by norm_num) (by positivity)).mp (h.trans_le u)
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have v := (div_le_one (by positivity)).mp (l.trans g)
  rw [le_div_iff₀ (by positivity)]
  exact v

end

end CollatzAnalysis.Pairs
