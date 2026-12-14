import CollatzAnalysis.BinomialExpansion
import CollatzAnalysis.RootEnvelope

/-!
# Adding over all binary words

The multipliers $3^h/2^i$ at length $i$ add to $2^i$.
If we weight words by their multipliers, the number of rises
has the binomial law with success probability $3/4$.

There is also a small exact mean for the affine translations
$C(w)/2^i$. Under uniform counting of all words it is $i/4$.
This lets us keep the actual additive ones even when the
number of words is larger than the number of starts.
-/

namespace CollatzAnalysis.Table

open Collatz.ResidueProduct Visits Tilt Finset

def words : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (words n).image (false::·) ∪ (words n).image (true::·)

def upto (t : ℕ) := (range (t+1)).biUnion words

theorem mem_words {n : ℕ} {w : Word} : w ∈ words n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih => cases w with
    | nil => simp [words]
    | cons b v => cases b <;> simp [words,ih]

theorem mem_upto {t : ℕ} {w : Word} : w ∈ upto t ↔ w.length≤t := by
  simp [upto,mem_words]

theorem ones_bound {t : ℕ} {w : Word} (h : w ∈ upto t) : ones w ≤ t :=
  (List.count_le_length ..).trans (mem_upto.mp h)

theorem sum_upto (t : ℕ) (f : Word → ℝ) :
    ∑ w ∈ upto t, f w = ∑ i ∈ range (t+1), ∑ w ∈ words i, f w := by
  apply sum_biUnion
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro w l r
  exact ne ((mem_words.mp l).symm.trans (mem_words.mp r))

theorem split_words (n : ℕ) (f : Word → ℝ) :
    ∑ w ∈ words (n+1), f w = ∑ w ∈ words n, (f (false::w) + f (true::w)) := by
  rw [words,sum_union (by simp [disjoint_left]),sum_image (by simp [Set.InjOn]),
    sum_image (by simp [Set.InjOn]),sum_add_distrib]

theorem by_mass (n : ℕ) (f : ℕ → ℝ) :
    ∑ w ∈ words n, gain w*f (ones w) =
      2^n * ∑ h ∈ range (n+1), Visits.mass n h*f h := by
  induction n generalizing f with
  | zero => simp [words,ones,gain,Visits.mass]
  | succ n ih =>
    have a (w : Word) : gain (false::w) = gain w / 2 := by
      simp only [gain,ones_fall,List.length_cons,pow_succ,div_div]
    have b (w : Word) : gain (true::w) = 3 * gain w / 2 := by
      simp only [gain,ones_rise,List.length_cons,pow_succ]
      ring
    rw [split_words,mass_split]
    simp only [a,b,ones_fall,ones_rise,div_mul_eq_mul_div,mul_assoc,
      sum_add_distrib,← sum_div,← mul_sum,ih,ih (fun h => f (h+1))]
    ring

theorem gain_sum (n : ℕ) : ∑ w ∈ words n, gain w = 2^n := by
  simpa only [mul_one,mass_sum] using by_mass n (fun _ => 1)

noncomputable def shift (w : Word) : ℝ := (C w:ℝ)/2^w.length

theorem shift_sum (n : ℕ) : ∑ w ∈ words n, shift w = (n:ℝ)/4*2^n := by
  induction n with
  | zero => simp [words,shift,C]
  | succ n ih =>
    have h (w : Word) : shift (false::w) + shift (true::w) = 2*shift w + gain w/2 := by
      simp [shift,C, gain,pow_succ]
      ring
    rw [split_words]
    simp only [h,sum_add_distrib,← mul_sum,← sum_div,ih,gain_sum]
    push_cast
    rw [pow_succ]
    ring

noncomputable def lineEnd (N : ℕ) (w : Word) : ℝ := N * gain w + shift w

theorem shift_small (w : Word) : 0≤shift w ∧ shift w ≤ 3^ones w := by
  rw [shift]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast (correction_lt w).le

theorem lineEnd_data (N : ℕ) (w : Word) :
    0 ≤ N * gain w ∧ N * gain w ≤ lineEnd N w ∧ lineEnd N w ≤ N * gain w + 3^ones w := by
  have := gain_pos w
  exact ⟨by positivity,le_add_of_nonneg_right (shift_small w).1,
    add_le_add (le_refl _) (shift_small w).2⟩

theorem lineEnd_sum (N i : ℕ) :
    ∑ w ∈ words i, lineEnd N w = (N+(i:ℝ)/4)*2^i := by
  simp only [lineEnd,sum_add_distrib,← mul_sum,gain_sum,shift_sum,add_mul]

theorem lineEnd_le (N t : ℕ) :
    ∑ w ∈ upto t, lineEnd N w ≤ (N+(t:ℝ)/4)*2^(t+1) := by
  rw [sum_upto]
  simp only [lineEnd_sum]
  calc
    _ ≤ ∑ i ∈ range (t+1), (N+(t:ℝ)/4)*2^i := by
      apply sum_le_sum
      intro i h
      have := Nat.le_of_lt_succ (mem_range.mp h)
      gcongr
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),show (2:ℝ)-1=1 by norm_num,div_one]
      linarith

end CollatzAnalysis.Table
