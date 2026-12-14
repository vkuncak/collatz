import CollatzAnalysis.TableEstimate
import CollatzAnalysis.BinomialPeak

/-!
# How many words can contribute a rounding error?

At fixed length $i$ the multiplier $3^h/2^i$ triples at
each increase of the number $h$ of rises. Above the desired
scale, the reciprocal multiplier therefore has a geometric
tail. We write that tail as a difference of consecutive
values of a bounded function.

Some words can reach the threshold only with help from the
additive ones. Charge these to the sum of translations.
-/

namespace CollatzAnalysis.Table

open Collatz.ResidueProduct Finset Visits Tilt Real

noncomputable def budget (i : ℕ) (s : ℝ) (h : ℕ) :=
  min 3 (3/2 * (s*2^i/3^h))

noncomputable def spend (i : ℕ) (s : ℝ) (h : ℕ) :=
  budget i s h - budget i s (h+1)

variable {s : ℝ}

theorem spend_nonneg (p : 0≤s) (i h : ℕ) : 0 ≤ spend i s h := by
  apply sub_nonneg.mpr
  apply min_le_min le_rfl
  gcongr <;> norm_num

theorem spend_sum (p : 0≤s) (i : ℕ) :
    ∑ h ∈ range (i+1), spend i s h ≤ 3 := by
  unfold spend
  rw [sum_range_sub']
  apply (sub_le_self _ _).trans (min_le_left _ _)
  unfold budget
  exact le_min (by norm_num) (by positivity)

theorem spend_at (w : Word) (c : s ≤ 2*gain w) :
    gain w * spend w.length s (ones w) = s := by
  let k := s*2^w.length/3^ones w
  have a : k≤2 := by
    rw [gain, ← mul_div_assoc, le_div_iff₀ (by positivity)] at c
    exact (div_le_iff₀ (by positivity)).mpr c
  have b : s*2^w.length/3^(ones w + 1)=k/3 := by
    unfold k
    rw [pow_succ,div_div]
  rw [spend,budget,budget,b]
  rw [min_eq_right (by change 3/2*k ≤ 3;linarith),min_eq_right (by linarith)]
  unfold k gain
  field_simp
  ring

theorem pay_word {N : ℕ} (a : 0<N) (p : 0≤s) (w : Word) :
    s*high (N*s) (lineEnd N w) ≤
    gain w * spend w.length s (ones w) + 2 * shift w / N := by
  have c := mul_nonneg (gain_pos w).le (spend_nonneg p w.length (ones w))
  have g := (shift_small w).1
  have d : (0:ℝ)<N := by exact_mod_cast a
  rw [high]
  split
  · rename_i h
    rw [mul_one]
    by_cases b : s ≤ 2 * gain w
    · rw [spend_at w b]
      exact le_add_of_nonneg_right (by positivity)
    apply le_add_of_nonneg_of_le c
    rw [le_div_iff₀ d]
    unfold lineEnd at h
    nlinarith [mul_lt_mul_of_pos_left (lt_of_not_ge b) d]
  rw [mul_zero]
  exact add_nonneg c (by positivity)

theorem one_column {N : ℕ} (a : 0<N) (p : 0≤s) (i : ℕ) :
    s * ∑ w ∈ words i, high (N*s) (lineEnd N w) ≤
      6 * (2^i / √((i:ℝ)+1)) + (i:ℝ)/(2*N)*2^i := by
  have e : ∑ h ∈ range (i+1), Visits.mass i h * spend i s h ≤ 2/√((i:ℝ)+1)*3 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (spend_sum p i) (show 0≤2/√((i:ℝ)+1) by positivity))
    rw [mul_sum]
    exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (mass_bound ..) (spend_nonneg p _ _))
  rw [mul_sum]
  calc
    _ ≤ ∑ w ∈ words i, (gain w * spend i s (ones w) + 2 * shift w / N) := by
      apply sum_le_sum
      intro w hw
      simpa only [mem_words.mp hw] using pay_word a p w
    _ = 2^i * (∑ h ∈ range (i+1), Visits.mass i h * spend i s h) +
         2 * ((i:ℝ)/4*2^i)/N := by
      rw [sum_add_distrib,by_mass,← sum_div,← mul_sum,shift_sum]
    _ ≤ _ := by
      apply (add_le_add (mul_le_mul_of_nonneg_left e (show (0:ℝ)≤2^i by positivity)) le_rfl).trans_eq
      ring

theorem half_series (t : ℕ) :
    ∑ i ∈ range (t+1), (2:ℝ)^i/√((i:ℝ)+1) ≤ 4 * (2^t/√((t:ℝ)+1)) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [sum_range_succ,pow_succ]
    push_cast
    have h : 2*√((t:ℝ)+1+1) ≤ 3*√((t:ℝ)+1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) t]
    have v : 4 * ((2:ℝ)^t/√((t:ℝ)+1)) ≤ 3*(2^t*2/√((t:ℝ)+1+1)) := by
      field_simp
      linarith
    linarith

theorem all_columns {N : ℕ} (a : 0<N) (p : 0≤s) (t : ℕ) :
    s * ∑ w ∈ upto t, high (N*s) (lineEnd N w) ≤
      24 * (2^t/√((t:ℝ)+1)) + (t:ℝ)*2^t/N := by
  rw [sum_upto,mul_sum]
  apply (sum_le_sum (s:=range (t+1)) (fun i _ => one_column a p i)).trans
  rw [sum_add_distrib, ← mul_sum]
  apply add_le_add
  · linarith only [half_series t]
  calc
    _ ≤ ∑ i ∈ range (t+1), (t:ℝ)/(2*N)*2^i := by
      apply sum_le_sum
      intro i hi
      have := Nat.le_of_lt_succ (mem_range.mp hi)
      gcongr
    _ ≤ (t:ℝ)/(2*N)*2^(t+1) := by
      rw [← mul_sum,geom_sum_eq (by norm_num : (2:ℝ)≠1)]
      gcongr
      rw [show (2:ℝ)-1=1 by norm_num,div_one]
      linarith
    _ = _ := by rw [pow_succ]; ring

/-- A uniform comparison with the inverse profile. Time, cutoff and
threshold can all vary at once. -/
theorem finite_count {N : ℕ} (a : 0<N) (p : 0≤s) (t : ℕ) :
    |s*(count N t s / (N:ℝ)) - s*excess t s| ≤
      120 * ((2:ℝ)^t/(N*√((t:ℝ)+1))) + 5 * ((t:ℝ)*2^t/N^2) := by
  have z : (0:ℝ)<N := by exact_mod_cast a
  have h := mul_le_mul_of_nonneg_left (count_error N t p) p
  rw [mul_left_comm s 5] at h
  have k := h.trans (mul_le_mul_of_nonneg_left (all_columns a p t) (by norm_num))
  rw [show s*(count N t s / (N:ℝ))-s*excess t s =
      s*((count N t s:ℝ)-N*excess t s)/N by field_simp,
    abs_div,abs_mul,abs_of_nonneg p,abs_of_pos z]
  apply (div_le_div_of_nonneg_right k z.le).trans_eq
  ring

end CollatzAnalysis.Table
