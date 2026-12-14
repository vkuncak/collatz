import CollatzAnalysis.NarrowBand
import CollatzAnalysis.WalkRamp

/-!
# Cost and possible improvement in one column

Predict that a new entry is below $N e^{\gamma k}$ just
when it appears by time $k$. Index the new column by its
predecessor $i$. Thus for $i<k$ the errors are high
entries, and thereafter the errors are low entries.

We compare the cost of that rule with the binomial cost.
We also bound the possible saving from changing the answer.
Both errors are small in each late column and both decay
with distance from $k$.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits

noncomputable def side (k i : ℕ) :=
  if i<k then sliceGain overStock i (speed*k) else sliceGain underStock i (speed*k)

noncomputable def chance (k i : ℕ) :=
  if i<k then bin i (speed*k) else 1-bin i (speed*k)

noncomputable def gainRoom (k i : ℕ) := max (2*side k i-added i) 0

noncomputable def combined (K : ℝ) (k i : ℕ) :=
  |side k i-speed*K*chance k i| + gainRoom k i

noncomputable def margin (K : ℝ) (i : ℕ) :=
  spreadError K i + 2*deviation i + 2*added 0*|middle i-1/2|

theorem side_pos (k i : ℕ) : 0 ≤ side k i := by
  unfold side
  split
  · exact high_slice.nonneg ..
  exact low_slice.nonneg ..

theorem chance_pos (k i : ℕ) : 0 ≤ chance k i := by
  unfold chance
  split
  · exact bin_nonneg ..
  exact sub_nonneg.mpr (bin_cap ..)

theorem side_error (k i : ℕ) :
    |side k i - added i*chance k i| ≤ deviation i := by
  have h := abs_le.mp (deviation_le i (speed*k))
  rw [abs_le,side,chance]
  split <;> constructor <;> linarith [split_gain i (speed*k)]

theorem chance_upper (k i : ℕ) :
    chance k i ≤ 1/2+|middle i-1/2| := by
  have u := le_abs_self (middle i-1/2)
  have v := neg_le_abs (middle i-1/2)
  unfold middle at *
  unfold chance
  split
  next h =>
    have a := bin_dec i (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr h.le) : (i:ℝ)≤k) speed_pos.le)
    linarith
  next h =>
    have a := bin_dec i (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (le_of_not_gt h)) : (k:ℝ) ≤ i) speed_pos.le)
    linarith

theorem gain_bounds (k i : ℕ) :
    0 ≤ gainRoom k i ∧ gainRoom k i ≤ 2*deviation i + 2*added 0*|middle i-1/2| := by
  have h := abs_le.mp (side_error k i)
  have g := mul_le_mul_of_nonneg_left (chance_upper k i) (added_nonneg i)
  have b := mul_le_mul_of_nonneg_right (added_anti (Nat.zero_le i)) (abs_nonneg (middle i-1/2))
  have d := (abs_nonneg _).trans (deviation_le i 0)
  have u := added_nonneg 0
  exact ⟨le_max_right ..,max_le (by linarith) (by positivity)⟩

theorem combined_bounds (K : ℝ) (k i : ℕ) :
    0 ≤ combined K k i ∧ combined K k i ≤ margin K i := by
  have w := gain_bounds k i
  have g : chance k i ≤ 1 := by
    unfold chance
    split
    · exact bin_cap ..
    exact sub_le_self _ (bin_nonneg ..)
  have h := mul_le_of_le_one_right (abs_nonneg (added i-speed*K)) g
  rw [← abs_of_nonneg (chance_pos k i),← abs_mul,abs_le] at h
  have u : |side k i-speed*K*chance k i| ≤ spreadError K i := by
    rw [spreadError,abs_le]
    constructor <;> linarith [abs_le.mp (side_error k i)]
  unfold combined margin
  exact ⟨add_nonneg (abs_nonneg _) w.1,by linarith⟩

theorem margin_zero {K : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (margin K) atTop (𝓝 0) := by
  simpa only [sub_self,abs_zero,mul_zero,add_zero] using!
    ((spread_zero l).add (deviation_zero.const_mul 2)).add
      ((middle_limit.sub_const (1/2)).abs.const_mul (2*added 0))

theorem chance_far {i t : ℕ} (k : ℕ) (h : i≤t) :
    chance k i ≤ reserve t (gapSteps k i)-reserve t (gapSteps k i+1) := by
  have c : 0≤ceiling 0 := by
    have u := log_pos (by norm_num : (1:ℝ)<3/2)
    unfold ceiling
    positivity
  unfold chance gapSteps
  split
  next a =>
    rw [Nat.sub_eq_zero_of_le a.le,add_zero]
    apply distant (g:=speed*k-speed*i) h (bin_nonneg ..) (bin_cap ..)
    · rw [Nat.cast_sub a.le]
      linarith
    exact fun g => bin_far (sub_pos.mp g)
  next a =>
    have b := le_of_not_gt a
    rw [Nat.sub_eq_zero_of_le b,zero_add]
    apply distant (g:=speed*i-speed*k) h (sub_nonneg.mpr (bin_cap ..))
      (sub_le_self _ (bin_nonneg ..))
    · rw [Nat.cast_sub b]
      linarith
    exact fun g => bin_left (sub_pos.mp g)

theorem side_far {i t : ℕ} (k : ℕ) (h : i≤t) :
    side k i ≤ added 0*(reserve t (gapSteps k i)-reserve t (gapSteps k i+1)) := by
  unfold side gapSteps
  split
  next a =>
    rw [Nat.sub_eq_zero_of_le a.le,add_zero]
    exact early_large a.le h
  next a =>
    have b := le_of_not_gt a
    rw [Nat.sub_eq_zero_of_le b,zero_add]
    exact late_small b h

theorem reserve_decay (t d : ℕ) :
    (d:ℝ)^2*(reserve t d - reserve t (d+1)) ≤ 4*allowance*width t^2 := by
  have p := width_pos t
  have z := allowance_one
  have q : (d:ℝ)^2 ≤ (width t+d)*(width t+d+1) := by
    rw [sq]
    apply mul_le_mul _ _ (by positivity) (by positivity) <;> linarith
  rw [reserve,reserve,Nat.cast_add,Nat.cast_one,← add_assoc]
  field_simp
  linarith only [q]

theorem combined_far {i t : ℕ} {K : ℝ} (p : 0≤K) (k : ℕ) (h : i≤t) :
    (gapSteps k i:ℝ)^2 * combined K k i ≤ (3*added 0+speed*K)*4*allowance*width t^2 := by
  have a := speed_pos
  have b := added_nonneg 0
  have u : 0 ≤ speed*K*chance k i :=
    mul_nonneg (by positivity) (chance_pos ..)
  have v : gainRoom k i ≤ 2*side k i :=
    max_le (sub_le_self _ (added_nonneg i)) (mul_nonneg (by norm_num) (side_pos ..))
  have r : combined K k i ≤ (3*added 0+speed*K)*
      (reserve t (gapSteps k i)-reserve t (gapSteps k i+1)) := by
    have f := mul_le_mul_of_nonneg_left (chance_far k h) (show 0≤speed*K by positivity)
    have g := side_far k h
    unfold combined
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith [side_pos k i]
  apply (mul_le_mul_of_nonneg_left r (sq_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left (reserve_decay t (gapSteps k i))
    (by positivity : 0≤3*added 0+speed*K)]

theorem small_combined {K : ℝ} (p : 0≤K)
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) (k : ℕ → ℕ) :
    Tendsto (fun t => (∑ i ∈ range t, combined K (k t) i)/width t)
      atTop (𝓝 0) := by
  have := allowance_one
  have := added_nonneg 0
  have := speed_pos
  exact narrow_band (k:=k) (r:=margin K) (C:=(3*added 0+speed*K)*4*allowance)
    (by positivity) (fun i => (combined_bounds K 0 i).1.trans (combined_bounds K 0 i).2)
    (margin_zero l) (fun t i _ => combined_bounds ..)
    (fun t i h => combined_far p (k t) h.le)

end CollatzAnalysis.Table
