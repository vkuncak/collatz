import CollatzAnalysis.RealBand
import CollatzAnalysis.EndpointPrice
import CollatzAnalysis.MeanHeight

/-!
# Summing the upper part of each discovery column

A new layer has model weight $d_i$. Its part above the cut
is close to $d_i$ times the binomial probability, with
small errors in each sufficiently late column. On the
far side of the cutoff use the high part itself as a
bound. On the near side with a large deficit, pass to
the low part. Summing the absolute errors costs
$o(\sqrt{t+1})$ at any choice of real heights.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits

noncomputable def highGap (i : ℕ) (x : ℝ) :=
  sliceGain overStock i x-added i*bin i x

theorem highGap_near (i : ℕ) (x : ℝ) : |highGap i x| ≤ deviation i := by
  have h := abs_le.mp (deviation_le i x)
  rw [highGap,abs_le]
  constructor <;> linarith [split_gain i x]

theorem highGap_cap (i : ℕ) (x : ℝ) : |highGap i x| ≤ added 0 := by
  have a := added_anti (Nat.zero_le i)
  have b := mul_le_of_le_one_right (added_nonneg i) (bin_cap i x)
  rw [highGap,abs_le]
  constructor
  · linarith [high_slice.nonneg i x]
  linarith [split_gain i x,low_slice.nonneg i x,mul_nonneg (added_nonneg i) (bin_nonneg i x)]

theorem highGap_side (i : ℕ) (x : ℝ) :
    |highGap i x| ≤ added 0*bin i (x-ceiling 0) := by
  have a := added_anti (Nat.zero_le i)
  have b := high_upper i 0 x
  rw [Nat.add_zero] at b
  have c : 0≤ceiling 0 := by
    have u := log_pos (by norm_num : (1:ℝ)<3/2)
    unfold ceiling
    positivity
  rw [highGap,abs_le]
  constructor
  · have e := mul_le_mul a (bin_dec i (sub_le_self x c)) (bin_nonneg ..) (added_nonneg 0)
    linarith [high_slice.nonneg i x]
  linarith [mul_nonneg (added_nonneg i) (bin_nonneg i x)]

theorem lowGap_side (i : ℕ) (x : ℝ) :
    |highGap i x| ≤ added 0*(1-bin i x) := by
  have b := low_upper i 0 x
  rw [Nat.add_zero] at b
  have a := mul_le_mul_of_nonneg_right (added_anti (Nat.zero_le i))
    (sub_nonneg.mpr (bin_cap i x))
  have c := mul_nonneg (added_nonneg i) (sub_nonneg.mpr (bin_cap i x))
  rw [highGap,abs_le]
  constructor <;> linarith [low_slice.nonneg i x,split_gain i x]

theorem highGap_far (i : ℕ) (x : ℝ) :
    (x-speed*i)^2*|highGap i x| ≤
      (2*spread+2*(ceiling 0)^2)*added 0*width i^2 := by
  have b := added_nonneg 0
  have z := spread_pos
  have p := width_pos i
  have w := width_one i
  have m : 1 ≤ width i^2 := by nlinarith
  have e : spread*i ≤ spread*width i^2 := by rw [width_sq];linarith
  rcases le_or_gt (speed*i) x with h|h
  · have bound : (x-speed*i)^2*bin i (x-ceiling 0) ≤
        (2*spread+2*(ceiling 0)^2)*width i^2 := by
      let g := x-ceiling 0-speed*i
      have a : (max g 0)^2*bin i (x-ceiling 0) ≤ spread*i := by
        rcases le_or_gt g 0 with d|d
        · rw [max_eq_right d];simp;positivity
        rw [max_eq_left d.le,mul_comm]
        exact (le_div_iff₀ (by positivity : 0<g^2)).mp (bin_far (sub_pos.mp d))
      have u : x-speed*i ≤ max g 0+ceiling 0 := by
        have y : x-ceiling 0-speed*i ≤ max g 0 := le_max_left ..
        linarith
      have v : (x-speed*i)^2 ≤ 2*(max g 0)^2+2*(ceiling 0)^2 := by
        nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr h) u 2,sq_nonneg (max g 0-ceiling 0)]
      linarith only [mul_le_mul_of_nonneg_right v (bin_nonneg i (x-ceiling 0)),a,e,
        mul_le_mul_of_nonneg_left ((bin_cap i (x-ceiling 0)).trans m) (sq_nonneg (ceiling 0))]
    apply (mul_le_mul_of_nonneg_left (highGap_side i x) (sq_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_left bound b]
  have v := (le_div_iff₀ (by have := sub_pos.mpr h; positivity : 0<(speed*i-x)^2)).mp
    (bin_left h)
  apply (mul_le_mul_of_nonneg_left (lowGap_side i x) (sq_nonneg _)).trans
  rw [sub_sq_comm]
  linarith only [mul_le_mul_of_nonneg_left (v.trans e) b,
    mul_nonneg (mul_nonneg (sq_nonneg (ceiling 0)) b) (sq_nonneg (width i)),
    mul_nonneg (mul_nonneg z.le b) (sq_nonneg (width i))]

theorem highGap_sum (x : ℕ → ℝ) :
    Tendsto (fun t => (∑ i ∈ range t, |highGap i (x t)|)/width t) atTop (𝓝 0) :=
  real_band (added_nonneg 0) (by have := added_nonneg 0;have := spread_pos;positivity)
    (fun i => (abs_nonneg _).trans (deviation_le i 0))
    deviation_zero highGap_near highGap_cap highGap_far

noncomputable def weightedTail (t : ℕ) (x : ℝ) :=
  ∑ i ∈ range t, added i*bin i x

theorem highGap_identity {x : ℝ} (h : 0≤x) (t : ℕ) :
    ∑ i ∈ range t, highGap i x = observe (overStock x) t - weightedTail t x := by
  have start : observe (overStock x) 0 = 0 := by
    have a (i : ℕ) : U 0 i = 1 := by simp [U,Collatz.FirstRows.profile]
    have b : overStock x 1 = 0 :=
      max_eq_right (sub_nonpos.mpr (stock_mono (one_le_exp_iff.mpr h)))
    simp only [observe,a,b,average_const]
  unfold highGap sliceGain delta weightedTail
  rw [sum_sub_distrib,sum_range_sub,start,sub_zero]

theorem weight_approx {N : ℕ} (p : 0<N) (t : ℕ) {x : ℝ} (h : 0≤x) :
    |upperSum N t x/(N:ℝ)^2 - weightedTail t x| ≤
      2*bill N t + ∑ i ∈ range t, |highGap i x| := by
  have a := abs_le.mp (bill_full p t)
  have b := abs_le.mp (bill_part p t x)
  have c := abs_sum_le_sum_abs (fun i => highGap i x) (range t)
  rw [highGap_identity h] at c
  rw [sum_parts,sub_div,abs_le]
  constructor <;> linarith only [a,b,abs_le.mp c,split_weight x t]

theorem Fits.weighted {N : ℕ → ℕ} (p : Fits N) {x : ℕ → ℝ} (pos : ∀ᶠ t in atTop, 0≤x t) :
    Tendsto (fun t => (upperSum (N t) t (x t)/(N t:ℝ)^2-weightedTail t (x t))/width t)
      atTop (𝓝 0) := by
  have b := (p.bill_small.const_mul 2).add (highGap_sum x)
  rw [mul_zero,zero_add] at b
  apply squeeze_zero_norm' _ b
  filter_upwards [p.pos,pos] with t u h
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (width_pos t),← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (weight_approx u t h) (width_pos t).le

end CollatzAnalysis.Table
