import CollatzAnalysis.CutVotes

/-!
# Two endpoints determine the leading prediction cost

Use time $k$ to predict the height test $y<N e^{\gamma k}$
in the table through $t$. We have to pay for early high
values and late low values. The first bill uses the walk
at time $k$. The other is the difference between times
$k$ and $t$, with the drift corrected. This remains true
for the least possible bill from any column rule, up to
an error small compared with $N^2\sqrt{t+1}$.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits

noncomputable def excessAt (t k : ℕ) := roll t ramp (speed*k)

noncomputable def price (t k : ℕ) :=
  2*excessAt k k-excessAt t k+speed*((t:ℝ)-k)

theorem chance_sum {k t : ℕ} (h : k≤t) :
    ∑ i ∈ range t, chance k i =
      2*(∑ i ∈ range k, bin i (speed*k)) -
      (∑ i ∈ range t, bin i (speed*k)) + ((t:ℝ)-k) := by
  induction t,h using Nat.le_induction with
  | base =>
    have e : ∑ i ∈ range k, chance k i = ∑ i ∈ range k, bin i (speed*k) :=
      sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))
    rw [e]
    ring
  | succ t h ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i => bin i (speed*k)) t,chance,
      ite_eq_right (not_lt.mpr h),Nat.cast_add,Nat.cast_one]
    ring

theorem walk_price {k t : ℕ} (h : k≤t) :
    |speed*(∑ i ∈ range t, chance k i) - price t k| ≤ 4 := by
  have a := ramp_tally k (speed*k)
  have b := ramp_tally t (speed*k)
  have u : ramp (speed*k) = 0 :=
    max_eq_right (neg_nonpos.mpr (mul_nonneg speed_pos.le (by positivity)))
  rw [u] at a b
  rw [chance_sum h,abs_le,price,excessAt,excessAt]
  constructor <;> linarith

variable {N k : ℕ → ℕ} {K : ℝ}

theorem Fits.bill_small (p : Fits N) :
    Tendsto (fun t => bill (N t) t/width t) atTop (𝓝 0) := by
  have h := (p.small.add (p.extra.mul (width_top.const_div_atTop 1))).const_mul 130
  rw [mul_zero,add_zero,mul_zero] at h
  apply h.congr'
  filter_upwards with t
  simp only [bill,div_eq_mul_inv,mul_inv_rev]
  ring

theorem Fits.no_worse (p : Fits N) (a : 0≤K)
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (h : ∀ᶠ t in atTop, k t≤t) (v : ℕ → ℕ → Bool)
    (b : ∀ᶠ t in atTop, mismatch (forecast (N t) (v t) t) (fixedCut (N t) t (k t)) ≤
      distance (N t) t (k t)) :
    Tendsto (fun t => (mismatch (forecast (N t) (v t) t) (fixedCut (N t) t (k t))/(N t:ℝ)^2 -
      K*price t (k t))/width t) atTop (𝓝 0) := by
  have z := ((small_combined a l k).add (p.bill_small.const_mul 28)).add
    (width_top.const_div_atTop (K*4))
  rw [mul_zero,add_zero,add_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [p.pos,h,b] with t u e g
  have d := abs_le.mp (cost_columns K u e (v t) g)
  have r := mul_le_mul_of_nonneg_left (walk_price e) a
  rw [← abs_of_nonneg a,← abs_mul,abs_of_nonneg a,abs_le] at r
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (width_pos t),← mul_div_assoc,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (width_pos t).le
  rw [abs_le]
  constructor <;> linarith only [d,r]

theorem Fits.prefix_price (p : Fits N) (a : 0≤K)
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (h : ∀ᶠ t in atTop, k t≤t) :
    Tendsto (fun t => (distance (N t) t (k t)/(N t:ℝ)^2 -
      K*price t (k t))/width t) atTop (𝓝 0) := by
  have b := p.no_worse a l h (fun t j => decide (j≤k t)) (by
    filter_upwards [h] with t u
    rw [forecast_cut _ u,distance])
  apply b.congr'
  filter_upwards [h] with t e
  rw [forecast_cut _ e,distance]

theorem Fits.least_price (p : Fits N) (a : 0≤K)
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (h : ∀ᶠ t in atTop, k t≤t) :
    Tendsto (fun t => (leastBill (N t) t (k t)/(N t:ℝ)^2 -
      K*price t (k t))/width t) atTop (𝓝 0) :=
  p.no_worse a l h (fun t => lighter (N t) (k t)) (h.mono fun _ u => least_prefix _ u)

theorem Fits.savings (p : Fits N) (h : ∀ᶠ t in atTop, k t≤t) :
    Tendsto (fun t => (distance (N t) t (k t)-leastBill (N t) t (k t))/
      ((N t:ℝ)^2*width t)) atTop (𝓝 0) := by
  obtain ⟨L,v,_,l,_⟩ := central_unconditional
  have a : 0≤L := by linarith
  have f := (p.prefix_price a l h).sub (p.least_price a l h)
  rw [sub_zero] at f
  apply f.congr'
  filter_upwards with t
  rw [← sub_div,sub_sub_sub_cancel_right,← sub_div,div_div]

end CollatzAnalysis.Table
