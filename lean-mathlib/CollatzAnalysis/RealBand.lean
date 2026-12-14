import CollatzAnalysis.NarrowBand
import CollatzAnalysis.BlurWidth

/-!
# Adding comparison errors at a real height

Translate the square decay estimate from distance in score
to distance in time. The desired time need not be integral or
within the table. Sum over all deadlines with the same height
in each row of the estimate. Between rows the height may
change arbitrarily.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits

noncomputable def nearestTime (x : ℝ) := ⌊x/speed⌋₊

theorem time_gap (i : ℕ) (x : ℝ) :
    (speed*gapSteps (nearestTime x) i)^2 ≤
      2*(x-speed*i)^2 + 2*speed^2 := by
  have p := speed_pos
  have a : gapSteps (nearestTime x) i = nearestTime x - i + (i-nearestTime x) := rfl
  have b : speed*gapSteps (nearestTime x) i ≤ |x-speed*i|+speed := by
    rw [a]
    have d := le_abs_self (x-speed*i)
    have e := neg_le_abs (x-speed*i)
    rcases le_total i (nearestTime x) with h|h
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
      by_cases g : 0≤x
      · have v := Nat.floor_le (div_nonneg g p.le)
        have k := (le_div_iff₀ p).mp v
        unfold nearestTime
        linarith
      have v : nearestTime x=0 := Nat.floor_eq_zero.mpr
        ((div_lt_one p).mpr (by linarith))
      rw [v,Nat.cast_zero]
      linarith [mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) i),abs_nonneg (x-speed*i)]
    rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    have v := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (x/speed))
    unfold nearestTime
    linarith
  have c := pow_le_pow_left₀ (by positivity) b 2
  nlinarith [sq_nonneg (|x-speed*i|-speed),sq_abs (x-speed*i)]

theorem real_band {x r : ℕ → ℝ} {e : ℕ → ℝ → ℝ} {A C : ℝ}
    (p : 0≤A) (q : 0≤C) (nn : ∀ i, 0≤r i)
    (lim : Tendsto r atTop (𝓝 0))
    (near : ∀ i y, |e i y|≤r i)
    (cap : ∀ i y, |e i y|≤A)
    (far : ∀ i y, (y-speed*i)^2*|e i y| ≤ C*width i^2) :
    Tendsto (fun t => (∑ i ∈ range t, |e i (x t)|)/width t) atTop (𝓝 0) := by
  have a := speed_pos
  apply narrow_band (k:=fun t => nearestTime (x t)) (C:=(2*C+2*A*speed^2)/speed^2)
    (by positivity) nn lim (fun t i _ => ⟨abs_nonneg _,near ..⟩)
  intro t i h
  have b := mul_le_mul_of_nonneg_right (time_gap i (x t)) (abs_nonneg (e i (x t)))
  have d := mul_le_mul_of_nonneg_left (cap i (x t)) (sq_nonneg speed)
  have v := far i (x t)
  have u := mul_le_mul_of_nonneg_left (show (i:ℝ)≤t by exact_mod_cast h.le) q
  rw [width_sq] at v ⊢
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [b,d,v,u,mul_nonneg (mul_nonneg p (sq_nonneg speed))
    (Nat.cast_nonneg (α:=ℝ) t)]

/-!
## The two inverse profiles and the actual count

The limiting profile at the requested height is multiplied by
the tail of the walk. The error goes to zero uniformly in the
height. After summing in time, the total absolute error is still
small on the square-root scale.
-/

variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {K : ℝ}

noncomputable def profileGap (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (t : ℕ) (x : ℝ) :=
  f t x - g x * bin t x

theorem gap_cap (p : Front f g) (t : ℕ) (x : ℝ) :
    |profileGap f g t x| ≤ 1 := by
  have nn := (p.range t x).1.trans (p.le_limit t x)
  rw [profileGap,abs_le]
  constructor
  · linarith [p.range t x,p.limit_le x,mul_le_of_le_one_right nn (bin_cap t x)]
  linarith [p.range t x,mul_nonneg nn (bin_nonneg t x)]

theorem gap_far (p : Front f g) (t : ℕ) (x : ℝ) :
    (x-speed*t)^2*|profileGap f g t x| ≤ (4*spread+32)*width t^2 := by
  rw [width_sq]
  have v := spread_pos
  rcases lt_trichotomy x (speed*t) with h|h|h
  · have a := p.cold (sub_pos.mpr h) le_rfl
    rw [outside, le_div_iff₀ (by have := sub_pos.mpr h;positivity)] at a
    rw [profileGap,sub_sq_comm,mul_comm]
    exact a
  · rw [h,sub_self,zero_pow (by decide : 2≠0),zero_mul]
    positivity
  have a := (p.above h).trans (outside_short le_rfl (sub_pos.mpr h) le_rfl)
  have b := (bin_far h).trans (outside_short le_rfl (sub_pos.mpr h) le_rfl)
  have nn := (p.range t x).1.trans (p.le_limit t x)
  rw [mul_comm,← le_div_iff₀ (by have := sub_pos.mpr h;positivity)]
  rw [profileGap,abs_le]
  unfold outside at a b
  constructor
  · linarith [p.range t x,mul_le_of_le_one_left (bin_nonneg t x) (p.limit_le x)]
  linarith [mul_nonneg nn (bin_nonneg t x)]

noncomputable def widestGap (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (t : ℕ) :=
  ⨆ x : ℝ, |profileGap f g t x|

theorem widest_bound (p : Front f g) (t : ℕ) (x : ℝ) :
    |profileGap f g t x| ≤ widestGap f g t := by
  have b : BddAbove (Set.range fun y => |profileGap f g t y|) := by
    refine ⟨1,?_⟩
    rintro _ ⟨y,rfl⟩
    exact gap_cap p t y
  exact le_ciSup b x

theorem profile_sum (p : Front f g) (l : Tendsto g atTop (𝓝 K)) (x : ℕ → ℝ) :
    Tendsto (fun t => (∑ i ∈ range t, |f i (x t)-g (x t)*bin i (x t)|)/width t)
      atTop (𝓝 0) := by
  have nn (i : ℕ) := (abs_nonneg _).trans (widest_bound p i 0)
  have d : Tendsto (widestGap f g) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε h
    filter_upwards [p.uniform l (half_pos h)] with t a
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (nn t)]
    exact (ciSup_le (fun y => (a y).le)).trans_lt (half_lt_self h)
  exact real_band (x:=x) (e:=profileGap f g) zero_le_one
    (by have := spread_pos;positivity : 0≤4*spread+32) nn d (widest_bound p)
    (gap_cap p) (gap_far p)

theorem all_profiles {ε : ℝ} (e : 0<ε) :
    ∀ᶠ t in atTop, ∀ x : ℝ,
      |area t x-scaled x*bin t x|<ε ∧ |roots t x-rootLimit x*bin t x|<ε := by
  obtain ⟨_,_,_,l,_⟩ := central_unconditional
  filter_upwards [area_front.uniform (l.comp tendsto_exp_atTop) e,
      roots_front.uniform ((multiplier_limit l).comp tendsto_exp_atTop) e] with t a b x
  exact ⟨a x,b x⟩

theorem Fits.all_heights {N : ℕ → ℕ} (p : Fits N) {ε : ℝ} (e : 0<ε) :
    ∀ᶠ t in atTop, ∀ x : ℝ, |scaledCount (N t) t x - scaled x*bin t x|<ε := by
  have h := (p.small.const_mul 120).add (p.extra.const_mul 5)
  rw [mul_zero,mul_zero,add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (half_pos e)),p.pos,all_profiles (half_pos e)]
    with t a b q x
  have u := abs_le.mp (finite_count b (exp_pos x).le t)
  have v := abs_lt.mp (q x).1
  unfold area at v
  unfold width at a
  rw [abs_lt,scaledCount]
  constructor <;> linarith only [u,a,v]

end CollatzAnalysis.Table
