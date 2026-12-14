import CollatzAnalysis.CenterRamp
import CollatzAnalysis.GroupMeans

/-!
# Mean of the high values at the central height

At $X=N e^{\gamma t}$, divide the sum of all distinct values
at least $X$ by their count and by $X$. The result is the
mean height in units of the cutoff. The small tail constant
$K$ cancels. The answer depends only on the central binomial
probability and the step size $\log 3$.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits

noncomputable def heightUnits (N t : ℕ) :=
  upperSum N t (speed*t) / ((N:ℝ)*exp (speed*t)*count N t (exp (speed*t)))

theorem end_distance (N t : ℕ) :
    distance N t t = upperSum N t (speed*t) := by
  rw [distance_eq N le_rfl,sum_parts]
  ring

variable {N : ℕ → ℕ} {K L : ℝ}

theorem Fits.center_count (p : Fits N)
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun t => scaledCount (N t) t (speed*t)) atTop (𝓝 (K/2)) := by
  apply table_midpoint p l
  simp

theorem Fits.center_sum (p : Fits N) (a : 0≤K)
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) (m : Tendsto Near.peak atTop (𝓝 L)) :
    Tendsto (fun t => upperSum (N t) t (speed*t) / (N t:ℝ)^2 / width t)
      atTop (𝓝 (K*scaleAt L)) := by
  have u := p.prefix_price (k:=id) a l (Eventually.of_forall fun _ => le_rfl)
  have v := u.add ((center_ramp m).const_mul K)
  rw [zero_add] at v
  apply v.congr'
  filter_upwards with t
  rw [id_eq,end_distance,price]
  ring

theorem Fits.center_mean (p : Fits N) (m : Tendsto Near.peak atTop (𝓝 L)) :
    Tendsto (fun t => heightUnits (N t) t / width t) atTop (𝓝 (2*scaleAt L)) := by
  obtain ⟨Q,v,_,l,_⟩ := central_unconditional
  have a : 0<Q := by linarith
  have h := (p.center_sum a.le l m).div (p.center_count l) (by positivity)
  rw [show Q*scaleAt L/(Q/2)=2*scaleAt L by field_simp] at h
  apply h.congr'
  filter_upwards [p.pos] with t b
  rw [Pi.div_apply,div_right_comm _ (width t),scaledCount,heightUnits]
  congr 1
  rw [div_div]
  congr 1
  field_simp

theorem extra_starts : Fits (fun t => 2^(2*t)) where
  pos := Eventually.of_forall (fun _ => by positivity)
  small := by
    apply squeeze_zero _ _ dyadic.small
    · intro t
      have := width_pos t
      positivity
    intro t
    have := width_pos t
    gcongr
    omega

theorem early_units (n : ℕ) :
    heightUnits (2^(2*(4*n))) (4*n) = groupMean n (over 1 n (4*n)) := by
  rw [show 2*(4*n)=8*n by omega,eight_start,heightUnits,groupMean,upperSum,count,
    halfway_cut,over,one_mul,tally,sum_filter]

theorem early_factor (m : Tendsto Near.peak atTop (𝓝 L)) :
    Tendsto (fun n => groupMean n (over 1 n (4*n))/width n)
      atTop (𝓝 (3*log 3/2*L)) := by
  have h : Tendsto (fun n : ℕ => ((4*n:ℕ):ℝ)/n) atTop (𝓝 4) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
    push_cast
    field_simp
  have r := ((extra_starts.center_mean m).comp four_top).mul
    (width_fraction (k:=fun n => 4*n) h)
  have s : √(4:ℝ)=2 := by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num
  rw [s,show 2*scaleAt L*2=3*log 3/2*L by unfold scaleAt;ring] at r
  apply r.congr'
  filter_upwards with n
  rw [Function.comp_apply,early_units]
  have := width_pos (4*n)
  have := width_pos n
  field_simp

theorem early_exact :
    Tendsto (fun n : ℕ => groupMean n (over 1 n (4*n)) /
        (n * Visits.mass (4*n) (3*n))) atTop (𝓝 (3*log 3/2)) := by
  obtain ⟨L,p,m⟩ := Near.peak_tends
  have d : Tendsto (fun n : ℕ => n*Visits.mass (4*n) (3*n)/width n) atTop (𝓝 L) := by
    have h := time_fraction.mul m
    rw [one_mul] at h
    apply h.congr'
    filter_upwards with n
    unfold Near.peak
    have := width_pos n
    field_simp
  have q := (early_factor m).div d p.ne'
  rw [mul_div_cancel_right₀ _ p.ne'] at q
  apply q.congr'
  filter_upwards with n
  rw [Pi.div_apply,div_div_div_cancel_right₀ (width_pos _).ne']

end CollatzAnalysis.Table
