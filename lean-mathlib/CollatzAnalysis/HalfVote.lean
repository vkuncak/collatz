import CollatzAnalysis.TimeVote

/-!
# The best forecast using the discovery time alone

In each column the forecast either accepts every newly
discovered value or rejects all of them. We allow it to see
the entire table before choosing. Uniformly over these choices
the fraction of the total sum on which it differs from the
moving integer test tends to one half.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset

noncomputable def centerCost (K : ℝ) (i : ℕ) :=
  |added i-speed*K| + |predicted K (fun j => speed*(j+1:ℕ)) i-speed*K/2|

theorem center_zero {K : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (centerCost K) atTop (𝓝 0) := by
  have e : Tendsto (fun i : ℕ => (speed*(i+1:ℕ)-speed*i)/width i) atTop (𝓝 0) := by
    apply (width_top.const_div_atTop speed).congr
    intro i
    push_cast
    ring
  have a : Tendsto (predicted K (fun j => speed*(j+1:ℕ))) atTop (𝓝 (speed*K/2)) := by
    have b := ((binomial_midpoint id _ tendsto_id e).const_sub 1).const_mul (speed*K)
    rwa [show speed*K*(1-1/2) = speed*K/2 by ring] at b
  unfold centerCost
  simpa only [sub_self,abs_zero,zero_add] using
    (((added_limit l).sub_const (speed*K)).abs.add ((a.sub_const (speed*K/2)).abs))

theorem vote_error (K : ℝ) {N : ℕ} (p : 0<N) (i : ℕ) (v : Bool) :
    |(if v then freshTotal N i - movingStep N i else movingStep N i)/(N:ℝ)^2-speed*K/2|
      ≤ 2*bill N (i+1)+|residual K N i (speed*(i+1:ℕ))|+centerCost K i := by
  have h := abs_le.mp (fresh_total_error p i)
  have z := (abs_nonneg _).trans (fresh_total_error p i)
  have a := abs_le.mp (le_refl |residual K N i (speed*(i+1:ℕ))|)
  have b := abs_le.mp (le_refl |added i-speed*K|)
  have c := abs_le.mp (le_refl |predicted K (fun j => speed*(j+1:ℕ)) i-speed*K/2|)
  simp only [centerCost,residual,predicted,movingStep] at a c ⊢
  rw [abs_le]
  split <;> (try rw [sub_div]) <;> constructor <;> linarith only [h,z,a,b,c]

noncomputable def forecastCost (K : ℝ) (N t : ℕ) :=
  1 + 4*bill N t + allError K N t + ∑ i ∈ range t, centerCost K i

theorem forecast_error (K : ℝ) {N : ℕ} (p : 0<N) (t : ℕ) (v : ℕ → Bool) :
    |mismatch (forecast N v t) (moving N t)/(N:ℝ)^2-t*(speed*K/2)| ≤ forecastCost K N t := by
  have u : |(if v 0 then 0 else (heightSum N 0:ℝ))/(N:ℝ)^2| ≤ 1 := by
    split
    · norm_num
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (initial_bound N)
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=range t)
    fun i _ => vote_error K p i (v (i+1)))
  rw [Finset.sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  rw [vote_miss,add_div,Finset.sum_div,add_sub_assoc]
  apply (abs_add_le _ _).trans
  have q := moving_bound K p t (fun j => speed*(j+1:ℕ))
  unfold forecastCost
  linarith only [u,h,q,bill_sum N t]

variable {N : ℕ → ℕ}

theorem Broad.forecastCost_small (p : Broad N) {K : ℝ}
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun t => forecastCost K (N t) t/t) atTop (𝓝 0) := by
  have h := (((tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).add
    p.cost).add (p.budget l)).add (center_zero l).cesaro
  simp only [zero_add] at h
  apply h.congr
  intro t
  simp only [forecastCost,div_eq_inv_mul,mul_add]

theorem Broad.every_forecast (p : Broad N) (v : ℕ → ℕ → Bool) :
    Tendsto (fun t => mismatch (forecast (N t) (v t) t) (Table.moving (N t) t) /
      heightSum (N t) t) atTop (𝓝 (1/2)) := by
  obtain ⟨L,h,_,l,_⟩ := Tilt.positive_tails
  have z := mul_pos speed_pos (show 0<L by linarith)
  have a : Tendsto (fun t => mismatch (forecast (N t) (v t) t) (Table.moving (N t) t) /
      ((N t:ℝ)^2*t)-speed*L/2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (p.forecastCost_small l)
    filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t b u
    have d := div_le_div_of_nonneg_right (forecast_error L b t (v t)) (Nat.cast_nonneg t)
    have e (x : ℝ) : |x|/t = |x/t| := by
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) t)]
    rw [e,sub_div,mul_div_cancel_left₀ _ (by positivity : (t:ℝ)≠0)] at d
    rw [Real.norm_eq_abs,← div_div]
    exact d
  have r := (tendsto_sub_nhds_zero_iff.mp a).div (p.total l) z.ne'
  rw [show speed*L/2/(speed*L) = 1/2 by
    rw [div_right_comm,div_self z.ne']] at r
  apply r.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t g u
  rw [Pi.div_apply,div_div_div_cancel_right₀ (show (N t:ℝ)^2*t≠0 by positivity)]

end CollatzAnalysis.Table
