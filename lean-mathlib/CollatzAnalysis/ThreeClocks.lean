import CollatzAnalysis.PowerClocks
import CollatzAnalysis.ArrivalLaw

/-!
# The same entries observed in three different ways

Under a power weight, take the share contributed by first
discoveries up to an intermediate column. If both sides
of the split grow without bound, the answer is one below
power one, the time fraction at one, and zero above one.
-/

namespace CollatzAnalysis.Powers

open Collatz Table Finset Filter Topology

theorem periods_upper {p : ℝ} (hp : 0≤p) (b t : ℕ) :
    total p (b*2^t) t ≤ scale p (b*2^t) * ∑ i ∈ range (t+1), factor p ^ i := by
  induction t generalizing b with
  | zero => simpa using at_start hp b
  | succ t ih =>
    have e := ih (b*2)
    rw [show b*2*2^t=b*2^(t+1) by ring] at e
    rw [sum_range_succ,mul_add]
    exact (add_column hp (le_refl (b*2^(t+1)))).trans (add_le_add e le_rfl)

theorem square_sum {t : ℕ} (e : 0<t) :
    (10:ℝ)^t/50 ≤ total 2 (2^t) t ∧ total 2 (2^t) t ≤ 5*10^t := by
  have x := scale_step 2 1 t
  norm_num [scale,Real.rpow_two] at x
  have s : scale 2 (2^t) * factor 2^t = 10^t := by simpa [scale,Real.rpow_two] using x
  constructor
  · cases t with
    | zero => omega
    | succ t =>
      have q := whole_lower (by norm_num : (1:ℝ)≤2) 1 t
      norm_num only [one_mul,Real.rpow_two] at q
      linarith
  · have u := periods_upper (by norm_num : (0:ℝ)≤2) 1 t
    simp only [one_mul] at u
    refine u.trans ?_
    have q := mul_le_mul_of_nonneg_left
      (large_geometric (above (show (1:ℝ)<2 by norm_num)) t) (scale_nn 2 (2^t))
    rw [← s,square_factor]
    rw [square_factor] at q
    exact q.trans_eq (by ring)

variable {N k : ℕ → ℕ} {p a : ℝ}

theorem complete (n : ∀ᶠ t in atTop, 2^t≤N t) : Fits N where
  pos := by
    filter_upwards [n] with t u
    exact lt_of_lt_of_le (by positivity) u
  small := by
    apply squeeze_zero' _ _ dyadic.small
    · filter_upwards with t
      exact div_nonneg (by positivity) (mul_nonneg (by positivity) (Visits.width_pos t).le)
    filter_upwards [n] with t u
    apply div_le_div_of_nonneg_left (by positivity)
      (mul_pos (by positivity) (Visits.width_pos t))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) (Visits.width_pos t).le

theorem full_size (n : ∀ᶠ t in atTop, 2^t≤N t) : ∀ᶠ t in atTop, 2≤N t := by
  filter_upwards [n,eventually_ge_atTop (1:ℕ)] with t u w
  exact (Nat.pow_le_pow_right (by decide : 0<2) w).trans u

theorem first_columns (n : ∀ᶠ t in atTop, 2^t≤N t) (l : ∀ᶠ t in atTop, k t ≤ t)
    (s : Tendsto k atTop atTop) (a₀ : 0≤p) (a₁ : p<1) :
    Tendsto (fun t => total p (N t) (k t) / total p (N t) t) atTop (𝓝 1) := by
  obtain ⟨C,r,_,v,u,e⟩ := light_clock a₀ a₁
  have x := (tendsto_pow_atTop_nhds_zero_of_lt_one v.le u).comp s
  have y := x.const_mul C
  rw [mul_zero] at y
  have z := (tendsto_const_nhds (x:=(1:ℝ))).sub y
  rw [sub_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' z tendsto_const_nhds ?_ ?_
  · filter_upwards [n,full_size n,l] with t f g h
    exact sub_le_comm.mp (e g f h)
  · filter_upwards [full_size n,l] with t g h
    exact (div_le_one (total_pos t a₀ g)).mpr (total_mono p le_rfl h)

theorem last_columns (n : ∀ᶠ t in atTop, 2^t≤N t) (l : ∀ᶠ t in atTop, k t ≤ t)
    (s : Tendsto (fun t => t-k t) atTop atTop) (u : 1<p) :
    Tendsto (fun t => total p (N t) (k t) / total p (N t) t) atTop (𝓝 0) := by
  have x := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (positive p).le)
    (inv_lt_one_of_one_lt₀ (above u))).comp s
  have y := x.const_mul (small p * large p)
  rw [mul_zero] at y
  refine squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (mass_nn ..) (mass_nn ..)) ?_ y
  filter_upwards [n,full_size n,l] with t f g h
  exact (heavy_clock u g f h).2

theorem three_clocks (n : ∀ᶠ t in atTop, 2^t≤N t) (l : ∀ᶠ t in atTop, k t ≤ t)
    (s : Tendsto k atTop atTop) (u : Tendsto (fun t => t-k t) atTop atTop)
    (f : Tendsto (fun t => (k t:ℝ)/t) atTop (𝓝 a)) (a₀ : 0≤p) :
    Tendsto (fun t => total p (N t) (k t) / total p (N t) t) atTop
      (𝓝 (if p<1 then 1 else if p=1 then a else 0)) := by
  split
  · exact first_columns n l s a₀ ‹_›
  split
  · subst p
    simpa only [total,mass,Real.rpow_one,heightSum,Nat.cast_sum] using (complete n).broad.discovery l s f
  exact last_columns n l u (by order)

end CollatzAnalysis.Powers
