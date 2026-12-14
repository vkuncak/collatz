import CollatzAnalysis.HeightMass

/-!
# How many values carry the height?

At each positive log height $bt$ below the transition, the
values at or above it are an asymptotically vanishing fraction
of all different values. Yet they carry a proportion
$1-b/\gamma$ of the sum. Their conditional mean, divided by
the threshold times the deadline, tends to $\gamma-b$.

The count includes the initial interval. In particular the
cardinality is positive whenever the starting cutoff is positive.
-/

namespace CollatzAnalysis.Table

open Collatz Collatz.FirstRows Real Finset Filter Topology Visits

theorem count_one (N t : ℕ) :
    (destinations N t).card = count N t 1 + N := by
  have e : (destinations N t).filter (fun x : ℕ => ¬ ((N:ℝ)*1 ≤ x)) = range N := by
    ext x
    simp only [mem_filter,mul_one,Nat.cast_le,not_le,mem_range,and_iff_right_iff_imp]
    intro h
    rw [destinations,List.mem_toFinset,all_seen]
    exact ⟨x,0,h,Nat.zero_le _,rfl⟩
  have k := card_filter_add_card_filter_not (s:=destinations N t) (fun x : ℕ => (N:ℝ)*1≤x)
  rw [e,card_range] at k
  exact k.symm

variable {N : ℕ → ℕ} {K b : ℝ}

theorem Fits.size (p : Fits N) :
    Tendsto (fun t => (destinations (N t) t).card / (N t:ℝ)) atTop (𝓝 whole.limit) := by
  have h := (p.error (fun _ => 0)).add whole.coeff_tendsto
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [p.pos] with t a
  rw [scaledCount,area,exp_zero,one_mul,one_mul,count_one,Nat.cast_add,add_div,
    div_self (by positivity)]
  linarith [excess_base (le_refl (1:ℝ)) t]

theorem Fits.mean (p : Fits N) (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun t : ℕ =>
      (heightSum (N t) t:ℝ) / (destinations (N t) t).card / (N t*t:ℝ))
      atTop (𝓝 (speed*K/whole.limit)) := by
  have a := (p.sum_limit l).div p.size (by linarith [constant_bound.1])
  apply a.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t h u
  have k : 0 < (destinations (N t) t).card := by rw [count_one];omega
  rw [Pi.div_apply]
  field_simp

theorem scaled_below (p : Fits N) (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    (h : 0<b) (e : b<speed) :
    Tendsto (fun t : ℕ => scaledCount (N t) t (b*t)) atTop (𝓝 K) := by
  apply p.below l (tendsto_natCast_atTop_atTop.const_mul_atTop h)
  apply tendsto_atTop_mono' _ _ shortPart_large
  filter_upwards [buffer_clear e] with t u
  apply div_le_div_of_nonneg_right _ (width_pos t).le
  change buffer t ≤ speed*t-b*t
  linarith [buffer_pos t]

theorem Fits.few (p : Fits N) (h : 0<b) :
    Tendsto (fun t : ℕ =>
      (count (N t) t (exp (b*t)):ℝ)/(destinations (N t) t).card) atTop (𝓝 0) := by
  have top : Tendsto (fun t : ℕ => exp (b*t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h)
  have a : Tendsto (fun t : ℕ => (count (N t) t (exp (b*t)):ℝ)/(N t)) atTop (𝓝 0) := by
    have v := (p.error (fun t => b*t)).add_const 1
    apply squeeze_zero _ _ (v.div_atTop top)
    · exact fun t => by positivity
    intro t
    rw [le_div_iff₀ (exp_pos _),mul_comm]
    change scaledCount _ _ _ ≤ _
    linarith [(area_front.range t (b*t)).2]
  have q := a.div p.size (by linarith [constant_bound.1])
  rw [zero_div] at q
  apply q.congr'
  filter_upwards [p.pos] with t u
  rw [Pi.div_apply, div_div_div_cancel_right₀ (by positivity : (N t:ℝ)≠0)]

noncomputable def upperSum (N t : ℕ) (x : ℝ) :=
  ∑ y ∈ destinations N t, if N*exp x ≤ (y:ℝ) then (y:ℝ) else 0

theorem sum_parts (N t : ℕ) (x : ℝ) :
    upperSum N t x = (heightSum N t:ℝ) - lowerSum N t x := by
  rw [eq_sub_iff_add_eq,upperSum,lowerSum,heightSum,Nat.cast_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split_ifs <;> grind

theorem Fits.upper_mean (p : Fits N) (h : 0<b) (e : b<speed) :
    Tendsto (fun t : ℕ =>
      upperSum (N t) t (b*t) / (count (N t) t (exp (b*t)):ℝ) / (N t*exp (b*t)*t))
      atTop (𝓝 (speed-b)) := by
  obtain ⟨L,a,_,l,_⟩ := Tilt.positive_tails
  have m : 0<L := by linarith
  have v := (p.sum_limit l).sub (p.lower_limit l h.le)
  have q := v.div (scaled_below p l h e) m.ne'
  rw [min_eq_left e.le,← sub_mul,mul_div_cancel_right₀ _ m.ne'] at q
  apply q.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t u d
  rw [Pi.div_apply,scaledCount,sum_parts,← sub_div]
  by_cases c : (count (N t) t (exp (b*t)):ℝ) = 0
  · rw [c]; simp
  field_simp

end CollatzAnalysis.Table
