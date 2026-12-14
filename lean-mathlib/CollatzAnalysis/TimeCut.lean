import CollatzAnalysis.CrossBound

/-!
# Height identifies a first-arrival prefix

For $k\le t$ compare the set at time $k$ to the full table
restricted to $y<N\exp(\gamma k)$. We measure their disagreement
by summing the values appearing in exactly one of the two sets.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset

def fixedCut (N t k : ℕ) :=
  (destinations N t).filter fun y => 16^k*y^4 < 27^k*N^4

noncomputable def tally (s : Finset ℕ) := ∑ y ∈ s, (y:ℝ)

noncomputable def mismatch (a b : Finset ℕ) := tally (a \ b) + tally (b \ a)

theorem tally_nonneg (a : Finset ℕ) : 0 ≤ tally a := by
  unfold tally
  positivity

theorem tally_mono {a b : Finset ℕ} (p : a ⊆ b) : tally a ≤ tally b :=
  sum_le_sum_of_subset_of_nonneg p (fun _ _ _ => Nat.cast_nonneg _)

theorem inter_sub (a b : Finset ℕ) : tally (a \ b) = tally a - tally (a ∩ b) := by
  have e : a \ (a ∩ b) = a \ b := by
    ext y
    simp only [Finset.mem_sdiff,mem_inter]
    tauto
  rw [← e,tally,tally,tally,sum_sdiff_eq_sub inter_subset_left]

theorem mismatch_eq (a b : Finset ℕ) :
    mismatch a b = tally a + tally b - 2*tally (a ∩ b) := by
  rw [mismatch,inter_sub,inter_sub,inter_comm b]
  ring

theorem mismatch_nn (a b : Finset ℕ) : 0 ≤ mismatch a b :=
  add_nonneg (tally_nonneg _) (tally_nonneg _)

theorem mismatch_triangle (a b c : Finset ℕ) :
    mismatch a c ≤ mismatch a b + mismatch b c := by
  have h (s u v : Finset ℕ) : tally (s \ v) ≤ tally (s \ u) + tally (u \ v) := by
    have sub : s \ v ⊆ (s \ u) ∪ (u \ v) := by
      intro y
      simp only [Finset.mem_sdiff,mem_union]
      tauto
    apply (tally_mono sub).trans_eq
    apply sum_union
    rw [disjoint_left]
    simp only [Finset.mem_sdiff]
    tauto
  unfold mismatch
  linarith only [h a b c,h c b a]

theorem tally_table (N t : ℕ) : tally (destinations N t) = heightSum N t := by
  rw [tally,heightSum,Nat.cast_sum]

theorem tally_fixed (N t k : ℕ) :
    tally (fixedCut N t k) = lowerSum N t (speed*k) := by
  simp only [tally,fixedCut,sum_filter,lowerSum,own_cut]

theorem table_increasing (N : ℕ) : Monotone (destinations N) :=
  monotone_nat_of_le_succ (table_sub N)

theorem fixed_inter (N : ℕ) {k t : ℕ} (e : k ≤ t) :
    destinations N k ∩ fixedCut N t k = fixedCut N k k := by
  ext y
  simp only [mem_inter,fixedCut,mem_filter]
  exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,table_increasing N e a.1,a.2⟩⟩

noncomputable def distance (N t k : ℕ) := mismatch (destinations N k) (fixedCut N t k)

theorem distance_eq (N : ℕ) {k t : ℕ} (e : k ≤ t) :
    distance N t k = (heightSum N k:ℝ) + lowerSum N t (speed*k) -
      2*lowerSum N k (speed*k) := by
  rw [distance,mismatch_eq,fixed_inter N e,tally_table,tally_fixed,tally_fixed]

theorem distance_bound {N k t : ℕ} (p : 0<N) (e : k ≤ t) :
    distance N t k / (N:ℝ)^2 ≤
      8*added 0*allowance*width t + 4*bill N t := by
  have a := (bill_full p k).trans (bill_mono N e)
  have b := (bill_part p k (speed*k)).trans (bill_mono N e)
  have c := bill_part p t (speed*k)
  have d := early_model e
  have f := late_model e
  rw [reserve_zero] at d f
  rw [abs_le] at a b c
  rw [distance_eq _ e,sub_div,add_div,mul_div_assoc]
  linarith only [a,b,c,d,f,split_weight (speed*k) k]

theorem width_ratio : Tendsto (fun t : ℕ => width t/t) atTop (𝓝 0) := by
  have h := ((tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).const_add 1).mul
    (width_top.const_div_atTop 1)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t p
  have b := width_pos t
  field_simp
  linarith [width_sq t]

variable {N k : ℕ → ℕ} {a : ℝ}

theorem Broad.close (p : Broad N) (le : ∀ᶠ t in atTop, k t ≤ t) :
    Tendsto (fun t => distance (N t) t (k t) / heightSum (N t) t) atTop (𝓝 0) := by
  obtain ⟨L,h,_,l,_⟩ := Tilt.positive_tails
  have z := mul_pos speed_pos (show 0<L by linarith)
  have d : Tendsto (fun t => distance (N t) t (k t)/((N t:ℝ)^2*t)) atTop (𝓝 0) := by
    have v := (width_ratio.const_mul (8*added 0*allowance)).add p.cost
    rw [mul_zero,zero_add] at v
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    · exact Eventually.of_forall fun t => div_nonneg (mismatch_nn ..) (by positivity)
    filter_upwards [p.pos,le] with t b r
    rw [← div_div,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (distance_bound b r) (by positivity)
  have f := d.div (p.total l) z.ne'
  rw [zero_div] at f
  apply f.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t g r
  rw [Pi.div_apply,div_div_div_cancel_right₀ (show (N t:ℝ)^2*t≠0 by positivity)]

theorem mismatch_mass (a b : Finset ℕ) : |tally a-tally b| ≤ mismatch a b := by
  rw [abs_le,mismatch_eq]
  constructor <;> linarith [tally_mono (inter_subset_left (s₁:=a) (s₂:=b)),
    tally_mono (inter_subset_right (s₁:=a) (s₂:=b))]

theorem Broad.fixed (p : Broad N) (le : ∀ᶠ t in atTop, k t≤t) (top : Tendsto k atTop atTop)
    (frac : Tendsto (fun t => (k t:ℝ)/t) atTop (𝓝 a)) :
    Tendsto (fun t => tally (fixedCut (N t) t (k t)) / heightSum (N t) t)
      atTop (𝓝 a) := by
  have h : Tendsto (fun t => (heightSum (N t) (k t):ℝ)/heightSum (N t) t -
      tally (fixedCut (N t) t (k t))/heightSum (N t) t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (p.close le)
    filter_upwards with t
    rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (heightSum (N t) t)),
      ← tally_table (N t) (k t)]
    exact div_le_div_of_nonneg_right (mismatch_mass ..) (by positivity)
  simpa only [sub_sub_cancel,sub_zero] using (p.discovery le top frac).sub h

end CollatzAnalysis.Table
