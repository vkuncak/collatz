import CollatzAnalysis.LayerLaw

/-!
# A different height at each first arrival

The finite errors for new layers add in geometric progression.
This gives a uniform estimate even when the requested height
depends on the discovery time. The sum of absolute errors is
controlled, so there is no requirement that errors at different
times cancel. In particular the comparison still holds if we
select any subset of discovery times.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset

noncomputable def deviation (t : ℕ) :=
  ⨆ x : ℝ, |sliceGain underStock t x - added t * (1-bin t x)|

theorem deviation_le (t : ℕ) (x : ℝ) :
    |sliceGain underStock t x - added t * (1-bin t x)| ≤ deviation t := by
  have h : BddAbove (Set.range (fun y => |sliceGain underStock t y - added t * (1-bin t y)|)) := by
    refine ⟨loss 0 t,?_⟩
    rintro _ ⟨y,rfl⟩
    exact layer_bound (Nat.zero_le _) _
  exact le_ciSup h x

theorem deviation_zero : Tendsto deviation atTop (𝓝 0) := by
  obtain ⟨K,_,_,l,_⟩ := Tilt.positive_tails
  rw [Metric.tendsto_nhds]
  intro ε p
  filter_upwards [layer_uniform l (half_pos p)] with t h
  have b := (abs_nonneg _).trans (deviation_le t 0)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg b]
  exact (ciSup_le (fun x => (h x).le)).trans_lt (half_lt_self p)

noncomputable def spreadError (K : ℝ) (t : ℕ) := deviation t + |added t-speed*K|

theorem spread_zero {K : ℝ} (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (spreadError K) atTop (𝓝 0) := by
  unfold spreadError
  simpa only [sub_self,abs_zero,add_zero] using
    deviation_zero.add (((added_limit l).sub_const (speed*K)).abs)

theorem bill_sum (N t : ℕ) : ∑ i ∈ range t, 2*bill N (i+1) ≤ 4*bill N t := by
  have step (i : ℕ) : 2*bill N i ≤ bill N (i+1) := by
    unfold bill
    rw [pow_succ (2:ℝ) i,Nat.cast_add,Nat.cast_one]
    have u : 0 ≤ (2:ℝ)^i/N^2 := by positivity
    simp only [div_eq_mul_inv] at u ⊢
    linarith
  induction t with
  | zero =>
    rw [sum_range_zero,bill]
    positivity
  | succ t ih =>
    rw [sum_range_succ]
    linarith [step t]

noncomputable def residual (K : ℝ) (N i : ℕ) (x : ℝ) :=
  freshBelow N i x / (N:ℝ)^2 - speed*K*(1-bin i x)

theorem residual_bound (K : ℝ) {N : ℕ} (p : 0<N) (i : ℕ) (x : ℝ) :
    |residual K N i x| ≤ 2*bill N (i+1) + spreadError K i := by
  have b := abs_le.mp (fresh_below_error p i x)
  have c := abs_le.mp (deviation_le i x)
  have d := mul_le_of_le_one_right (abs_nonneg (added i-speed*K))
    (show 1-bin i x ≤ 1 by linarith [bin_nonneg i x])
  have e := sub_nonneg.mpr (bin_cap i x)
  rw [← abs_of_nonneg e,← abs_mul,abs_le] at d
  rw [residual,spreadError,abs_le]
  constructor <;> linarith

noncomputable def allError (K : ℝ) (N t : ℕ) := 4*bill N t + ∑ i ∈ range t, spreadError K i

theorem moving_bound (K : ℝ) {N : ℕ} (p : 0<N) (t : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range t, |residual K N i (x i)| ≤ allError K N t := by
  apply (sum_le_sum (s:=range t) (fun i _ => residual_bound K p i (x i))).trans
  rw [sum_add_distrib,allError]
  exact add_le_add (bill_sum ..) le_rfl

/-!
## The range of starting intervals

A sufficient condition on $N=N(t)$ is $2^t=o(tN)$. The earlier result
for counts uses $2^t=o(\sqrt{t+1}\,N)$, which also suffices here.
-/

structure Broad (N : ℕ → ℕ) : Prop where
  pos : ∀ᶠ t in atTop, 0<N t
  small : Tendsto (fun t => (2:ℝ)^t / ((N t:ℝ)*t)) atTop (𝓝 0)

variable {N : ℕ → ℕ} {K : ℝ}

theorem Fits.broad (p : Fits N) : Broad N := by
  refine ⟨p.pos,?_⟩
  have h := p.small.const_mul 2
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t l k
  have v : width t ≤ 2*t := by
    have r : 1 ≤ (t:ℝ) := by exact_mod_cast k
    apply le_of_sq_le_sq _ (by positivity)
    rw [width_sq]
    nlinarith
  have w := width_pos t
  field_simp
  simpa only [mul_comm] using v

theorem Broad.extra (p : Broad N) :
    Tendsto (fun t => (2:ℝ)^t / (N t:ℝ)^2) atTop (𝓝 0) := by
  have h := (p.small.pow 2).mul
    (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t l k
  field_simp

theorem Broad.cost (p : Broad N) :
    Tendsto (fun t => 4*bill (N t) t / t) atTop (𝓝 0) := by
  have h := (p.small.add p.extra).const_mul 520
  rw [zero_add,mul_zero] at h
  apply h.congr'
  filter_upwards [p.pos,eventually_gt_atTop (0:ℕ)] with t l k
  unfold bill
  field_simp
  ring

theorem Broad.budget (p : Broad N) (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) :
    Tendsto (fun t => allError K (N t) t/t) atTop (𝓝 0) := by
  have h := p.cost.add (spread_zero l).cesaro
  rw [zero_add] at h
  exact h.congr (fun _ => by unfold allError;rw [add_div,div_eq_inv_mul (∑ _ ∈ _, _)])

theorem Broad.moving (p : Broad N) (l : Tendsto (fun s => s*E s) atTop (𝓝 K))
    {ε : ℝ} (a : 0<ε) :
    ∀ᶠ t in atTop, ∀ x : ℕ → ℝ,
      (∑ i ∈ range t, |residual K (N t) i (x i)|) / t < ε := by
  filter_upwards [p.pos,(p.budget l).eventually (gt_mem_nhds a)] with t h r x
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (moving_bound K h t x) (by positivity)) r

end CollatzAnalysis.Table
