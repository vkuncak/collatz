import CollatzAnalysis.RootPartial

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real

/-!
# From cumulative counts to a single time

The partial sums of a decreasing sequence are concave.
Their secants on either side of a time $n$ squeeze the
term at $n$. First keep the ratio of the two times fixed,
then let that ratio tend to one.
-/

def scaledTime (a : ℝ) (n : ℕ) := ⌊a*(n:ℝ)⌋₊

variable {u : ℕ → ℝ} {a c : ℝ}

theorem scaledTime_top (ha : 0<a) : Tendsto (scaledTime a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

theorem scaledTime_ratio (ha : 0<a) :
    Tendsto (fun n : ℕ => (scaledTime a n:ℝ)/n) atTop (𝓝 a) := by
  have t := tendsto_nat_floor_div_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have e := t.mul_const a
  rw [one_mul] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def,scaledTime];field_simp

theorem scaled_partial (ha : 0<a)
    (h : Tendsto (fun n => partialSum u n/√(n:ℝ)) atTop (𝓝 (c*2))) :
    Tendsto (fun n => partialSum u (scaledTime a n)/√(n:ℝ)) atTop (𝓝 (c*2*√a)) := by
  apply ((h.comp (scaledTime_top ha)).mul (scaledTime_ratio ha).sqrt).congr'
  filter_upwards [(scaledTime_top ha).eventually (eventually_gt_atTop 0)]
    with n (hn : 0<scaledTime a n)
  simp only [Function.comp_def,Real.sqrt_div (Nat.cast_nonneg _)]
  have t : 0<√(scaledTime a n:ℝ) := by positivity
  field_simp

theorem partial_secant (d : Antitone u) (m n : ℕ) :
    partialSum u m-partialSum u n ≤ ((m:ℝ)-n)*u n := by
  rcases le_total n m with e|e
  · induction e with
    | refl => simp
    | @step m h ih => rw [partial_step,Nat.cast_succ];linarith [d h]
  have t (l : ℕ) (b : l≤n) (j : m≤l) :
      partialSum u m-partialSum u l ≤ ((m:ℝ)-l)*u n := by
    induction j with
    | refl => simp
    | @step l h ih =>
      rw [partial_step,Nat.cast_succ]
      have a := Nat.le_of_succ_le b
      linarith [d a,ih a]
  exact t n le_rfl e

theorem normalized_secant (d : Antitone u) (m : ℕ) {n : ℕ} (hn : 0<n) :
    partialSum u m/√(n:ℝ) - partialSum u n/√(n:ℝ) ≤
      ((m:ℝ)/n-1)*(u n*√(n:ℝ)) := by
  rw [← sub_div,div_le_iff₀ (by positivity),mul_assoc,mul_assoc,← pow_two,
    sq_sqrt (by positivity)]
  convert partial_secant d m n using 1
  field_simp

theorem secant_limit (ha : 0<a) (b : a≠1)
    (h : Tendsto (fun n => partialSum u n/√(n:ℝ)) atTop (𝓝 (c*2))) :
    Tendsto (fun n => (partialSum u (scaledTime a n)/√(n:ℝ) -
      partialSum u n/√(n:ℝ)) / ((scaledTime a n:ℝ)/n-1)) atTop (𝓝 (c*2/(√a+1))) := by
  have e := ((scaled_partial ha h).sub h).div ((scaledTime_ratio ha).sub_const 1)
    (sub_ne_zero.mpr b)
  have t : (c*2*√a-c*2)/(a-1)=c*2/(√a+1) := by
    rw [div_eq_div_iff (sub_ne_zero.mpr b) (by positivity)]
    nlinarith [congrArg (c*·) (sq_sqrt ha.le)]
  rw [t] at e
  exact e

theorem root_density (d : Antitone u)
    (h : Tendsto (fun n => partialSum u n/√(n:ℝ)) atTop (𝓝 (c*2))) :
    Tendsto (fun n => u n*√(n:ℝ)) atTop (𝓝 c) := by
  have w : Tendsto (fun a => c*2/(√a+1)) (𝓝 1) (𝓝 c) := by
    have t : ContinuousAt (fun a => c*2/(√a+1)) 1 := by fun_prop (disch:=positivity)
    have l := t.tendsto
    rw [sqrt_one,show (1:ℝ)+1=2 by norm_num,mul_div_cancel_right₀ _ (by norm_num)] at l
    exact l
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨a,g,q⟩ := ((eventually_nhdsWithin_of_eventually_nhds (w.eventually (lt_mem_nhds hx))).and
      (show ∀ᶠ a : ℝ in 𝓝[>] 1, 1<a from self_mem_nhdsWithin)).exists
    have p := zero_lt_one.trans q
    filter_upwards [eventually_gt_atTop 0,(scaledTime_ratio p).eventually (lt_mem_nhds q),
      (secant_limit p q.ne' h).eventually (lt_mem_nhds g)] with n hn l v
    apply v.trans_le
    rw [div_le_iff₀ (sub_pos.mpr l),mul_comm]
    exact normalized_secant d _ hn
  intro x hx
  obtain ⟨a,g,p,q⟩ := ((eventually_nhdsWithin_of_eventually_nhds (w.eventually (gt_mem_nhds hx))).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      (show ∀ᶠ a : ℝ in 𝓝[<] 1, a<1 from self_mem_nhdsWithin))).exists
  filter_upwards [eventually_gt_atTop 0,(scaledTime_ratio p).eventually (gt_mem_nhds q),
    (secant_limit p q.ne h).eventually (gt_mem_nhds g)] with n hn l v
  apply lt_of_le_of_lt _ v
  rw [le_div_iff_of_neg (sub_neg.mpr l),mul_comm]
  exact normalized_secant d _ hn

/-- A square root case of Karamata's Tauberian theorem with monotone density. -/
theorem root_tauberian {A : ℝ} (hu : ∀ i, u i ∈ Set.Icc 0 1)
    (d : Antitone u) (h : RootSeries u A) (hA : 0≤A) :
    Tendsto (fun n => u n*√(n:ℝ)) atTop (𝓝 (A/√π)) :=
  root_density d (root_partial hu h hA)

end

end CollatzAnalysis.Survival
