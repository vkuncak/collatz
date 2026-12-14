import CollatzAnalysis.LossClock

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# A conditioning lemma even when winners become rare

A test on words is inherited by prefixes. Suppose the ratio
of the passing probabilities at times $n$ and $n+k$ tends
to one for each fixed $k$. The passing probability may tend
to zero. We can still leave the final $k$ bits free at a
vanishing relative cost.
-/

def SlowLoss (z : ℝ) (P : Word → Prop) :=
  ∀ k : ℕ, Tendsto (fun n => mass z P n / mass z P (n+k)) atTop (𝓝 1)

def conditional {z : ℝ} (hz : 0<z) (P : Word → Prop) (f : Word → ℝ) (n : ℕ) :=
  observed hz P f n / mass z P n

variable {z : ℝ} {P : Word → Prop}

theorem positive_slow (hz : 0<z) (h : PrefixClosed P) (p : 0<share z P) :
    SlowLoss z P := by
  intro k
  have l := probability_limit hz h
  simpa only [div_self p.ne'] using! l.div ((tendsto_add_atTop_iff_nat k).mpr l) p.ne'

theorem root_slow {u : ℕ → ℝ} {c : ℝ} (hc : 0<c)
    (h : Tendsto (fun n => u n*√(n:ℝ)) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun n => u n/u (n+k)) atTop (𝓝 1) := by
  have s : Tendsto (fun n : ℕ => ((n+k:ℕ):ℝ)/n) atTop (𝓝 1) := by
    have e := (tendsto_one_div_atTop_nhds_zero_nat.const_mul (k:ℝ)).const_add 1
    rw [mul_zero,add_zero] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    push_cast;field_simp
  have t := (h.div ((tendsto_add_atTop_iff_nat k).mpr h) hc.ne').mul s.sqrt
  rw [div_self hc.ne',sqrt_one,mul_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply,Real.sqrt_div (Nat.cast_nonneg _)]
  field_simp

theorem live_slow (hz : 0<z) (d : 0≤drift z) : SlowLoss z Live := by
  rcases d.eq_or_lt with e|e
  · exact root_slow (rootConstant_pos hz e.symm) (critical_exact hz e.symm)
  exact positive_slow hz live_closed (share_pos hz e)

theorem early_interval (hz : 0<z) {f : Word → ℝ} {a b : ℝ}
    {k : ℕ} (e : ∀ u, (draw hz k).mean (fun v => f (u++v)) ∈ Set.Icc a b) (n : ℕ) :
    early hz P f n k ∈ Set.Icc (mass z P n*a) (mass z P n*b) := by
  rw [early,mass_mean hz,← Law.rmul,← Law.rmul]
  have t (w : Word) : 0≤flag P w := by rw [flag];split <;> norm_num
  constructor
  · exact Law.mono _ (fun w _ => mul_le_mul_of_nonneg_left (e w).1 (t w))
  exact Law.mono _ (fun w _ => mul_le_mul_of_nonneg_left (e w).2 (t w))

theorem conditional_limit (hz : 0<z) (closed : PrefixClosed P) (a : SlowLoss z P)
    {f : Word → ℝ} {c : ℝ} (b : ∀ w, 0≤f w ∧ f w≤1)
    (e : ∀ ε : ℝ, 0<ε → ∃ k, ∀ u,
      (draw hz k).mean (fun v => f (u++v)) ∈ Set.Icc (c-ε) (c+ε)) :
    Tendsto (conditional hz P f) atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨k,g⟩ := e ((c-x)/2) (by linarith)
    apply after_shift k
    have t := ((a k).mul_const (c-(c-x)/2-1)).add_const 1
    filter_upwards [t.eventually (lt_mem_nhds (by linarith : x<1*(c-(c-x)/2-1)+1)),
      (a k).eventually (lt_mem_nhds zero_lt_one)] with n h hp
    have p : 0<mass z P (n+k) := ((div_pos_iff.mp hp).resolve_right
      (fun h => (mass_nonneg hz P n).not_gt h.1)).2
    rw [conditional,lt_div_iff₀ p]
    have r := (early_interval (P:=P) hz g n).1
    have j := (early_bounds hz closed b n k).2
    field_simp at h
    linarith
  intro x hx
  obtain ⟨k,g⟩ := e ((x-c)/2) (by linarith)
  apply after_shift k
  have t := (a k).mul_const (c+(x-c)/2)
  filter_upwards [t.eventually (gt_mem_nhds (by linarith : 1*(c+(x-c)/2)<x)),
    (a k).eventually (lt_mem_nhds zero_lt_one)] with n h hp
  have p : 0<mass z P (n+k) := ((div_pos_iff.mp hp).resolve_right
      (fun h => (mass_nonneg hz P n).not_gt h.1)).2
  rw [conditional,div_lt_iff₀ p]
  have r := (early_interval (P:=P) hz g n).2
  have j := (early_bounds hz closed b n k).1
  field_simp at h
  linarith

theorem conditional_uniform (hz : 0<z) (closed : PrefixClosed P) (a : SlowLoss z P)
    {X : Word → ℝ} (s : Uniform hz X) (e : ∀ w, 0≤X w ∧ X w<1) (t : ℝ) :
    Tendsto (conditional hz P (fun w => below t (X w))) atTop (𝓝 (clip t)) := by
  apply conditional_limit hz closed a (fun w => below_mem t (X w))
  intro ε he
  obtain ⟨k,m⟩ := (s.all e he).exists
  refine ⟨k,fun u => ?_⟩
  obtain ⟨i,j⟩ := abs_lt.mp (m u t)
  rw [cdf] at i j
  exact ⟨by linarith,by linarith⟩

theorem conditional_source (hz : 0<z) (d : 0≤drift z) (t : ℝ) :
    Tendsto (conditional hz Live (fun w => below t (source w))) atTop (𝓝 (clip t)) :=
  conditional_uniform hz live_closed (live_slow hz d) (source_uniform hz) source_mem t

theorem conditional_endpoint (hz : 0<z) (d : 0≤drift z) (t : ℝ) :
    Tendsto (conditional hz Live (fun w => below t (Mixing.endpoint w))) atTop (𝓝 (clip t)) :=
  conditional_uniform hz live_closed (live_slow hz d) (endpoint_uniform hz) endpoint_mem t

end

end CollatzAnalysis.Survival
