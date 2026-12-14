import CollatzAnalysis.PredictSource

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# A uniform limit with adversarial low digits

First choose the precision of the short window. Then hide a
sufficiently long suffix. Finally give the reveal block enough
letters to mix the multiplier. None of these choices uses the
fixed prefix or a proposed rule for picking the cutoff.
-/

variable {z : ℝ}

theorem after_shift {p : ℕ → Prop} (k : ℕ) (h : ∀ᶠ n in atTop, p (n+k)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨m,u⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨m+k,fun n hn => by
    simpa only [Nat.sub_add_cancel (show k≤n by omega)] using u (n-k) (by omega)⟩

theorem prediction_uniform (hz : 0<z) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ l in atTop, ∀ᶠ n in atTop, ∀ (w : Word) (t : Word → ℝ),
      (∀ u, 0≤t u ∧ t u≤1) →
      (draw hz n).mean (guessError hz w l t) < ε := by
  obtain ⟨r,hr⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).const_div_atTop 2 |>.eventually (gt_mem_nhds he)).exists
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (largest_mem hz).1.le (largest_mem hz).2
  have lim' := ((lim.sqrt.const_mul 2).const_mul ((2:ℝ)^r)).const_add (2/(2:ℝ)^r)
  rw [Real.sqrt_zero,mul_zero,mul_zero,add_zero] at lim'
  apply after_shift (r+3)
  filter_upwards [((tendsto_add_atTop_iff_nat (r+3)).mpr lim').eventually
    (gt_mem_nhds hr)] with m hm
  rw [show m+(r+3) = r+m+3 by omega] at hm ⊢
  have l := (((walkError_zero z (2^(r+m+1))).const_add
    (2*√(largest z ^ (r+m+3)))).const_mul ((2:ℝ)^r)).const_add (2/(2:ℝ)^r)
  rw [add_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds hm)] with n hn w t ht
  exact (predict_binary hz w r m n t ht).trans_lt hn

def cdf (hz : 0<z) (X : Word → ℝ) (n : ℕ) (w : Word) (t : ℝ) :=
  (draw hz n).mean fun u => below t (X (w++u))

def Uniform (hz : 0<z) (X : Word → ℝ) :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ (w : Word) (t : ℝ), 0≤t → t≤1 →
    |cdf hz X n w t - t| < ε

theorem source_uniform (hz : 0<z) : Uniform hz source := by
  intro ε he
  obtain ⟨l,hl⟩ := (prediction_uniform hz he).exists
  apply after_shift l
  filter_upwards [hl] with n hn w t ht tt
  rw [cdf,draw_split]
  simp only [← List.append_assoc]
  apply lt_of_le_of_lt _ (hn w (fun _ => t) (fun _ => ⟨ht,tt⟩))
  have a := (draw hz n).abs_le (fun u =>
    ((draw hz l).mean fun v => below t (source (w++u++v)))-t)
  rw [Law.sub,Law.const] at a
  exact a

def clip (t : ℝ) := min 1 (max 0 t)

theorem clip_mem (t : ℝ) : 0 ≤ clip t ∧ clip t ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

theorem clip_eq {t : ℝ} (u : 0≤t) (v : t≤1) : clip t=t := by
  rw [clip,max_eq_right u,min_eq_right v]

theorem below_clip {x : ℝ} (h : 0≤x ∧ x<1) (t : ℝ) : below (clip t) x = below t x := by
  simp [below,clip,h.2,not_lt_of_ge h.1]

theorem Uniform.all {hz : 0<z} {X : Word → ℝ} (h : Uniform hz X)
    (fine : ∀ w, 0≤X w ∧ X w < 1) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, ∀ w t, |cdf hz X n w t - clip t| < ε := by
  filter_upwards [h ε he] with n hn w t
  have a := hn w _ (clip_mem t).1 (clip_mem t).2
  simpa only [cdf,below_clip (fine _)] using a

theorem Uniform.limit {hz : 0<z} {X : Word → ℝ} (h : Uniform hz X)
    (fine : ∀ w, 0≤X w ∧ X w < 1) (w : Word) (t : ℝ) :
    Tendsto (fun n => cdf hz X n w t) atTop (𝓝 (clip t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.all fine he] with n hn
  rw [Real.dist_eq]
  exact hn w t

end

end CollatzAnalysis.Mixing
