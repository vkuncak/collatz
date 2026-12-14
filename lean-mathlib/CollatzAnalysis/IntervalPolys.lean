import CollatzAnalysis.GaussianPolys

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Polynomial MeasureTheory

/-!
# Cutting off a power series at one time

On the sampled points $t=e^{-i/n}$, the indicator of $t>e^{-1}$
is exactly the cutoff $i<n$. On the model points $t=e^{-x^2}$
it selects the interval $(-1,1)$. To put polynomials on either
side of the cutoff, first interpolate continuously between two
nearby cutoffs. Divide out the factor $t$ only where it is
bounded away from zero, then approximate uniformly.
-/

def timeCut (a t : ℝ) := if exp (-a^2)<t then (1:ℝ) else 0

def smoothCut (a b t : ℝ) :=
  min 1 (max 0 ((t-exp (-b^2))/(exp (-a^2)-exp (-b^2)))) / max t (exp (-b^2))

variable {a b t ε : ℝ}

theorem timeCut_node {n : ℕ} (hn : 0<n) (i : ℕ) :
    timeCut 1 (node n i)=if i<n then (1:ℝ) else 0 := by
  have h : exp (-(1:ℝ)^2) < node n i ↔ i<n := by
    rw [node,exp_lt_exp,lt_div_iff₀ (by positivity),one_pow,neg_mul,one_mul,neg_lt_neg_iff]
    exact_mod_cast Iff.rfl
  simp only [timeCut,h]

theorem timeCut_gaussian (ha : 0<a) :
    (fun x : ℝ => timeCut a (exp (-x^2))) =
      (Set.Ioo (-a) a).indicator (fun _ => (1:ℝ)) := by
  ext x
  have h : exp (-a^2)<exp (-x^2) ↔ x ∈ Set.Ioo (-a) a := by
    rw [exp_lt_exp,neg_lt_neg_iff,← sq_abs x,sq_lt_sq₀ (abs_nonneg _) ha.le,abs_lt]
    rfl
  simp only [timeCut,h,Set.indicator]

theorem timeCut_integrable (ha : 0<a) :
    Integrable (fun x : ℝ => timeCut a (exp (-x^2))) := by
  rw [timeCut_gaussian ha]
  exact (integrableOn_const (by simp : volume (Set.Ioo (-a) a) ≠ ⊤)).integrable_indicator
    measurableSet_Ioo

theorem timeCut_integral (ha : 0<a) :
    (∫ x : ℝ, timeCut a (exp (-x^2)))=2*a := by
  rw [timeCut_gaussian ha,integral_indicator measurableSet_Ioo,setIntegral_const,
    Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul,mul_one]
  ring

theorem smoothCut_continuous (a b : ℝ) : Continuous (smoothCut a b) := by
  unfold smoothCut
  exact (continuous_const.min (continuous_const.max (by fun_prop))).div
    (continuous_id.max continuous_const) fun x => (lt_max_of_lt_right (exp_pos _)).ne'

theorem smoothCut_bounds (ha : 0<a) (hb : a<b) (t : ℝ) :
    timeCut a t ≤ t*smoothCut a b t ∧ t*smoothCut a b t ≤ timeCut b t := by
  have h : exp (-b^2)<exp (-a^2) := exp_lt_exp.mpr (by nlinarith)
  have l := sub_pos.mpr h
  unfold timeCut smoothCut
  by_cases q : exp (-b^2)<t
  · have p := (exp_pos _).trans q
    rw [ite_eq_left q,max_eq_left q.le,mul_div_cancel₀ _ p.ne']
    have d := div_nonneg (sub_nonneg.mpr q.le) l.le
    rw [max_eq_right d]
    split
    · next e =>
        have r := (one_le_div l).mpr (sub_le_sub e.le le_rfl)
        rw [min_eq_left r];simp
    exact ⟨le_min zero_le_one d,min_le_left ..⟩
  have u : ¬exp (-a^2)<t := fun j => q (h.trans j)
  have r := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt q)) l.le
  simp [q,u,max_eq_left r]

theorem polynomial_cut (ha : 0<a) (hb : a<b) (he : 0<ε) :
    ∃ P : ℝ[X], ∀ t ∈ Set.Icc (0:ℝ) 1,
      timeCut a t ≤ t*(P.eval t+ε) ∧ t*(P.eval t-ε) ≤ timeCut b t := by
  obtain ⟨P,h⟩ := exists_polynomial_near_of_continuousOn 0 1 (smoothCut a b)
    (smoothCut_continuous _ _).continuousOn ε he
  refine ⟨P,fun t ht => ?_⟩
  obtain ⟨i,j⟩ := abs_lt.mp (h t ht)
  have q := smoothCut_bounds ha hb t
  exact ⟨q.1.trans (mul_le_mul_of_nonneg_left (by linarith) ht.1),
    (mul_le_mul_of_nonneg_left (by linarith) ht.1).trans q.2⟩

theorem bracket_cut (ha : 0<a) (hb : a<b) (he : 0<ε) :
    ∃ P Q : ℝ[X],
      (∀ t ∈ Set.Icc (0:ℝ) 1, timeCut a t ≤ t*P.eval t) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, t*Q.eval t ≤ timeCut b t) ∧
      (∀ x, gaussTerm P x - gaussTerm Q x = 2*ε * exp (-1*x^2)) := by
  obtain ⟨R,h⟩ := polynomial_cut ha hb he
  refine ⟨R+Polynomial.C ε,R-Polynomial.C ε,?_,?_,?_⟩
  · intro t ht
    simpa only [eval_add,eval_C] using (h t ht).1
  · intro t ht
    simpa only [eval_sub,eval_C] using (h t ht).2
  intro x
  simp only [gaussTerm,eval_add,eval_sub,eval_C,neg_one_mul]
  ring

theorem cut_integrals {u : ℕ → ℝ} {A : ℝ}
    (hu : ∀ i, u i ∈ Set.Icc 0 1) (h : RootSeries u A)
    (ha : 0<a) (hb : a<b) (he : 0<ε) :
    ∃ P Q : ℝ[X],
      (∀ t ∈ Set.Icc (0:ℝ) 1, timeCut a t ≤ t*P.eval t) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, t*Q.eval t ≤ timeCut b t) ∧
      (∫ x, gaussTerm P x) ≤ 2*b+2*ε*√π ∧
      2*a-2*ε*√π ≤ ∫ x, gaussTerm Q x := by
  obtain ⟨P,Q,p,q,g⟩ := bracket_cut ha hb he
  have r (x : ℝ) : exp (-x^2) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩
  have i := (polynomial_model hu h P).1
  have j := (polynomial_model hu h Q).1
  have e : (∫ x, gaussTerm P x) - (∫ x, gaussTerm Q x) = 2*ε*√π := by
    rw [← integral_sub i j]
    simp_rw [g]
    rw [integral_const_mul,integral_gaussian,div_one]
  have l := integral_mono (timeCut_integrable ha) i (fun x => p _ (r x))
  have k := integral_mono j (timeCut_integrable (ha.trans hb)) (fun x => q _ (r x))
  rw [timeCut_integral ha] at l
  rw [timeCut_integral (ha.trans hb)] at k
  exact ⟨P,Q,p,q,by linarith,by linarith⟩

end

end CollatzAnalysis.Survival
