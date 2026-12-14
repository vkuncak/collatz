import CollatzAnalysis.SeriesSamples
import CollatzAnalysis.SeriesIntegrals

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Polynomial MeasureTheory

/-!
# A Gaussian model for all polynomial tests

Put $t=e^{-i/n}$. Summing $u_i tP(t)$ and dividing by
$\sqrt n$ gives in the limit the same answer as integrating
$tP(t)$ with $t=e^{-x^2}$ and a constant multiple of $dx$
on the whole real line. For a monomial this follows from
the Gaussian integral. Both sides are linear in $P$.
-/

def sampleTerm (u : ℕ → ℝ) (P : ℝ[X]) (n i : ℕ) :=
  u i * (node n i * P.eval (node n i))

def gaussTerm (P : ℝ[X]) (x : ℝ) := exp (-x^2)*P.eval (exp (-x^2))

def sampleSum (u : ℕ → ℝ) (P : ℝ[X]) (n : ℕ) :=
  (∑' i, sampleTerm u P n i)/√(n:ℝ)

def model (u : ℕ → ℝ) (A : ℝ) (P : ℝ[X]) :=
  Integrable (gaussTerm P) ∧
  (∀ n, 0<n → Summable (sampleTerm u P n)) ∧
  Tendsto (sampleSum u P) atTop (𝓝 (A/√π * ∫ x, gaussTerm P x))

variable {u : ℕ → ℝ} {A : ℝ} {P Q : ℝ[X]}

theorem model_add (p : model u A P) (q : model u A Q) : model u A (P+Q) := by
  have e : gaussTerm (P+Q)=fun x => gaussTerm P x + gaussTerm Q x := by
    ext x
    simp [gaussTerm,mul_add]
  have b (n : ℕ) : sampleTerm u (P+Q) n = fun i => sampleTerm u P n i + sampleTerm u Q n i := by
    ext i
    simp [sampleTerm,mul_add]
  refine ⟨e.symm ▸ p.1.add q.1,fun n hn => ?_,?_⟩
  · rw [b];exact (p.2.1 n hn).add (q.2.1 n hn)
  rw [e,integral_add p.1 q.1,mul_add]
  apply (p.2.2.add q.2.2).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sampleSum,sampleSum,sampleSum,b]
  simp only [Summable.tsum_add (p.2.1 n hn) (q.2.1 n hn),add_div]

theorem gaussian_monomial (j : ℕ) (a : ℝ) :
    gaussTerm (monomial j a) = fun x => a * exp (-((j:ℝ)+1)*x^2) := by
  ext x
  rw [gaussTerm,eval_monomial,mul_left_comm,← exp_natCast_mul,← exp_add]
  congr 2
  ring

theorem sample_monomial (u : ℕ → ℝ) (j n : ℕ) (a : ℝ) :
    sampleTerm u (monomial j a) n =
      fun i => a*(exp (-((j:ℝ)+1)/(n:ℝ))^i * u i) := by
  ext i
  rw [sampleTerm,eval_monomial,← node_power]
  ring

theorem model_monomial (hu : ∀ i, u i ∈ Set.Icc 0 1) (h : RootSeries u A)
    (j : ℕ) (a : ℝ) : model u A (monomial j a) := by
  have b : 0<(j:ℝ)+1 := by positivity
  have t := integrable_exp_neg_mul_sq b
  refine ⟨?_,?_,?_⟩
  · rw [gaussian_monomial]
    exact t.const_mul a
  · intro n hn
    rw [sample_monomial]
    exact (power_sum (sample_lt b hn) hu).summable.mul_left a
  rw [gaussian_monomial,integral_const_mul,integral_gaussian,Real.sqrt_div pi_pos.le]
  rw [show A/√π*(a*(√π/√((j:ℝ)+1)))=a*(A/√((j:ℝ)+1)) by
    have := Real.pi_pos
    field_simp]
  apply ((root_sample h b).const_mul a).congr'
  filter_upwards with n
  rw [sampleSum,sample_monomial,tsum_mul_left,powerTotal,mul_div_assoc]

theorem polynomial_model (hu : ∀ i, u i ∈ Set.Icc 0 1) (h : RootSeries u A)
    (P : ℝ[X]) : model u A P := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => exact model_add p q
  | monomial j a => exact model_monomial hu h j a

end

end CollatzAnalysis.Survival
