import CollatzAnalysis.GeometricTail
import CollatzAnalysis.ComplexLimits

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier

/-!
# The first-loss series

Write $p$ for the probability of a rise. Each mass at a fixed
length is a polynomial in $p$. The polynomials for first losses,
summed from step one, give one minus the survival probability.
The integer count in each coefficient is independent of the bias.
-/

def odds (p : ℝ) := p/(1-p)
def survivalAt (p : ℝ) := share (odds p) Live

def lossPoly (n : ℕ) (x : ℂ) :=
  ∑ w ∈ pool Multiplier.Fresh n, x^ones w*(1-x)^(w.length-ones w)

theorem odds_pos {p : ℝ} (hp : 0<p) (lp : p<1) : 0<odds p := div_pos hp (sub_pos.mpr lp)

theorem one_odds {p : ℝ} (lp : p<1) : 1+odds p=1/(1-p) := by
  have a := sub_pos.mpr lp
  rw [odds];field_simp;ring

theorem odds_rise {p : ℝ} (lp : p<1) : riseChance (odds p)=p := by
  have a := sub_pos.mpr lp
  rw [riseChance,one_odds lp,odds]
  field_simp

theorem wt_odds {p : ℝ} (lp : p<1) (w : Word) :
    wt (odds p) w=p^ones w*(1-p)^(w.length-ones w) := by
  have a := sub_pos.mpr lp
  have t : ones w≤w.length := List.count_le_length
  rw [wt,one_odds lp,odds,div_pow,div_pow,one_pow,
    pow_sub₀ _ a.ne' t]
  field_simp

theorem loss_at_real {p : ℝ} (lp : p<1) (n : ℕ) :
    lossPoly n (p:ℂ)=↑(mass (odds p) Multiplier.Fresh n) := by
  rw [lossPoly,mass,Complex.ofReal_sum]
  apply sum_congr rfl
  intro w _
  rw [wt_odds lp]
  push_cast
  rfl

theorem wins_zero {z : ℝ} (hz : 0<z) : wins z 0=1 := by
  have h : Live [] := by
    rw [Live,← rejected_iff_loss]
    exact all_rises rfl
  rw [wins,mass_mean hz,Mixing.draw_zero,flag,ite_eq_left h]

theorem losses_sum {z : ℝ} (hz : 0<z) :
    HasSum (fun n => mass z Multiplier.Fresh (n+1)) (1-share z Live) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => mass_nonneg hz _ _)]
  simp_rw [← first_change hz]
  have h : Tendsto (wins z) atTop (𝓝 (share z Live)) := probability_limit hz live_closed
  simpa only [sum_range_sub',wins_zero hz] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub h

def survived (x : ℂ) := 1 - ∑' n : ℕ, lossPoly (n+1) x

theorem survived_real {p : ℝ} (hp : 0<p) (lp : p<1) :
    survived (p:ℂ)=↑(survivalAt p) := by
  simp_rw [survived,loss_at_real lp]
  rw [← Complex.ofReal_tsum,(losses_sum (odds_pos hp lp)).tsum_eq,Complex.ofReal_sub,
    Complex.ofReal_one,sub_sub_cancel,survivalAt]

theorem loss_poly_entire (n : ℕ) : Differentiable ℂ (lossPoly n) := by
  unfold lossPoly
  fun_prop

/-- A neighborhood on which both factors in every monomial
increase in modulus by at most a factor k. -/
def patch (p k : ℝ) := {x : ℂ | ‖x‖<k*p ∧ ‖1-x‖<k*(1-p)}

theorem patch_open (p k : ℝ) : IsOpen (patch p k) :=
  (isOpen_lt (by fun_prop : Continuous (fun x : ℂ => ‖x‖))
    (continuous_const (y:=k*p))).inter
    (isOpen_lt (by fun_prop : Continuous (fun x : ℂ => ‖1-x‖)) continuous_const)

theorem patch_mem {p k : ℝ} (hp : 0<p) (lp : p<1) (hk : 1<k) :
    (p:ℂ)∈patch p k := by
  have a := sub_pos.mpr lp
  rw [patch,Set.mem_ofPred_eq,Complex.norm_real,Real.norm_of_nonneg hp.le,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg a.le]
  exact ⟨lt_mul_of_one_lt_left hp hk,lt_mul_of_one_lt_left a hk⟩

theorem patch_bound {p k : ℝ} (lp : p<1) {x : ℂ} (h : x∈patch p k) (n : ℕ) :
    ‖lossPoly n x‖≤k^n*mass (odds p) Multiplier.Fresh n := by
  rw [lossPoly,mass,mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro w hw
  have t : ones w≤w.length := List.count_le_length
  rw [wt_odds lp,norm_mul,norm_pow,norm_pow]
  have f := pow_le_pow_left₀ (norm_nonneg _) h.1.le (ones w)
  have g := pow_le_pow_left₀ (norm_nonneg _) h.2.le (w.length-ones w)
  refine (mul_le_mul f g (by positivity) ((by positivity : 0≤‖x‖^ones w).trans f)).trans_eq ?_
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le t,(mem_pool.mp hw).1]

theorem patch_control {p a k : ℝ} (lp : p<1) (ha : 0<a) (la : a<1) (hk : 1<k)
    (P : SavingRate (odds p)) (e : P.b≤a^5)
    {x : ℂ} (hx : x∈patch p k) (n : ℕ) :
    ‖lossPoly n x‖≤5*(1/(1-a))^4*(k*a)^n := by
  have h : 0<k := by linarith
  refine (patch_bound lp hx n).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (first_loss_bound P n) (by positivity : 0≤k^n))
  have u := mul_le_mul_of_nonneg_left (absorb_poly P.positive ha la e n (k:=4))
    (show 0≤k^n*5 by positivity)
  rw [mul_pow]
  linarith

theorem patch_summable {p : ℝ} (hp : 0<p) (lp : p<1) (d : 1<p*kappa) :
    ∃ k : ℝ, 1<k ∧ ∃ u : ℕ → ℝ, Summable u ∧
      ∀ i (x : ℂ), x∈patch p k → ‖lossPoly (i+1) x‖≤u i := by
  have g : 0<drift (odds p) := by rw [drift,odds_rise lp];linarith
  obtain ⟨P⟩ := saving_rate (odds_pos hp lp) g
  have f : ContinuousAt (fun t : ℝ => t^5) 1 := by fun_prop
  have y : ∀ᶠ x : ℝ in 𝓝[<] 1, x<1 := self_mem_nhdsWithin
  have r : P.b<(1:ℝ)^5 := by simpa using P.slow
  obtain ⟨a,la,h,e⟩ := (y.and (eventually_nhdsWithin_of_eventually_nhds
    ((lt_mem_nhds (by norm_num : (0:ℝ)<1)).and (f.eventually (lt_mem_nhds r))))).exists
  obtain ⟨k,hk,l⟩ := exists_between ((lt_div_iff₀ h).mpr (by simpa using la) : 1<1/a)
  have b := (lt_div_iff₀ h).mp l
  have c : 0<k := by linarith
  refine ⟨k,hk,fun n => 5*(1/(1-a))^4*(k*a)^(n+1),?_,
    fun i _ t => patch_control lp h la hk P e.le t (i+1)⟩
  simp_rw [pow_succ (k*a)]
  exact ((summable_geometric_of_lt_one (by positivity) b).mul_right _).mul_left _

theorem analytic_extension {p : ℝ} (hp : 0<p) (lp : p<1) (d : 1<p*kappa) :
    AnalyticAt ℂ survived (p:ℂ) := by
  obtain ⟨k,hk,u,hu,h⟩ := patch_summable hp lp d
  have g := Complex.differentiableOn_tsum_of_summable_norm (F:=fun i => lossPoly (i+1))
    hu (fun i => (loss_poly_entire _).differentiableOn) (patch_open p k) h
  have a := g.analyticAt ((patch_open p k).mem_nhds (patch_mem hp lp hk))
  exact analyticAt_const.sub a

theorem survival_analytic {p : ℝ} (hp : 0<p) (lp : p<1) (d : 1<p*kappa) :
    AnalyticAt ℝ survivalAt p := by
  have a := analytic_extension hp lp d
  have b : AnalyticAt ℝ (fun x : ℝ => (survived (x:ℂ)).re) p :=
    (Complex.reCLM.analyticAt _).comp (a.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))
  apply b.congr
  filter_upwards [lt_mem_nhds hp,gt_mem_nhds lp] with x h l
  simp [survived_real h l]

theorem survival_exact {p : ℝ} (hp : 0<p) (lp : p<1) :
    0<survivalAt p ↔ 1<p*kappa := by
  have hz := odds_pos hp lp
  rw [← odds_rise lp,← threshold hz,odds_rise lp]
  constructor
  · exact fun h => ⟨survivalAt p,h,(wins_le hz).le_of_tendsto
      (probability_limit hz live_closed)⟩
  rintro ⟨c,a,t⟩
  exact a.trans_le (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (probability_limit hz live_closed) t)

theorem survival_zero {p : ℝ} (hp : 0<p) (lp : p<1) (h : p*kappa≤1) :
    survivalAt p=0 := by
  have hz := odds_pos hp lp
  apply le_antisymm
  · exact le_of_not_gt (fun g => h.not_gt ((survival_exact hp lp).mp g))
  exact ge_of_tendsto' (probability_limit hz live_closed) (mass_nonneg hz _)

theorem not_analytic_threshold {p : ℝ} (hp : 0<p) (lp : p<1) (h : p*kappa=1) :
    ¬AnalyticAt ℝ survivalAt p := by
  intro a
  have t : 0<kappa := by linarith [kappa_strict.1]
  rcases a.eventually_eq_zero_or_eventually_ne_zero with v|v
  · have u : ∀ᶠ x : ℝ in 𝓝[>] p, p<x := self_mem_nhdsWithin
    obtain ⟨x,q,k,g⟩ := (u.and (eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds lp).and v))).exists
    have b := (survival_exact (hp.trans q) k).mpr
      (by rw [← h];exact mul_lt_mul_of_pos_right q t)
    exact b.ne' g
  have u : ∀ᶠ x : ℝ in 𝓝[<] p, x<p := self_mem_nhdsWithin
  obtain ⟨x,q,k,g⟩ := (u.and ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hp)).and (v.filter_mono (nhdsLT_le_nhdsNE _)))).exists
  exact g (survival_zero k (q.trans lp)
    (by rw [← h];exact (mul_lt_mul_of_pos_right q t).le))

end

end CollatzAnalysis.Survival
