import CollatzAnalysis.NearTurns

/-!
# A uniform rotation average

The shifts in NearTurns give an elementary finite bound for
the mean of $3^{-\{x-i\alpha\}}$. The starting phase $x$ can
vary arbitrarily with $n$.
-/

namespace CollatzAnalysis.Survival

open Real Finset Filter Topology

noncomputable def mean3 := 2/(3*log 3)

theorem mean3_pos : 0<mean3 := by unfold mean3; positivity

theorem log3_lo : 2/3≤log 3 := by
  have h := add_one_le_exp (-log 3)
  rw [exp_neg,exp_log (by norm_num)] at h
  norm_num at h
  linarith

theorem mean3_scale : mean3 * log 3 = 2/3 := by
  have := log3_pos
  unfold mean3
  field_simp

theorem turns_bounds (x : ℝ) (n : ℕ) : 0≤turns x n ∧ turns x n ≤ n := by
  unfold turns
  constructor
  · exact sum_nonneg (fun i _ => (exp_pos _).le)
  · simpa using sum_le_sum (s:=range n) (fun i _ => (wave_bounds x i).2)

theorem exp_sandwich (z : ℝ) : z≤exp z-1 ∧ exp z-1≤z*exp z := by
  have l := add_one_le_exp z
  have h := add_one_le_exp (-z)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at h
  constructor <;> linarith

theorem finite_turns (x : ℝ) (i j n : ℕ) {δ : ℝ} (h : δ=turn 0 j-turn 0 i) (p : 0<δ) :
    let a := exp (δ*log 3)
    |turns x n-mean3*n| ≤ (a-1)*n + 2*a*(i+j)/(δ*log 3) := by
  have t := mul_pos p log3_pos
  obtain ⟨f,g⟩ := exp_sandwich (δ*log 3)
  obtain ⟨l,u⟩ := approx_turns x i j n h p
  obtain ⟨d,e⟩ := turns_bounds x n
  dsimp only
  set a := exp (δ*log 3)
  have aq : 0≤a-1 := t.le.trans f
  have lower := mul_le_mul_of_nonneg_right
    (show a-1-δ*log 3 ≤ (a-1)*(δ*log 3) by linarith) d
  have b := mul_le_mul_of_nonneg_left e (mul_nonneg aq t.le)
  have upper := mul_le_mul_of_nonneg_right f d
  have v := mul_le_mul_of_nonneg_left log3_lo
    (mul_nonneg (mul_nonneg aq p.le) (show (0:ℝ)≤n by positivity))
  have w := congrArg (fun y : ℝ => y*δ*n) mean3_scale
  apply le_of_mul_le_mul_right _ t
  rw [add_mul,div_mul_cancel₀ _ t.ne']
  conv_lhs => rhs; rw [← abs_of_pos t]
  rw [← abs_mul,abs_le]
  constructor
  · linarith only [l,w,b,lower]
  · linarith only [u,w,v,upper]

theorem turns_uniform {ε : ℝ} (e : 0<ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : ℝ) (n : ℕ), |turns x n-mean3*n| ≤ ε*n+K := by
  have a : 0<log (1+ε)/log 3 := div_pos (log_pos (by linarith)) log3_pos
  obtain ⟨i,j,p,h⟩ := turn_pair a
  let δ := turn 0 j-turn 0 i
  have u : exp (δ*log 3) - 1 ≤ ε := by
    have s := exp_lt_exp.mpr ((lt_div_iff₀ log3_pos).mp h)
    rw [exp_log (by linarith : (0:ℝ)<1+ε)] at s
    unfold δ
    linarith
  refine ⟨2*exp (δ*log 3)*(i+j)/(δ*log 3),?_,fun x n => ?_⟩
  · have : 0<δ := p
    positivity
  · exact (finite_turns x i j n rfl p).trans (by gcongr)

theorem affine_limit (f : ℕ → ℝ) (a : ℝ)
    (b : ∀ ε : ℝ, 0<ε → ∃ K : ℝ, ∀ n : ℕ, |f n-a*n| ≤ ε*n+K) :
    Tendsto (fun n : ℕ => f n / n) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε g
  obtain ⟨K,h⟩ := b (ε/2) (by linarith)
  obtain ⟨N,v⟩ := exists_nat_gt (max 0 (2*K/ε))
  filter_upwards [eventually_ge_atTop N] with n hn
  have r := v.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn)
  have p : (0:ℝ) < n := (le_max_left ..).trans_lt r
  have d := (div_lt_iff₀ g).mp ((le_max_right ..).trans_lt r)
  rw [Real.dist_eq,div_sub' p.ne',abs_div,abs_of_pos p,div_lt_iff₀ p]
  have s := h n
  rw [mul_comm a] at s
  linarith

theorem turn_limit (x : ℕ → ℝ) :
    Tendsto (fun n : ℕ => turns (x n) n/n) atTop (𝓝 mean3) := by
  apply affine_limit (fun n => turns (x n) n)
  intro ε e
  obtain ⟨K,_,h⟩ := turns_uniform e
  exact ⟨K,fun n => h (x n) n⟩

end CollatzAnalysis.Survival
