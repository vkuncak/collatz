import CollatzAnalysis.TiltedOverlap

/-!
# Both height tails have positive coefficients

Use $R$ families of surviving words. Together they carry
weight at least $R/10$. At each scale the words have disjoint
classes of roots, so they are paid for by the fraction of
roots at which a large multiplier occurs. The sum over
$100R$ scales gives a uniformly positive Cesàro mean.
-/

namespace CollatzAnalysis.Tilt

open Collatz.ResidueProduct Visits Finset Filter Topology
open scoped Classical

noncomputable def flag (w : Word) (y : ℕ) : ℝ := if Root w y then 1 else 0

theorem flag_average {w : Word} {t : ℕ} (l : ones w≤t) :
    average t (flag w) = 1/3^ones w := by
  induction t, l using Nat.le_induction with
  | base =>
    have eq : ∑ y ∈ range (3^ones w), flag w y = 1 := by
      rw [sum_eq_single_of_mem (residue w) (mem_range.mpr (residue_lt w))]
      · simp [flag,root_residue]
      intro y hy ne
      have d := mem_range.mp hy
      simp [flag,root_iff,Nat.mod_eq_of_lt d,ne]
    exact congrArg (· / (3:ℝ)^ones w) eq
  | succ t h ih =>
    have e (i : ℕ) : flag w (3^t+i) = flag w i := by
      have d : 3^ones w ∣ 3^t := Nat.pow_dvd_pow _ h
      simp [flag,root_iff,Nat.add_mod (3^t),Nat.mod_eq_zero_of_dvd d]
    rw [← ih,average,average,Nat.pow_succ,sum_triple _ _ e,pow_succ]
    field_simp

theorem root_gain {w : Word} {y t : ℕ} (p : Root w y) (l : w.length≤t) :
    gain w ≤ U t y := by
  induction t, l using Nat.le_induction with
  | base =>
    rw [gain,U]
    exact div_le_div_of_nonneg_right (by exact_mod_cast p.profile_le) (by positivity)
  | succ t _ ih => exact ih.trans (U_le_next _ _)

abbrev Entry := Σ _ : ℕ, Word

noncomputable def pool (n : ℕ) : Finset Entry := (range n).sigma keep

theorem pool_mass (n : ℕ) :
    (n:ℝ)/10 ≤ ∑ p ∈ pool n, weight p.2 := by
  rw [pool,sum_sigma]
  calc
    _ = ∑ _i ∈ range n, (1/10:ℝ) := by simp; ring
    _ ≤ _ := sum_le_sum (fun i _ => kept_mass i)

theorem pool_info {n : ℕ} {p : Entry} (h : p ∈ pool n) :
    p.2 ∈ keep p.1 ∧ ones p.2 ≤ 100*n ∧ p.2.length≤200*n ∧
    ∃ i ∈ range (100*n), Tag i p.2 := by
  obtain ⟨l,g⟩ := mem_sigma.mp h
  have j := mem_range.mp l
  obtain ⟨c,k⟩ := kept_data g
  have d := k.length
  obtain ⟨i,r,t⟩ := exists_tag (mem_filter.mp g).1 (by unfold level; omega)
  unfold level at *
  exact ⟨g,by omega,by omega,i,mem_range.mpr (by omega),t⟩

noncomputable def block (n i : ℕ) := (pool n).filter fun p => Tag i p.2

theorem block_bound (n i y : ℕ) :
    (∑ p ∈ block n i, flag p.2 y) ≤ if 2^i<U (200*n) y then 1 else 0 := by
  by_cases h : ∃ p ∈ block n i, Root p.2 y
  · obtain ⟨p,hp,g⟩ := h
    obtain ⟨f,a⟩ := mem_filter.mp hp
    have l := a.1.trans_le (root_gain g (pool_info f).2.2.1)
    rw [sum_eq_single_of_mem p hp,ite_eq_left l]
    · rw [flag,ite_eq_left g]
    intro v hv ne
    obtain ⟨z,b⟩ := mem_filter.mp hv
    rw [flag,ite_eq_right]
    intro u
    obtain ⟨m,q⟩ := separated (pool_info z).1 (pool_info f).1 b a u g
    exact ne (Sigma.ext m (heq_of_eq q))
  rw [sum_eq_zero]
  · split <;> norm_num
  intro p hp
  exact ite_eq_right (fun r => h ⟨p,hp,r⟩)

theorem union_bound (n i : ℕ) :
    (∑ p ∈ block n i, 1 / (3:ℝ)^ones p.2) ≤ P (2^i) := by
  calc
    _ = ∑ p ∈ block n i, average (200*n) (flag p.2) := by
      refine sum_congr rfl fun p hp => (flag_average ?_).symm
      have u := (pool_info (mem_filter.mp hp).1).2.1
      omega
    _ = average (200*n) (fun y => ∑ p ∈ block n i, flag p.2 y) := by
      simp only [average,← sum_div]
      rw [sum_comm]
    _ ≤ chance (200*n) (2^i) := average_le (block_bound n i)
    _ ≤ _ := by
      refine le_ciSup (f:=fun t => chance t (2^i)) ?_ (200*n)
      exact ⟨1,fun _ ⟨t,e⟩ => e ▸ (chance_bounds _ _).2⟩

theorem block_weight (n i : ℕ) :
    (∑ p ∈ block n i, weight p.2) ≤ 4*((2:ℝ)^i)^2*P (2^i) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (union_bound n i)
    (by positivity : 0 ≤ 4*((2:ℝ)^i)^2))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have k : gain p.2 ≤ (2:ℝ)^(i+1) := (mem_filter.mp hp).2.2
  rw [cost,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((2:ℝ)^(i+1))^2 := pow_le_pow_left₀ (gain_pos _).le k _
    _ = _ := by rw [pow_succ]; ring

theorem scales (n : ℕ) :
    (n:ℝ)/10 ≤ 4*∑ i ∈ range (100*n), ((2:ℝ)^i)^2*P (2^i) := by
  apply (pool_mass n).trans
  refine (cover (pool n) (range (100*n)) (fun p => weight p.2) (fun i p => Tag i p.2)
    (fun p => (weight_pos _).le) (fun p h => (pool_info h).2.2.2)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact block_weight n i

theorem positive {K : ℝ} (l : Tendsto (fun s => s^2*P s) atTop (𝓝 K)) :
    1/4000 ≤ K := by
  have a : Tendsto (fun i : ℕ => ((2:ℝ)^i)^2*P (2^i)) atTop (𝓝 K) :=
    l.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have b : Tendsto (fun n : ℕ => 100*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by change n≤100*n; omega) tendsto_id
  refine ge_of_tendsto (a.cesaro.comp b) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith [scales n]

theorem positive_tails :
    ∃ K : ℝ, 1/4000≤K ∧ K≤1 ∧ Tendsto (fun s => s*E s) atTop (𝓝 K) ∧
      Tendsto (fun s => s^2*P s) atTop (𝓝 K) := by
  obtain ⟨K,_,q,a,b⟩ := two_tails
  exact ⟨K,positive b,q,a,b⟩

end CollatzAnalysis.Tilt
