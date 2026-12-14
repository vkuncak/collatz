import CollatzAnalysis.BinomialPairs
import CollatzAnalysis.FiniteLimits

/-!
# A moving cutoff close to the mean

A single binomial mass is $O(1/\sqrt n)$. The scores in an
interval of length $d$ occupy at most $d/\log 3+1$ consecutive
sites. This extends the midpoint from multiples of four to
arbitrary lengths and cuts $o(\sqrt n)$ away from the mean.
-/

namespace CollatzAnalysis.Visits

open Real Finset Filter Topology

theorem bin_oscillation (n : ℕ) {x y : ℝ} (p : x≤y) :
    |bin n x - bin n y| ≤ (|x-y|/log 3 + 1)*(2/width n) := by
  let S := (range (n+1)).filter (fun h : ℕ => x≤h*log 3-n*log 2 ∧ h*log 3-n*log 2<y)
  have l := log_pos (by norm_num : (1:ℝ)<3)
  have z := width_pos n
  have eq : bin n x - bin n y = ∑ h ∈ S, mass n h := by
    rw [bin_sum,bin_sum,← sum_sub_distrib]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> grind
  rw [eq,abs_of_nonneg (sum_nonneg (fun _ _ => mass_nonneg ..))]
  have c : (S.card:ℝ) ≤ |x-y|/log 3 + 1 := by
    rcases S.eq_empty_or_nonempty with e|e
    · rw [e,card_empty,Nat.cast_zero];positivity
    have a := (mem_filter.mp (min'_mem S e)).2.1
    have b := (mem_filter.mp (max'_mem S e)).2.2
    have k : S ⊆ Icc (S.min' e) (S.max' e) :=
      fun i h => mem_Icc.mpr ⟨min'_le _ _ h,le_max' _ _ h⟩
    have u := card_le_card k
    rw [Nat.card_Icc] at u
    have m : S.min' e ≤ S.max' e + 1 :=
      (min'_le _ _ (max'_mem _ e)).trans (Nat.le_succ _)
    have v := (Nat.cast_le (α:=ℝ)).mpr u
    push_cast [Nat.cast_sub m] at v
    rw [abs_of_nonpos (sub_nonpos.mpr p),← sub_le_iff_le_add,le_div_iff₀ l]
    linarith [mul_le_mul_of_nonneg_right v l.le]
  apply le_trans _ (mul_le_mul_of_nonneg_right c (by positivity))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  exact fun i _ => mass_bound n i

theorem bin_modulus (n : ℕ) (x y : ℝ) :
    |bin n x - bin n y| ≤ (|x-y|/log 3 + 1)*(2/width n) := by
  rcases le_total x y with l|l
  · exact bin_oscillation n l
  rw [abs_sub_comm,abs_sub_comm x]
  exact bin_oscillation n l

noncomputable def middle (n : ℕ) := bin n (speed*n)

theorem middle_step (n : ℕ) : |middle (n+1) - middle n| ≤ 4/width n := by
  have z := width_pos n
  have l := log_pos (by norm_num : (1:ℝ)<3)
  have h (x : ℝ) (p : |x-speed*n|≤log 3) : |bin n x-middle n| ≤ 4/width n := by
    apply (bin_modulus n x (speed*n)).trans
    have e := (div_le_one l).mpr p
    have a := mul_le_mul_of_nonneg_right (add_le_add e (le_refl 1)) (by positivity : 0≤2/width n)
    apply a.trans_eq
    ring
  have r := h (speed*(n+1:ℕ)+log 2) (by
    rw [speed_formula]
    push_cast
    exact abs_le.mpr (by constructor <;> linarith))
  have s := h (speed*(n+1:ℕ)-log (3/2)) (by
    rw [speed_formula, log_div (by norm_num) (by norm_num)]
    push_cast
    exact abs_le.mpr (by constructor <;> linarith))
  rw [middle,bin_succ]
  rw [abs_le] at r s ⊢
  constructor <;> linarith

theorem middle_near {m n : ℕ} (h : m≤n) :
    |middle n - middle m| ≤ ((n:ℝ)-m)*(4/width m) := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n l ih =>
    have a : width m ≤ width n := by unfold width; gcongr
    have b := (middle_step n).trans
      (div_le_div_of_nonneg_left (by norm_num) (width_pos _) a)
    rw [abs_le] at b ih ⊢
    push_cast
    constructor <;> linarith

theorem middle_limit : Tendsto middle atTop (𝓝 (1/2)) := by
  have t : Tendsto (fun n : ℕ => n/4) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (4*m)] with n h
    omega
  have l : Tendsto (fun n => middle (4*(n/4))) atTop (𝓝 (1/2)) := four_limit.comp t
  have e : Tendsto (fun n => middle n - middle (4*(n/4))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((width_top.comp (four_top.comp t)).const_div_atTop 12)
    filter_upwards with n
    rw [Real.norm_eq_abs]
    apply (middle_near (show 4*(n/4)≤n by omega)).trans
    have a : (n:ℝ) ≤ (↑(4*(n/4):ℕ):ℝ)+3 := by exact_mod_cast (by omega : n≤4*(n/4)+3)
    have p := width_pos (4*(n/4))
    simp only [Function.comp_apply]
    field_simp
    linarith
  simpa only [sub_add_cancel,zero_add] using e.add l

theorem binomial_midpoint : BinomialLimit 0 (1/2) := by
  intro n y l g
  have a := ((g.abs.div_const (log 3)).add ((width_top.comp l).const_div_atTop 1)).mul_const 2
  rw [abs_zero,zero_div,zero_add,zero_mul] at a
  have e : Tendsto (fun t => bin (n t) (y t)-middle (n t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ a
    filter_upwards with t
    rw [Real.norm_eq_abs]
    apply (bin_modulus (n t) (y t) (speed*n t)).trans_eq
    simp only [Function.comp_apply,abs_div,abs_of_pos (width_pos _)]
    ring
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using e.add (middle_limit.comp l)

/-- For the actual starts below $16^n$, count distinct destinations at
least $27^n$ through step $4n$. The factor $K$ is the same one as in
the two high tails. No external premise or native computation. -/
theorem central_unconditional :
    ∃ K : ℝ, 1/4000≤K ∧ K≤1 ∧ Tendsto (fun s => s*E s) atTop (𝓝 K) ∧
      Tendsto (fun n => Table.central n * ((27:ℝ)/256)^n) atTop (𝓝 (K/2)) :=
  Table.central_limit binomial_midpoint

/-- At any offset negligible compared to the width, this is the same
limit as at the center. This includes every fixed factor in height. -/
theorem table_midpoint {N : ℕ → ℕ} (p : Table.Fits N) {K : ℝ}
    (l : Tendsto (fun s => s*E s) atTop (𝓝 K)) {x : ℕ → ℝ}
    (h : Tendsto (fun t => (x t-speed*t)/width t) atTop (𝓝 0)) :
    Tendsto (fun t => Table.scaledCount (N t) t (x t)) atTop (𝓝 (K/2)) := by
  simpa only [mul_one_div] using p.transition l binomial_midpoint h

end CollatzAnalysis.Visits
