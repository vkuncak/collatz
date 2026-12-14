import CollatzAnalysis.NearMaximum
import CollatzAnalysis.BinomialMidpoint

/-!
# The boundary needs a square-root factor

The scaled height count at the midpoint has a positive
limit. In the same units the binomial coefficient tends to
zero. We obtain the factor separating the two counts without
Stirling's formula, by bounding the ratio of successive
central binomial masses from both sides.
-/

namespace CollatzAnalysis.Near

open Real Filter Topology Visits

theorem four_lower {x : ℝ} (p : 0≤x) :
    6*x+1 ≤ fourRatio x ^ 2 * (6*(x+1)+1) := by
  rw [fourRatio,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),← sub_nonneg]
  ring_nf
  positivity

theorem four_floor (n : ℕ) : 1 ≤ Visits.mass (4*n) (3*n)^2*(6*(n:ℝ)+1) := by
  induction n with
  | zero => norm_num [Visits.mass]
  | succ n ih =>
    rw [four_next,mul_pow,mul_assoc]
    push_cast
    exact ih.trans (mul_le_mul_of_nonneg_left (four_lower (by positivity)) (sq_nonneg _))

noncomputable def peak (n : ℕ) := Visits.mass (4*n) (3*n) * width n

theorem peak_floor (n : ℕ) : 1/3 ≤ peak n := by
  have t := four_floor n
  have a := mass_nonneg (4*n) (3*n)
  have b := width_pos n
  rw [peak]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,width_sq]
  nlinarith [mul_nonneg (sq_nonneg (Visits.mass (4*n) (3*n))) (show 0≤(n:ℝ) by positivity)]

theorem peak_steps : Antitone peak := by
  apply antitone_nat_of_succ_le
  intro n
  have a := mass_nonneg (4*n) (3*n)
  have b := width_pos n
  unfold peak
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,width_sq,width_sq,four_next,mul_pow,mul_assoc]
  push_cast
  rw [show (n:ℝ)+1+1=n+2 by ring]
  exact mul_le_mul_of_nonneg_left (four_decay (by positivity)) (sq_nonneg _)

theorem peak_tends : ∃ L : ℝ, 0<L ∧ Tendsto peak atTop (𝓝 L) := by
  have b : BddBelow (Set.range peak) := ⟨1/3,by rintro _ ⟨n,rfl⟩; exact peak_floor n⟩
  have l := tendsto_atTop_ciInf peak_steps b
  exact ⟨_,lt_of_lt_of_le (by norm_num : (0:ℝ)<1/3) (ge_of_tendsto' l peak_floor),l⟩

theorem previous (n : ℕ) (p : 0<n) :
    4*(4*n-1).choose (3*n)=(4*n).choose (3*n) := by
  have a := Nat.choose_mul_succ_eq (4*n-1) (3*n)
  rw [Nat.sub_add_cancel (by omega),show 4*n-3*n=n by omega] at a
  apply Nat.eq_of_mul_eq_mul_right p
  rwa [mul_comm 4,mul_assoc]

theorem peak_eq (n : ℕ) (p : 0<n) : peak n =
    4*(((4*n-1).choose (3*n)):ℝ)*width n*((27:ℝ)/256)^n := by
  rw [peak,Visits.mass,← previous n p,Nat.cast_mul,Nat.cast_ofNat,pow_mul,pow_mul,
    show (3:ℝ)^3=27 by norm_num,show (4:ℝ)^4=256 by norm_num,div_pow]
  ring

theorem center_high {n : ℕ} (p : 0<n) :
    (high 1 (4*n-1) (3*n)).card=Table.central n := by
  rw [high,Table.central,Nat.sub_add_cancel (by omega),one_mul,one_mul,pow_mul,pow_mul]
  rfl

theorem center_factor : ∃ c : ℝ, 0<c ∧
    Tendsto (fun n : ℕ => (Table.central n:ℝ)/(((4*n-1).choose (3*n):ℝ)*width n))
      atTop (𝓝 c) := by
  obtain ⟨K,p,_,_,l⟩ := central_unconditional
  obtain ⟨L,u,r⟩ := peak_tends
  have q : 0<K := by linarith
  have w := (l.const_mul 4).div r u.ne'
  refine ⟨_,by exact (div_pos (mul_pos (by norm_num : (0:ℝ)<4)
    (div_pos q (by norm_num : (0:ℝ)<2))) u),?_⟩
  apply w.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Pi.div_apply,peak_eq _ hn]
  have a : 0<((4*n-1).choose (3*n):ℝ) := by
    exact_mod_cast Nat.choose_pos (show 3*n≤4*n-1 by omega)
  have b := width_pos n
  field_simp

theorem center_unbounded :
    Tendsto (fun n : ℕ => ((high 1 (4*n-1) (3*n)).card:ℝ)/((4*n-1).choose (3*n):ℝ))
      atTop atTop := by
  obtain ⟨c,p,l⟩ := center_factor
  apply (l.pos_mul_atTop p width_top).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [center_high hn,← div_div,div_mul_cancel₀ _ (width_pos n).ne']

end CollatzAnalysis.Near
