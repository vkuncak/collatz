import CollatzAnalysis.ThreeClocks
import Collatz.ThreeHigh

/-!
# Can just a few extremes carry the power sum?

Over one binary period a set of d entries contributes at
most a constant times d·(3^p/(1+3^p))^t of the p-th power
sum, for each fixed p ≥ 1. No single row can carry a
positive share in the limit, even at a large fixed power.
-/

namespace CollatzAnalysis.Powers

open Collatz Collatz.FirstRows Collatz.ResidueProduct Table Finset Filter Topology

theorem one_period_height {y t : ℕ} (e : y ∈ destinations (2^t) t) :
    y < 3^t := by
  rw [destinations,List.mem_toFinset,all_seen] at e
  obtain ⟨x,i,l,h,rfl⟩ := e
  obtain ⟨w,a,b⟩ := path_word x i
  have u : x<2^w.length*2^(t-i) := by rwa [a,← pow_add,Nat.add_sub_of_le h]
  have o : ones w ≤ i := by rw [← a]; exact List.count_le_length
  refine (b.bound u).trans_le ?_
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) o)
    (Nat.pow_le_pow_left (by decide : 2≤3) (t-i)))
  rw [← pow_add,Nat.add_sub_of_le h]

noncomputable def bias (p : ℝ) := (3:ℝ)^p / (1+3^p)

theorem bias_mem (p : ℝ) : 0<bias p ∧ bias p<1 := by
  unfold bias
  exact ⟨by positivity,(div_lt_one (by positivity : 0<1+(3:ℝ)^p)).mpr (by linarith)⟩

theorem few {p : ℝ} (a : 1≤p) {t : ℕ} (h : 0<t)
    {S : Finset ℕ} (e : S ⊆ destinations (2^t) t) :
    mass p S / total p (2^t) t ≤ 5*(1+3^p)*S.card*bias p ^ t := by
  have n : 2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0<2) h
  have v : 0≤p := by linarith
  have q : mass p S ≤ (S.card:ℝ)*((3:ℝ)^p)^t := by
    calc
      _ ≤ ∑ _y ∈ S, ((3:ℝ)^t)^p := sum_le_sum fun y m => Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (one_period_height (e m)).le) v
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,← Real.rpow_natCast_mul (by norm_num),mul_comm (t:ℝ),
          Real.rpow_mul_natCast (by norm_num)]
  have r : (1+(3:ℝ)^p)^t ≤ 5*(1+3^p)*total p (2^t) t := by
    cases t with
    | zero => omega
    | succ t =>
      have g := whole_lower a 1 t
      rw [scale_step] at g
      simpa only [scale,Nat.cast_one,Real.one_rpow,one_mul] using g
  rw [div_le_iff₀ (total_pos _ v n)]
  have j := (bias_mem p).1
  have b : ((3:ℝ)^p)^t = bias p ^ t * (1+3^p)^t := by
    rw [← mul_pow,bias,div_mul_cancel₀ _ (by positivity)]
  rw [b] at q
  refine q.trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left r (by positivity : 0≤(S.card:ℝ)*bias p ^ t)).trans_eq (by ring)

theorem sparse {p : ℝ} (a : 1≤p) {S : ℕ → Finset ℕ}
    (e : ∀ᶠ t in atTop, S t ⊆ destinations (2^t) t)
    (h : Tendsto (fun t => ((S t).card:ℝ)*bias p ^ t) atTop (𝓝 0)) :
    Tendsto (fun t => mass p (S t) / total p (2^t) t) atTop (𝓝 0) := by
  have u := h.const_mul (5*(1+3^p))
  rw [mul_zero] at u
  refine squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (mass_nn ..) (mass_nn ..)) ?_ u
  filter_upwards [e,eventually_gt_atTop (0:ℕ)] with t f g
  rw [← mul_assoc]
  exact few a g f

end CollatzAnalysis.Powers
