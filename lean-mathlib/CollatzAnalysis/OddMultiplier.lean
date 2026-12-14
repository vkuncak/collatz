import CollatzAnalysis.CirclePairs
import CollatzAnalysis.RiseMixing

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# The inverse multiplier from the low bits

At binary depth l ≥ 3 the powers of 3 fill exactly one
quarter of the residues. We use this only to bound a second
moment by four times the second moment over all multipliers.
-/

variable {M P : ℕ} [NeZero M]

theorem exact_order (n : ℕ) :
    orderOf (3:ZMod (2^(n+3))) = 2^(n+1) := by
  apply orderOf_eq_prime_pow
  · cases n with
    | zero => decide +kernel
    | succ n =>
      obtain ⟨u,odd,e⟩ := PowerLift.period n
      have p := congrArg (fun v : ℕ => (v : ZMod (2^(n+1+3)))) e
      push_cast at p
      rw [p]
      intro h
      have q : (((2^(n+3)*u:ℕ)):ZMod (2^(n+1+3))) = 0 := by
        push_cast
        exact add_left_cancel (h.trans (add_zero _).symm)
      rw [ZMod.natCast_eq_zero_iff,show n+1+3=n+3+1 by omega,pow_succ] at q
      have r := (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(n+3)) q)
      have := Nat.mod_eq_zero_of_dvd r
      omega
  · obtain ⟨u,_,e⟩ := PowerLift.period n
    have p := congrArg (fun v : ℕ => (v : ZMod (2^(n+3)))) e
    have q := ZMod.natCast_self (2^(n+3))
    push_cast at p q
    rwa [q,zero_mul,add_zero] at p

def back (M P h : ℕ) : ZMod M := 3^(P-h%P)

theorem back_period (M P h : ℕ) : back M P (h+P) = back M P h := by
  simp [back]

omit [NeZero M] in
theorem inverse (hp : 0<P) (e : orderOf (3:ZMod M) = P) (h : ℕ) :
    back M P h * 3^h = (1 : ZMod M) := by
  have a := pow_mod_orderOf (3:ZMod M) h
  have b := pow_orderOf_eq_one (3:ZMod M)
  rw [e] at a b
  rw [back,← a,← pow_add,Nat.sub_add_cancel (Nat.mod_lt h hp).le,b]

omit [NeZero M] in
theorem distinct_back (hp : 0<P) (e : orderOf (3:ZMod M) = P) :
    Set.InjOn (back M P) (range P) := by
  intro i hi j hj eq
  have q := inverse hp e i
  rw [eq] at q
  have r : (3:ZMod M)^i = 3^j := by
    calc
      _ = (back M P j * 3^j)*3^i := by rw [inverse hp e,one_mul]
      _ = (back M P j * 3^i)*3^j := by ring
      _ = 3^j := by rw [q,one_mul]
  exact pow_injOn_Iio_orderOf (x:=(3:ZMod M))
    (by rw [e]; exact mem_range.mp hi) (by rw [e]; exact mem_range.mp hj) r

theorem subgroup_square (hp : 0<P) (e : orderOf (3:ZMod M) = P)
    (h : M=4*P) (f : ZMod M → ℝ) :
    ((∑ j ∈ range P, f (back M P j))/(P:ℝ))^2 ≤
      4 * (flat M).mean (fun a => f a ^ 2) := by
  let L : Law ℕ := ⟨range P, fun _ => (P:ℝ)⁻¹, fun _ => by positivity, by
    rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]⟩
  have le := L.sq_le (fun j => f (back M P j))
  simp only [L,Law.mean,← sum_div,← div_eq_inv_mul] at le
  apply le.trans
  rw [flat_mean,← mul_div_assoc]
  have v : (M:ℝ) = 4*P := by exact_mod_cast h
  rw [v,mul_div_mul_left _ _ (by norm_num : (4:ℝ)≠0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_image (f:=fun a => f a ^ 2) (distinct_back hp e)]
  exact sum_le_univ_sum_of_nonneg fun i => sq_nonneg _

theorem subgroup_limit {z : ℝ} (hz : 0<z)
    (hp : 0<P) (e : orderOf (3:ZMod M) = P) (h : M=4*P) (f : ZMod M → ℝ)
    (j : ℕ) {B : ℝ} (b : (flat M).mean (fun a => f a ^ 2) ≤ B) :
    ∃ a : ℝ, a ≤ 2*√B ∧
      Tendsto (fun n => (draw hz n).mean fun u => f (back M P (j+ones u))) atTop (𝓝 a) := by
  refine ⟨_,?_,shifted_rise_limit (g:=fun n => f (back M P n)) hz hp
    (fun n => congrArg f (back_period M P n)) j⟩
  have u := (subgroup_square hp e h f).trans (mul_le_mul_of_nonneg_left b (by norm_num))
  have a := Real.sqrt_le_sqrt u
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (by norm_num),show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num] at a
  exact (le_abs_self _).trans a

end

end CollatzAnalysis.Mixing
