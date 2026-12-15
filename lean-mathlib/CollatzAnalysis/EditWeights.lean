import CollatzAnalysis.BlockEdits

/-!
# Weighted enumeration of the blocks

A code consists of the rank of a reference block and a subset of
positions to flip. Give a set of d flips weight z^d. Summing all
weights costs at most (k+1)(1+z)^k. Use the tangent at zero of
the exponential function to charge for an average edit budget.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

variable {A : ℕ → ℤ} {I : Finset ℕ} {k s : ℕ} {z t η : ℝ}

theorem weight_codes (k : ℕ) (z : ℝ) :
    (∑ p ∈ range (k+1) ×ˢ (range k).powerset, z ^ p.2.card) =
      (k+1:ℝ)*(1+z)^k := by
  have h : (∑ s ∈ (range k).powerset, z^s.card)=(1+z)^k := by
    simpa using (prod_one_add (range k) (f:=fun _ => z)).symm
  simp [sum_product,h]

theorem weight_edits (d : DistinctAt A I k) (a b : ℝ) (p : 0≤z) :
    (∑ i ∈ I, z^(edits A (staircase a b) i k).card) ≤
      (k+1:ℝ)*(1+z)^k := by
  rw [← weight_codes k z,← sum_image (f:=fun r : ℕ × Finset ℕ => z^r.2.card)
    (edit_inj d a b)]
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro y h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (rank_le ..)),
    mem_powerset.mpr (filter_subset ..)⟩

theorem cost_free (d : DistinctAt A I k) (a b : ℝ)
    (sub : I⊆range (s-k)) (zero : departures A (staircase a b) s=0) :
    I.card≤k+1 := by
  have h := weight_edits d a b (z:=0) le_rfl
  have e := edit_budget sub A (staircase a b)
  rw [zero,mul_zero] at e
  have f (i) (hi : i ∈ I) : (edits A (staircase a b) i k).card=0 := by
    have v := single_le_sum (f:=fun j => (edits A (staircase a b) j k).card)
      (by intros; omega) hi
    exact Nat.eq_zero_of_le_zero (v.trans e)
  rw [sum_congr (g:=fun _ => (1:ℝ)) rfl (fun i m => by rw [f i m,pow_zero])] at h
  simp at h
  exact_mod_cast h

theorem tangent_bound (t η : ℝ) (k u : ℕ) :
    1+η*k ≤ exp (η*k) * (exp (-t))^u + t*u := by
  have e := add_one_le_exp (η*k+u*(-t))
  rw [exp_add,exp_natCast_mul] at e
  linarith

theorem edit_tangent (d : DistinctAt A I k) (a b : ℝ) (sub : I⊆range (s-k))
    (p : 0≤t) (q : 2*t*departures A (staircase a b) s ≤ η*I.card) :
    (I.card:ℝ) ≤ ((k:ℝ)+1)*exp (η*k)*(1+exp (-t))^k := by
  have h := sum_le_sum (s:=I)
    (fun i _ => tangent_bound t η k (edits A (staircase a b) i k).card)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum] at h
  have c : (↑(∑ i ∈ I, (edits A (staircase a b) i k).card):ℝ) ≤
      2*(k:ℝ)*departures A (staircase a b) s := by
    exact_mod_cast edit_budget sub A (staircase a b)
  have w := mul_le_mul_of_nonneg_left (weight_edits d a b (exp_pos (-t)).le)
    (exp_pos (η*k)).le
  have u := mul_le_mul_of_nonneg_left c p
  have v := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) k)
  linarith

theorem edit_dichotomy (d : DistinctAt A I k) (a b : ℝ) (sub : I⊆range (s-k))
    (p : 0≤t) (q : exp (-t) ≤ η) :
    η*I.card ≤ 2*t*departures A (staircase a b) s ∨
      (I.card:ℝ) ≤ ((k:ℝ)+1)*exp (2*η*k) := by
  rcases le_total (η*I.card) (2*t*departures A (staircase a b) s) with e|e
  · exact .inl e
  right
  refine (edit_tangent d a b sub p e).trans ?_
  have g : 1+exp (-t)≤exp η := by linarith [add_one_le_exp η]
  rw [show 2*η*k=η*k+k*η by ring,exp_add,exp_natCast_mul,mul_assoc]
  gcongr

noncomputable def editFactor (η : ℝ) := 1+2*log (1+η⁻¹)/η

theorem edit_one (u : 0<η) : 1≤editFactor η := by
  have v := log_nonneg (show 1≤1+η⁻¹ by simp [u.le])
  unfold editFactor
  exact le_add_of_nonneg_right (by positivity)

theorem edit_size (a b : ℝ)
    (d : DistinctAt A (startsAt A (staircase a b) s k) k) (u : 0<η) :
    (s:ℝ) ≤ k + editFactor η*departures A (staircase a b) s +
      ((k:ℝ)+1)*exp (2*η*k) := by
  have p := log_nonneg (show 1≤1+η⁻¹ by simp [u.le])
  have q : exp (-log (1+η⁻¹)) ≤ η := by
    rw [exp_neg,exp_log (by positivity),inv_le_iff_one_le_mul₀ (by positivity)]
    rw [mul_add,mul_one,mul_inv_cancel₀ u.ne']
    linarith
  have sub : startsAt A (staircase a b) s k ⊆ range (s-k) := filter_subset ..
  have h : (s:ℝ) ≤ k + (departures A (staircase a b) s:ℝ) +
      (startsAt A (staircase a b) s k).card := by
    exact_mod_cast starts_lower A (staircase a b) s k
  rcases edit_dichotomy d a b sub p q with r|r
  · have c := (le_div_iff₀' u).mpr r
    rw [editFactor,add_mul,div_mul_eq_mul_div]
    linarith [show 0≤((k:ℝ)+1)*exp (2*η*k) by positivity]
  · have f := mul_le_mul_of_nonneg_right (edit_one u)
      (Nat.cast_nonneg (α:=ℝ) (departures A (staircase a b) s))
    linarith

end CollatzAnalysis.Survival
