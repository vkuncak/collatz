import CollatzAnalysis.BlockStates

/-!
# A finite tradeoff between size and error

Charge skipped positions and departures to the penalty from the
rotation bound. The leftover term grows with the number of input
bits. We have a free parameter controlling the exponential in that
term. We can therefore cover any fixed polynomial size of table.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

variable {n y k A : ℕ} {w : Word} {η : ℝ}

theorem penalty_time (a : Line w (leastInput n y) y) (l : w.length≤n) :
    (n:ℝ) - w.length + thinCount (payRatio n y w) w ≤ 9/2 * penalty n y w := by
  have h := mul_nonneg (sub_nonneg.mpr (ratio_le a l))
    (Nat.cast_nonneg (α:=ℝ) (leastInput n y))
  have p : (w.length:ℝ)≤n := by exact_mod_cast l
  simp only [penalty]
  linarith

theorem time_by_bits (u : 0<η)
    (a : Line w (leastInput n y) y) (l : w.length≤n)
    (d : OwnRow (leastInput n y) w.length) (b : 3*(leastInput n y+n+1)≤2^k) :
    (n:ℝ) ≤ 9/2*editFactor η*penalty n y w + k + ((k:ℝ)+1)*exp (2*η*k) := by
  have g := length_edits u a l d b
  have p := edit_one u
  have r := mul_le_mul_of_nonneg_left (penalty_time a l) (le_trans zero_le_one p)
  have t := mul_le_mul_of_nonneg_right p
    (show 0≤(n:ℝ)-w.length from sub_nonneg.mpr (by exact_mod_cast l))
  linarith

theorem small_remainder (u : 0<η) (k : ℕ) :
    (k:ℝ) + ((k:ℝ)+1)*exp (2*η*k) ≤ 2*(1+η⁻¹)*exp (3*η*k) := by
  have t : (k:ℝ) + 1 ≤ (1+η⁻¹)*exp (η*k) := by
    have v := mul_le_mul_of_nonneg_left (add_one_le_exp (η*k)) (inv_pos.mpr u).le
    rw [mul_add,inv_mul_cancel_left₀ u.ne'] at v
    linarith [inv_pos.mpr u,add_one_le_exp (η*k),
      show 0≤η*k by positivity]
  have h := mul_le_mul_of_nonneg_right t (exp_pos (2*η*k)).le
  rw [mul_assoc (1+η⁻¹),← exp_add,show η*k+2*η*k=3*η*k by ring] at h
  have w := mul_le_mul_of_nonneg_left
    (one_le_exp_iff.mpr (show 0≤2*η*k by positivity)) (show 0≤(k:ℝ)+1 by positivity)
  linarith

theorem poly_bits (m : 18≤n) (a : leastInput n y≤n^A) :
    ∃ k : ℕ, 3*(leastInput n y+n+1)≤2^k ∧ 2^k≤n^(A+2) := by
  have p : 0<n := by omega
  let z := 3*(leastInput n y+n+1)
  refine ⟨z.log2+1,Nat.lt_log2_self.le,?_⟩
  have e : n≤n^(A+1) := by simpa using Nat.pow_le_pow_right p (show 1≤A+1 by omega)
  have f : leastInput n y≤n^(A+1) := a.trans (Nat.pow_le_pow_right p (Nat.le_succ A))
  have g := Nat.log2_self_le (show z≠0 by unfold z; omega)
  rw [pow_succ,pow_succ n (A+1)]
  apply le_trans _ (Nat.mul_le_mul_left _ m)
  unfold z at g ⊢
  omega

noncomputable def tableScale (A : ℕ) := log 2 / (6*(A+2:ℝ))

theorem tableScale_pos (A : ℕ) : 0<tableScale A := by unfold tableScale; positivity

theorem bits_sqrt (m : 18≤n) (h : 2^k≤n^(A+2)) :
    exp (3*tableScale A*k) ≤ √(n:ℝ) := by
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have r := log_le_log (show (0:ℝ)<2^k by positivity)
    (show (2:ℝ)^k ≤ (n:ℝ)^(A+2) by exact_mod_cast h)
  rw [log_pow,log_pow] at r
  push_cast at r
  conv => rhs; rw [← exp_log p,← exp_half]
  rw [exp_le_exp,tableScale]
  field_simp
  linarith

theorem remainder_eventually (η : ℝ) (u : 0<η) :
    ∀ᶠ n : ℕ in atTop, 2*(1+η⁻¹)*√(n:ℝ) ≤ n/2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((4*(1+η⁻¹))^2))] with n h
  have z := (le_sqrt (by positivity) (by positivity)).mpr h
  nlinarith [mul_le_mul_of_nonneg_right z (sqrt_nonneg (n:ℝ)),sq_sqrt (Nat.cast_nonneg n)]

theorem high_penalty (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {y : ℕ} {w : Word}, Line w (leastInput n y) y →
      w.length≤n → OwnRow (leastInput n y) w.length → leastInput n y≤n^A →
      (n:ℝ) ≤ 9*editFactor (tableScale A)*penalty n y w := by
  have h := tableScale_pos A
  filter_upwards [eventually_ge_atTop 18, remainder_eventually _ h] with n m u
  intro y w a l d g
  obtain ⟨k,b,v⟩ := poly_bits m g
  have r := time_by_bits h a l d b
  have s := (small_remainder h k).trans
    ((mul_le_mul_of_nonneg_left (bits_sqrt m v)
    (show 0≤2*(1+(tableScale A)⁻¹) by positivity)).trans u)
  linarith

noncomputable def tableGap (A : ℕ) := 1/(72*editFactor (tableScale A))

theorem tableGap_pos (A : ℕ) : 0<tableGap A := by
  have g := lt_of_lt_of_le zero_lt_one (edit_one (tableScale_pos A))
  unfold tableGap
  positivity

theorem gap_from_penalty {p : ℝ} (u : (n:ℝ) ≤ 9*editFactor (tableScale A)*p) :
    2*tableGap A*n ≤ p/4 := by
  have h := lt_of_lt_of_le zero_lt_one (edit_one (tableScale_pos A))
  unfold tableGap
  field_simp
  linarith

theorem polynomial_error (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ y, leastInput n y≤n^A →
      (excess n y:ℝ) ≤ (slope3-tableGap A)*n := by
  have h := tableGap_pos A
  have e := half_pos h
  obtain ⟨K,_,u⟩ := charged_law e
  filter_upwards [high_penalty A,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (K/(tableGap A/2)))]
    with n d q
  intro y b
  obtain ⟨w,a,l,o⟩ := short_witness n y
  have t := gap_from_penalty (d a l o b)
  have f := (div_le_iff₀ e).mp q
  linarith [u a l]

theorem polynomial_table (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ v s, v≤n^A → s≤n →
      (excess n (walk s v):ℝ) ≤ (slope3-tableGap A)*n := by
  filter_upwards [polynomial_error A] with n h
  intro v s a l
  exact h _ ((input_le l rfl).trans a)

theorem needs_large_inputs {n y : ℕ → ℕ} (g : Tendsto n atTop atTop)
    (e : Tendsto (fun i => (excess (n i) (y i):ℝ)/n i) atTop (𝓝 slope3))
    (A : ℕ) :
    ∀ᶠ i in atTop, n i^A < leastInput (n i) (y i) := by
  filter_upwards [g.eventually (polynomial_error A),
    g.eventually (eventually_gt_atTop 0),
    e.eventually (Ioi_mem_nhds (sub_lt_self slope3 (tableGap_pos A)))] with i f p h
  have r := (lt_div_iff₀ (show (0:ℝ)<n i by positivity)).mp h
  exact lt_of_not_ge fun u => not_le_of_gt r (f (y i) u)

end CollatzAnalysis.Survival
