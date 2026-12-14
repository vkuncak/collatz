import CollatzAnalysis.PowerBounds

/-!
# Which end of the table supplies the weight?

All inequalities concern distinct entries from the given rows.
The numerator through i counts exactly those whose discovery
column is at most i. Constants depend only on the power.
-/

namespace CollatzAnalysis.Powers

open Collatz Collatz.FirstRows Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical

theorem total_pos {N : ℕ} (t : ℕ) {p : ℝ} (a : 0≤p) (n : 2≤N) :
    0 < total p N t := by
  have h := (scale_pos p (show 0<N by omega)).trans_le (initial a n t)
  exact pos_of_mul_pos_right h (scale_nn ..)

theorem light_clock {p : ℝ} (a : 0≤p) (b : p<1) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ r<1 ∧
      ∀ {N i t : ℕ}, 2≤N → 2^t≤N → i≤t →
        1 - total p N i / total p N t ≤ C * r^i := by
  let q := (p+1)/2
  have z : 0<q := by unfold q; linarith
  have e : p≤q := by unfold q; linarith
  have f : q<1 := by unfold q; linarith
  have u := below z f
  have v := positive q
  refine ⟨scale p 3*scale q 2*(factor q/(1-factor q)),factor q,
    mul_pos (mul_pos (scale_pos _ (by decide)) (scale_pos _ (by decide)))
      (div_pos v (by linarith)),v,u,?_⟩
  intro N i t n l h
  rw [sub_div' (total_pos t a n).ne',one_mul]
  apply (div_le_iff₀ (total_pos t a n)).mpr
  have j := light_tail e z f l h
  refine j.trans ?_
  rw [pow_succ]
  have m := mul_le_mul_of_nonneg_right (initial a n t)
    (mul_nonneg (scale_nn q 2) (div_nonneg
      (mul_nonneg (pow_nonneg v.le i) v.le) (sub_nonneg.mpr u.le)))
  exact m.trans_eq (by ring)

noncomputable def large (p : ℝ) := scale p 2 * (factor p/(factor p-1))
noncomputable def small (p : ℝ) := scale p 2 * (5*(1+3^p)) + scale p 3

theorem small_pos (p : ℝ) : 0 < small p :=
  add_pos (mul_pos (scale_pos p (by decide)) (by positivity)) (scale_pos p (by decide))

theorem large_pos {p : ℝ} (a : 1<p) : 0 < large p :=
  mul_pos (scale_pos p (by decide)) (div_pos (positive p) (sub_pos.mpr (above a)))

theorem heavy {N t : ℕ} {p : ℝ} (a : 1<p) (n : 2≤N) (h : 2^t≤N) :
    scale p N * factor p ^ t ≤ small p * total p N t ∧
      total p N t ≤ large p * (scale p N * factor p ^ t) := by
  refine ⟨?_,heavy_upper a h⟩
  have z := (total_pos t (by linarith : 0≤p) n).le
  rw [small,add_mul]
  by_cases u : 0<t
  · exact (lower a.le h u).trans (le_add_of_nonneg_right (mul_nonneg (scale_nn ..) z))
  have t₀ : t=0 := by omega
  subst t
  rw [pow_zero,mul_one]
  exact (initial (by linarith : 0≤p) n _).trans (le_add_of_nonneg_left
    (mul_nonneg (mul_nonneg (scale_nn ..) (by positivity)) z))

theorem heavy_clock {N i t : ℕ} {p : ℝ}
    (a : 1<p) (n : 2≤N) (h : 2^t≤N) (l : i≤t) :
    (factor p)⁻¹ ^ (t-i) / (small p * large p) ≤ total p N i / total p N t ∧
    total p N i / total p N t ≤ (small p * large p) * (factor p)⁻¹ ^ (t-i) := by
  have x := heavy a n h
  have y := heavy a n ((Nat.pow_le_pow_right (by decide : 0<2) l).trans h)
  have v := total_pos t (by linarith : 0≤p) n
  have r := positive p
  have d := mul_pos (small_pos p) (large_pos a)
  have b : factor p ^ t = factor p ^ i * factor p ^ (t-i) := by
    rw [← pow_add,Nat.add_sub_of_le l]
  rw [b] at x
  rw [inv_pow,div_le_div_iff₀ d v,inv_mul_eq_div,div_le_iff₀ (pow_pos r _),
    div_le_iff₀ v,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (pow_pos r _)]
  constructor
  · refine x.2.trans ?_
    have k := mul_le_mul_of_nonneg_right y.1 (mul_nonneg (large_pos a).le (pow_nonneg r.le (t-i)))
    linarith
  · refine (mul_le_mul_of_nonneg_right y.2 (pow_nonneg r.le _)).trans ?_
    rw [mul_assoc,mul_assoc (scale p N)]
    exact (mul_le_mul_of_nonneg_left x.1 (large_pos a).le).trans_eq (by ring)

end CollatzAnalysis.Powers
