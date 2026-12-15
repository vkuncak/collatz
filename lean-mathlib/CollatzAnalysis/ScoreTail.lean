import CollatzAnalysis.ScorePotential

/-!
# The unfinished piece

The chosen lookahead can exceed the number of steps remaining.
The starting value is then large compared with $2^t$. Bound the
early inputs using $T(y)\ge y/2$ and the last four by the floor.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Collatz.Score Finset

theorem path_add (f : ℕ → ℝ) (s t x : ℕ) :
    path f (s+t) x = path f s x + path f t (walk s x) := by
  simp only [path,sum_range_add,walk,orbit_add]

theorem path_head (f : ℕ → ℝ) (t x : ℕ) :
    path f (t+1) x = f x + path f t (T x) := by
  rw [add_comm, path_add]
  simp [path,walk,orbit]

theorem tail_hi {s t x X : ℕ} (hi : ∀ i < s+t, X ≤ walk i x) :
    ∀ i < t, X ≤ walk i (walk s x) := by
  intro i l
  simpa only [walk,orbit_add] using hi (s+i) (by omega)

theorem odd_le (x : ℕ) : odd x ≤ weight x := by unfold odd;split;exact le_rfl;exact nonneg _

theorem crude {x t : ℕ} (hi : ∀ i < t, 2^32 ≤ walk i x) :
    path odd t x ≤ (t:ℝ) / 2^32 := by
  apply le_trans (b:=∑ _i ∈ range t, (1:ℝ) / 2^32)
  · exact sum_le_sum fun i h => (odd_le _).trans
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hi i (mem_range.mp h)))
  simp [div_eq_mul_inv]

theorem halve {x : ℕ} (p : 0 < x) : weight (T x) ≤ 2*weight x := by
  have a : 0 < (x:ℝ) := by exact_mod_cast p
  have b : 0 < (T x:ℝ) := by exact_mod_cast T_pos p
  have c : (x:ℝ) ≤ 2*T x := by
    exact_mod_cast (show x ≤ 2*T x by unfold T; split <;> omega)
  unfold weight
  field_simp
  linarith

theorem fast {x : ℕ} (p : 0 < x) (t : ℕ) :
    path odd t x ≤ (2^t-1)*weight x := by
  induction t generalizing x with
  | zero => simp [path]
  | succ t ih =>
    rw [path_head,pow_succ]
    have v := mul_le_mul_of_nonneg_left (halve p) (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=t)))
    linarith only [v, odd_le x, ih (T_pos p)]

theorem unfinished {x t : ℕ} (big : 2^32 ≤ x) (hi : ∀ i < t, 2^32 ≤ walk i x)
    (short : t < Score.rank x) : path odd t x ≤ 1/500 := by
  by_cases l : t < 4
  · have u : (t:ℝ) ≤ 4 := by exact_mod_cast l.le
    linarith only [u,crude hi]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt l)
  rw [path_add]
  have h : 2^(s+9) ≤ x :=
    (Nat.pow_le_pow_right (by decide) (show s+9 ≤ Score.rank x+4 by omega)).trans
      (band (n:=28) big).2.1
  have p : 0 < x := by omega
  have hp : (0:ℝ)<x := by exact_mod_cast p
  have b : (2^(s+9):ℝ) ≤ x := by exact_mod_cast h
  rw [pow_add] at b
  have v : (2^s-1)*weight x ≤ 1/512 := by
    unfold weight
    field_simp
    linarith only [b]
  have z := (fast p s).trans v
  have w := crude (tail_hi (s:=s) (t:=4) hi)
  norm_num at w
  linarith only [z,w]

end CollatzAnalysis.ScoreBound
