import CollatzAnalysis.PositiveDrift

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real

/-!
# A finite signal for leaving a bounded interval

For two equal-length paths set $x=c/(3^a+3^b)$ and
$d=(3^a-3^b)/(3^a+3^b)$, where $a,b$ count remaining
rises and $c$ is the signed offset. Matching even steps
send $x$ to $x/2$, matching odd steps to $(3x+d)/2$.
In either case $d$ stays the same.

The mark records the best discounted chance of forcing
a large absolute value by prescribing matching pairs.
Missing edges can only make the weight estimate stronger.
-/

def mark (R f : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, _ => if R≤|x| then 1 else 0
  | k+1, x, d => if R≤|x| then 1 else
      f * max (mark R f k (x/2) d) (mark R f k ((3*x+d)/2) d)

variable {R f x d : ℝ}

theorem mark_high (h : R≤|x|) (k : ℕ) : mark R f k x d=1 := by
  cases k <;> simp [mark,h]

theorem mark_range (hf : 0≤f) (lf : f≤1) (k : ℕ) (x d : ℝ) :
    0≤mark R f k x d ∧ mark R f k x d≤1 := by
  induction k generalizing x with
  | zero => rw [mark];split <;> norm_num
  | succ k ih =>
    rw [mark]
    split
    · norm_num
    have a := ih (x/2)
    have b := ih ((3*x+d)/2)
    exact ⟨mul_nonneg hf (le_max_of_le_left a.1),
      (mul_le_mul_of_nonneg_left (max_le a.2 b.2) hf).trans (by simpa using lf)⟩

theorem mark_step (hf : 0≤f) (k : ℕ) (x d : ℝ) :
    mark R f k x d≤mark R f (k+1) x d := by
  induction k generalizing x with
  | zero =>
    rw [mark,mark]
    split
    · exact le_rfl
    exact mul_nonneg hf (le_max_of_le_left (by rw [mark];split <;> norm_num))
  | succ k ih =>
    conv => rhs; rw [mark]
    conv => lhs; rw [mark]
    split
    · exact le_rfl
    exact mul_le_mul_of_nonneg_left (max_le_max (ih _) (ih _)) hf

theorem mark_low {k : ℕ} (hf : 0≤f) (h : |x|<R) :
    mark R f k x d≤f * max (mark R f k (x/2) d) (mark R f k ((3*x+d)/2) d) := by
  exact (mark_step hf k x d).trans_eq (by rw [mark,ite_eq_right (not_le.mpr h)])

theorem mark_up (hf : 0≤f) (lf : f≤1) (ld : |d|≤1) (k : ℕ)
    (e : R+1 ≤ |x+d| * (3/2:ℝ)^k) : f^k≤mark R f k x d := by
  induction k generalizing x with
  | zero =>
    have a := abs_add_le x d
    rw [pow_zero,mul_one] at e
    rw [mark_high (by linarith : R≤|x|),pow_zero]
  | succ k ih =>
    rw [mark]
    split
    · exact pow_le_one₀ hf lf
    rw [pow_succ']
    apply mul_le_mul_of_nonneg_left _ hf
    refine le_max_of_le_right (ih ?_)
    rw [show (3*x+d)/2+d=3/2*(x+d) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
    rw [pow_succ] at e
    exact e.trans_eq (by ring)

theorem mark_down (hf : 0≤f) (lf : f≤1) (hd : 1/2≤|d|) (ld : |d|≤1) {k : ℕ}
    (hk : R+1≤1/4*(3/2:ℝ)^k) (j : ℕ) (e : |x|≤1/4*(2:ℝ)^j) :
    f^(k+j)≤mark R f (k+j) x d := by
  induction j generalizing x with
  | zero =>
    rw [pow_zero,mul_one] at e
    have v := abs_add_le (x+d) (-x)
    rw [show x+d+ -x=d by ring,abs_neg] at v
    exact mark_up hf lf ld k
      (hk.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  | succ j ih =>
    rw [← Nat.add_assoc,mark]
    split
    · exact pow_le_one₀ hf lf
    rw [pow_succ']
    apply mul_le_mul_of_nonneg_left _ hf
    refine le_max_of_le_left (ih ?_)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [pow_succ] at e
    linarith

theorem mark_uniform (R : ℝ) (hf : 0≤f) (lf : f≤1) :
    ∃ L : ℕ, ∀ x d : ℝ, |d|≤1 → (1/2≤|d| ∨ (d=0 ∧ 1/2≤|x|)) →
      f^L≤mark R f L x d := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (4*R) (by norm_num : 1<(2:ℝ))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (4*(R+1)) (by norm_num : 1<(3/2:ℝ))
  refine ⟨k+j,?_⟩
  intro x d ld h
  by_cases r : R≤|x|
  · rw [mark_high r]
    exact pow_le_one₀ hf lf
  rcases h with h|⟨rfl,g⟩
  · exact mark_down hf lf h ld (by linarith) j (by linarith)
  refine mark_up hf lf ld (k+j) ?_
  rw [add_zero]
  have b := pow_le_pow_right₀ (by norm_num : 1≤(3/2:ℝ)) (Nat.le_add_right k j)
  exact le_trans (by linarith : R+1≤1/4*(3/2:ℝ)^k)
    (mul_le_mul (by linarith) b (by positivity) (by positivity))

end

end CollatzAnalysis.Survival
