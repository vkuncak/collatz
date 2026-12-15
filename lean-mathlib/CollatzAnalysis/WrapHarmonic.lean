import CollatzAnalysis.WrapResidues

/-!
# What is the total weight of the high parts?

Use the reciprocal weight $1/x$ (`Machine.wt`). Partition
the positive integers below $2^{31}$ by bit length.
The singleton 1 contributes one. Each block $[2a,4a)$
contributes at most $1/2+1/3$ by splitting at $3a$
(`Machine.block`). Hence these 31 bit lengths cost at
most $1+30(5/6)=26$.
-/

namespace CollatzAnalysis.Machine

open Finset
noncomputable section

def wt (x : ℕ) := (1:ℝ)/x

theorem wt_nonneg (x : ℕ) : 0 ≤ wt x := by unfold wt; positivity

theorem interval {a b : ℕ} (p : 0 < a) (l : a ≤ b) :
    ∑ i ∈ Ico a b, wt i ≤ ((b:ℝ)-a)/a := by
  apply le_trans (b:=∑ _i ∈ Ico a b, wt a)
  · apply sum_le_sum
    intro i h
    exact one_div_le_one_div_of_le (by exact_mod_cast p) (by exact_mod_cast (mem_Ico.mp h).1)
  · rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub l,wt]
    exact le_of_eq (by ring)

theorem block {a : ℕ} (p : 0 < a) :
    ∑ i ∈ Ico (2*a) (4*a), wt i ≤ 5/6 := by
  rw [← sum_Ico_consecutive wt (show 2*a ≤ 3*a by omega) (show 3*a ≤ 4*a by omega)]
  refine le_trans (add_le_add (interval (by omega) (by omega)) (interval (by omega) (by omega))) ?_
  have pa : 0 < (a:ℝ) := by exact_mod_cast p
  push_cast
  field_simp
  linarith

theorem harmonic (n : ℕ) : ∑ i ∈ Ico 1 (2^(n+1)), wt i ≤ 1 + n*(5/6:ℝ) := by
  induction n with
  | zero => exact (interval (by decide) (by decide)).trans (by norm_num)
  | succ n ih =>
    have p : 0 < 2^n := Nat.two_pow_pos _
    rw [pow_succ,show 2^(n+1)*(2:ℕ)=4*2^n by rw [pow_succ];ring]
    rw [← sum_Ico_consecutive wt (show 1 ≤ 2*2^n by omega)
      (show 2*2^n ≤ 4*2^n by omega)]
    rw [pow_succ'] at ih
    refine (add_le_add ih (block p)).trans ?_
    push_cast
    linarith

end
end CollatzAnalysis.Machine