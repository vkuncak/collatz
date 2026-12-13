import CollatzAnalysis.Cost
import Collatz.Extremal

/-!
# All equality cases and the optimal gap

Convert the equality of real numbers back to integer arithmetic.
The same powers of three which control the height also determine
the congruence for the length of the final climb.
-/

namespace CollatzAnalysis

open Collatz Collatz.Extremal Collatz.LandingCost

theorem eq_iff_balance {x d a : ℕ} (mem : InS x) (cnt : count x=d+1)
    (hit : 4*landing x+1=3^(a+2)) :
    value (landing x)=capacity x ↔ 3^d*(x-2) = 3*4^d*(2^a-1) := by
  have cx : 2 ≤ x := le_trans (by decide) (inS_large mem)
  have cy : 1 ≤ 2^a := Nat.two_pow_pos a
  rw [value,hit,capacity,cnt]
  push_cast
  rw [root_three,pow_add,pow_succ _ d,div_pow]
  have adjust : (3:ℝ)^d*((x:ℝ)-2) = 3*4^d*((2:ℝ)^a-1) ↔
      3^d*(x-2) = 3*4^d*(2^a-1) := by
    conv_rhs => rw [← Nat.cast_inj (R:=ℝ)]
    push_cast [cx,cy]
    rfl
  rw [← adjust]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem equality_iff {x d : ℕ} (mem : InS x) :
    (count x=d+1 ∧ value (landing x)=capacity x) ↔ Family x d := by
  constructor
  · rintro ⟨cnt,eq⟩
    have p := capacity_pos mem
    rcases (landing_gap mem).2 with ⟨_,a,_,hit⟩|lt
    · exact family_of_balance mem ((eq_iff_balance mem cnt hit).mp eq)
    linarith
  · rintro ⟨n,w,b,l,m⟩
    obtain ⟨_,_,cnt,hit⟩ := jump b l m
    exact ⟨cnt,(eq_iff_balance mem cnt hit).mpr (balance b l)⟩

theorem every_fall_count (d N : ℕ) :
    ∃ x, N ≤ x ∧ InS x ∧ count x=d+1 ∧ value (landing x)=capacity x := by
  obtain ⟨x,large,fam⟩ := unbounded d N
  exact ⟨x,large,member fam,(equality_iff (member fam)).mpr fam⟩

theorem near_gap (n : ℕ) :
    let x := 2^(18*n+11)-3
    InS x ∧ count x = 3 ∧ value (landing x) = (2/3)*capacity x - 3/2 := by
  let m := 18*n+11
  let x := 2^m-3
  obtain ⟨mem,_,cnt,hit⟩ := near n
  change 4*landing x+1 = 3^(m-1) at hit
  change count x = 3 at cnt
  refine ⟨mem,cnt,?_⟩
  change value (landing x) = (2/3)*capacity x - 3/2
  have p : 3 ≤ (2:ℕ)^m := le_trans (by decide : 3 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) (by unfold m; omega))
  rw [value,hit,capacity,cnt]
  push_cast
  rw [root_three,show x=2^m-3 from rfl,Nat.cast_sub p]
  push_cast
  rw [show (2:ℝ)^m = 2^(m-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by unfold m; omega)]]
  ring

private theorem near_unbounded (C N : ℕ) :
    ∃ x, N ≤ x ∧ InS x ∧ count x = 3 ∧ (C:ℝ) ≤ capacity x ∧
        value (landing x) = (2/3)*capacity x - 3/2 := by
  obtain ⟨x,hx,mem,cnt,eq⟩ : ∃ x, 2*C+N+4 ≤ x ∧ InS x ∧ count x = 3 ∧
      value (landing x) = (2/3)*capacity x - 3/2 := by
    refine ⟨2^(18*(C+N)+11)-3,?_,near_gap (C+N)⟩
    have h : 18*(C+N)+11 < 2^(18*(C+N)+11) := Nat.lt_two_pow_self
    omega
  refine ⟨x,by omega,mem,cnt,?_,eq⟩
  have h : 2*(C:ℝ)+N+4 ≤ x := by exact_mod_cast hx
  rw [capacity,cnt]
  linarith only [h,Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) C]

/-- Every smaller gap constant fails for arbitrarily large starts,
even with the restriction to three falls. -/
theorem optimal_gap (c : ℝ) (lt : c < 2/3) (N : ℕ) :
    ∃ x, N ≤ x ∧ InS x ∧ count x = 3 ∧ value (landing x) ≠ capacity x ∧
      c*capacity x < value (landing x) := by
  have p : 0 < 2/3 - c := by linarith
  obtain ⟨n,large⟩ := exists_nat_gt ((3/2)/(2/3-c))
  obtain ⟨x,high,mem,cnt,upper,eq⟩ := near_unbounded n N
  have win := (div_lt_iff₀ p).mp (lt_of_lt_of_le large upper)
  have pos : 0 < capacity x := capacity_pos mem
  refine ⟨x,high,mem,cnt,?_,?_⟩ <;> rw [eq] <;> linarith only [pos,win]

end CollatzAnalysis
