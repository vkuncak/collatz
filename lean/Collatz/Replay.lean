import Collatz.SkipShift
import Collatz.Dynamics

/-! # Arbitrary finite choices of expansion outside the shifted guard

A common path for the original index map, both compressed maps and
both accelerations. The final vertex also belongs to the selected
set and has the same two shifted valuations as every earlier one.
-/

namespace Collatz.Replay
open Shifted

def Good (k : Nat) : Prop :=
  Selected.H k ∧ (k+45)%256 = 128 ∧ (k+45)%9 = 6

def Factor (b : Bool) (k j : Nat) : Prop :=
  if b then 7*k < j ∧ j < 8*k else 2*k < j ∧ j < 3*k

def Plays (f : Nat → Nat) : List Bool → Nat → Prop
  | [], k => Good k
  | b::bs, k => Good k ∧ Factor b k (f k) ∧ Plays f bs (f k)

private def start (b : Bool) := if b then 9786707 else 1398099
private def result (b : Bool) := if b then 75331761 else 3587226
private def stride (b : Bool) := if b then 129140163 else 43046721
private def d : Nat := 16777216

private theorem branch (b : Bool) (r : Nat) :
    indexStep (start b + d*r) = result b + stride b*r := by
  cases b
  · have h := (index_branch 1398099 r (by decide) (by decide)).2
    rw [show gap (point 1398099) = 24 by decide,
        show oddCount 24 (point 1398099) = 16 by decide,
        show indexStep 1398099 = 3587226 by decide] at h
    exact h
  · have h := (index_branch 9786707 r (by decide) (by decide)).2
    rw [show gap (point 9786707) = 24 by decide,
        show oddCount 24 (point 9786707) = 17 by decide,
        show indexStep 9786707 = 75331761 by decide] at h
    exact h

private theorem good_branch (b : Bool) (r : Nat) (h : (start b + d*r)%9 = 6) :
    Good (start b + d*r) ∧ Factor b (start b + d*r) (indexStep (start b + d*r)) := by
  have hn : 0 < start b + d*r ∧ (start b + d*r)%128 = 83 ∧
      (start b + d*r + 45)%256 = 128 ∧
      start b + d*r ≤ result b + stride b*r ∧
      Factor b (start b + d*r) (result b + stride b*r) := by
    cases b <;> simp [Factor,start,d,result,stride] <;> omega
  rw [branch]
  obtain ⟨p,a,c,le,f⟩ := hn
  exact ⟨⟨⟨a,⟨⟨start b + d*r,Nat.lt_succ_of_le (by rw [branch]; exact le)⟩,p,rfl⟩⟩,c,by omega⟩,f⟩

-- Every progression with odd stride intersects every binary cylinder.
private theorem meet {s : Nat} (odd : s%2 = 1) (n x a : Nat) (lt : a < 2^n) :
    ∃ m l, x + s*m = a + 2^n*l := by
  induction n generalizing x a with
  | zero => exact ⟨0,x, by simp at lt; simp [show a = 0 by omega]⟩
  | succ n ih =>
    obtain ⟨p,par⟩ : ∃ p, (x+s*p)%2 = a%2 := by
      by_cases h : x%2 = a%2
      · exact ⟨0,by simp [h]⟩
      · exact ⟨1,by rw [Nat.mul_one]; omega⟩
    rw [Nat.pow_succ'] at lt
    obtain ⟨m,l,e⟩ := ih ((x+s*p)/2) (a/2) (by omega)
    refine ⟨p+2*m,l,?_⟩
    rw [Nat.mul_add, Nat.mul_left_comm s 2,Nat.pow_succ',Nat.mul_assoc]
    omega

private theorem choose (b : Bool) (x s : Nat) (odd : s%2 = 1) :
    ∃ m l, x + s*m = start b + d*l :=
  meet odd 24 x (start b) (by cases b <;> decide)

private theorem realize (word : List Bool) (x s : Nat) (hx : x%9 = 6)
    (hs : s%9 = 0) (odd : s%2 = 1) : ∃ m, Plays indexStep word (x+s*m) := by
  have res (m : Nat) : (x+s*m)%9 = 6 := by
    rw [Nat.add_mod, Nat.mul_mod, hx, hs]; simp
  induction word generalizing x s with
  | nil =>
    obtain ⟨m,l,e⟩ := choose false x s odd
    exact ⟨m,by rw [e]; exact (good_branch false l (e ▸ res m)).1⟩
  | cons b bs ih =>
    obtain ⟨m,l,e⟩ := choose b x s odd
    have h₁ : (result b + stride b*l)%9 = 6 := by cases b <;> simp [result,stride] <;> omega
    have h₂ : (stride b*s)%9 = 0 := by rw [Nat.mul_mod,hs]; simp
    have h₃ : (stride b*s)%2 = 1 := by
      rw [Nat.mul_mod,odd]; cases b <;> decide
    obtain ⟨t,ht⟩ := ih _ _ h₁ h₂ h₃ (by
      intro u; rw [Nat.add_mod,Nat.mul_mod,h₁,h₂]; simp)
    have eq : x+s*(m+d*t) = start b+d*(l+s*t) := by
      rw [Nat.mul_add s, ← Nat.add_assoc,e,Nat.mul_left_comm s d,
        Nat.mul_add d, Nat.add_assoc]
    refine ⟨m+d*t,?_⟩
    have h := good_branch b (l+s*t) (eq ▸ res (m+d*t))
    rw [eq,Plays]
    refine ⟨h.1,h.2,?_⟩
    rw [branch,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc]
    exact ht

theorem Plays.first {w : List Bool} {k : Nat} (h : Plays indexStep w k) : Good k := by
  cases w with
  | nil => exact h
  | cons => exact h.1

private theorem transfer (f : Nat → Nat)
    (agree : ∀ k, Good (indexStep k) → f k = indexStep k)
    {w : List Bool} {k : Nat} (h : Plays indexStep w k) : Plays f w k := by
  induction w generalizing k with
  | nil => exact h
  | cons b bs ih =>
    rw [Plays] at *
    rw [agree k h.2.2.first]
    exact ⟨h.1,h.2.1,ih h.2.2⟩

private theorem fixed (k : Nat) (h : Good (indexStep k)) : SingleClass.R k = indexStep k :=
  SingleClass.direct.normalize_fixed ((SingleClass.kept _).mpr (.inr h.1.1))

private theorem fixedH (k : Nat) (h : Good (indexStep k)) :
    Selected.direct.retainedStep k = indexStep k :=
  Selected.direct.normalize_fixed (fun e => e.2 h.1)

private theorem inactive {j : Nat} (h : Good j) : ¬ active j := by
  have := h.2.1
  unfold active
  omega

/-- Every finite word occurs arbitrarily far out, simultaneously for five maps.
This has no infinite-path quantifier. -/
theorem arbitrary (w : List Bool) (L : Nat) :
    ∃ k, L ≤ k ∧ Plays indexStep w k ∧ Plays SingleClass.R w k ∧
      Plays Selected.direct.retainedStep w k ∧ Plays compress.step w k ∧
      Plays compressH.step w k := by
  obtain ⟨m,h⟩ := realize w (9*L+6) 9 (by omega) (by decide) (by decide)
  refine ⟨_,by omega,h,transfer _ fixed h,transfer _ fixedH h,
    transfer _ ?_ h,transfer _ ?_ h⟩
  · intro k a
    rw [Acceleration.step,fixed k a,compress.skip_fixed (inactive a)]
  · intro k a
    rw [Acceleration.step,fixedH k a,compressH.skip_fixed (inactive a)]

end Collatz.Replay
