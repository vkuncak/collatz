import CollatzAnalysis.DegreeFromCounts
import CollatzAnalysis.LoopFamily

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# The exact degree of the number of shared heights

At d = b+2 falls, use h = threshold d + n + 1 rises.
The degree of the count in n is b/4 rounded down.
The lower bound comes from distributing extra time
among a chain of loops, and the upper bound from
four-unit separation for every possible chain.
-/

theorem threshold_mono : Monotone threshold := by
  intro a b le
  unfold threshold Fibers.cap
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))

theorem threshold_enough (b : ℕ) : 3*(b/4)+1 ≤ threshold (b+2) := by
  have r : 3*(b/4)+1 ≤ b+2+1 := by omega
  exact r.trans (Nat.le_mul_of_pos_right _ (by unfold Fibers.cap; positivity))

def translatedPoly (P : Polynomial ℚ) (k : ℕ) :=
  P.comp (Polynomial.X + Polynomial.C (k:ℚ))

theorem translated_eval (P : Polynomial ℚ) (k n : ℕ) :
    (translatedPoly P k).eval (n:ℚ) = P.eval (↑(k+n):ℚ) := by
  simp [translatedPoly,Polynomial.eval_comp,add_comm]

theorem distinct_from {d S : ℕ} (le : threshold d ≤ S) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ,
      P.eval (n:ℚ) = ((heights d (S+n)).card:ℚ) := by
  obtain ⟨Q,_,q⟩ := distinct_formula d
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨translatedPoly Q k,fun n => by rw [translated_eval,q,add_assoc]⟩

theorem shared_polynomial {d S : ℕ} (le : threshold (d+1) ≤ S) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ,
      P.eval (n:ℚ) = ((overlap d (S+n)).card:ℚ) := by
  obtain ⟨X,p⟩ := distinct_from le
  obtain ⟨Y,q⟩ := distinct_from ((threshold_mono (Nat.le_succ d)).trans le)
  refine ⟨translatedPoly Y 1 + X - translatedPoly X 1,fun n => ?_⟩
  simp only [Polynomial.eval_sub,Polynomial.eval_add,translated_eval,p,q]
  rw [show S+(1+n)=S+n+1 by omega]
  have g := count_last d (S+n)
  apply sub_eq_iff_eq_add.mpr
  exact_mod_cast (g.symm.trans (add_comm ..))

theorem lower_from {b S : ℕ} (le : 3*(b/4)+1 ≤ S) (n : ℕ) :
    (n+b/4).choose (b/4) ≤ (2^(b+2)-1)^2 * (overlap (b+1) (S+n)).card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have p := overlap_lower b (k+n)
  rw [show 3*(b/4)+1+k+n=k+n+3*(b/4)+1 by omega]
  exact le_trans (Nat.choose_le_choose _ (by omega)) p

theorem intersection_degree (b : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree=b/4 ∧ 0<P.leadingCoeff ∧
      ∀ n : ℕ, P.eval (n:ℚ) = ((overlap (b+1) (threshold (b+2)+n)).card:ℚ) := by
  obtain ⟨P,p⟩ := shared_polynomial (d:=b+1) le_rfl
  obtain ⟨C,q⟩ := overlap_upper b
  let S := threshold (b+2)
  have u : ∀ n : ℕ, (overlap (b+1) (S+n)).card ≤ C*(n+(S+1))^(b/4) := by
    intro n
    rw [show n+(S+1)=S+n+1 by omega]
    exact q _
  obtain ⟨x,y⟩ := degree_from_bounds p (lower_from (threshold_enough b)) u
  exact ⟨P,x,y,p⟩

end

end CollatzAnalysis.Collisions
