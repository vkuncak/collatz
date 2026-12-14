import CollatzAnalysis.Excursions
import Collatz.CornerRule

namespace CollatzAnalysis.Survival

open Collatz Finset
open scoped Classical
noncomputable section

/-!
# Can a predicted height be an all-time record?

Call a bit length clear if no record with a start of that
length can ever be predicted in its minimal starting table.
The deterministic corner theorem leaves only the possibility
of a pure climb from the top of the band. The earlier theorem
on coordinated climbs excludes precisely this possibility
in a set of lengths of density one with a power saving.
-/

open Multiplier WordGrowth

def ClearLength (k : ℕ) :=
  ∀ x n, bits k x → HighRecord x n → ∀ t, ¬Predicted (x+1) t (Collatz.walk n x)

theorem climb_exclusion {k : ℕ} (h : ∃ v j, v<2^k ∧ 3^k≤Collatz.walk j v) :
    ClearLength k := by
  rintro x n ⟨a,b⟩ r t p
  obtain ⟨e,_,q⟩ := r.cap ⟨t,p⟩
  have hi : n≤k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)
  have lo : k-1<n := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have f : n=k := by omega
  subst n
  obtain ⟨v,j,u,g⟩ := h
  exact (q v u j).not_ge g

theorem coordinated_exclusion {k : ℕ} (h : AtScale 4 20 1 3 2 k) :
    ClearLength k := by
  obtain ⟨lo,X,count,all⟩ := h
  let n := level 20 k
  have kn : k ≠ 0 := by
    intro e
    rw [e,level] at lo
    simp at lo
  have a := ((band_iff (n:=n) (by decide : 0<20) kn).mp rfl).1
  have fit : n+2≤k := by
    have c := Nat.lt_two_pow_self (n:=20*n)
    change 960≤n at lo
    omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ((Nat.two_pow_pos _).trans_le count)
  obtain ⟨band,e,_,_⟩ := all x hx
  have r := (target_iff band fit).mp ((score_iff k n x).mpr (by simpa [n] using e.le))
  have g : 2*8^n≤9^n := by
    have m : 6≤n := by change 960≤n at lo;omega
    obtain ⟨j,t⟩ := Nat.exists_eq_add_of_le m
    rw [t,pow_add,pow_add,← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  apply climb_exclusion
  exact ⟨x,_,band.2,le_of_mul_le_mul_left
    (((Nat.mul_le_mul_right (3^k) g).trans_eq (mul_comm ..)).trans r)
    (by positivity)⟩

theorem hidden_records :
    Typical ClearLength ∧ PowerSaving 20 2 ClearLength :=
  ⟨typical_same.mono (fun _ => coordinated_exclusion),
    (same_time.power (by decide)).mono (fun _ => coordinated_exclusion)⟩

end

end CollatzAnalysis.Survival
