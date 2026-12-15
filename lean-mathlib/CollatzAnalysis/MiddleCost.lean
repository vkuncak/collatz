import CollatzAnalysis.SmallCost

/-!
# Paying for repeated drops

Induct on time. Stop each piece at its first drop or at the
end of the requested segment. As soon as the start of the
piece is below $2^{20}$, use the small computation once.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz ResidueBound

theorem suffix {j u x : ℕ} (a : Before (j+u) x) : Before u (walk j x) := by
  intro i h
  rw [walk,← orbit_add]
  exact a _ (by omega)

theorem middle {x t : ℕ} (lo : 2^20 ≤ x) (hi : x ≤ 2^32) (a : Before t x) :
    path odd t x + 223500*weight x ≤ 1 := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    obtain ⟨j,l,d,v⟩ := first32 lo hi
    have w : weight x ≤ 1/2^20 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast lo)
    by_cases g : t ≤ j
    · linarith only [charge_drop d l g,w]
    have h : 0 < j := by
      by_contra e
      have z := d.1
      rw [show j=0 by omega,walk,orbit] at z
      omega
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ t by omega)
    have p := walk_pos (show 0 < x by omega) j
    have tail := suffix (j:=j) a
    rw [path_add]
    by_cases q : walk j x ≤ 2^20
    · linarith only [charge_drop d l le_rfl,small p q tail,w]
    have r := ih u (by omega) (x:=walk j x) (by omega) (by omega) tail
    linarith only [r,charge_drop d l le_rfl,credit p v]

theorem initial_cost {x t : ℕ} (pos : 0 < x) (hi : x ≤ 2^32) (a : Before t x) :
    path odd t x ≤ 1 := by
  by_cases e : x ≤ 2^20
  · linarith only [small pos e a]
  linarith only [middle (by omega) hi a,nonneg x]

end CollatzAnalysis.ScoreBound
