import Collatz.Index
import Collatz.Lift
import Collatz.Peaks

/-!
# The affine branches of the map on indices

A single short jump increases the shifted index $k+1$ by the factor
$9/8$. For another short jump the new shifted index must again be
divisible by 8. Coprimality of 8 and 9 makes $8^h\mid k+1$ the exact
condition for $h$ successive short jumps. The formula gives arbitrarily
long finite runs, but no fixed natural index supports all lengths.
-/
namespace Collatz

/-- Apart from the two exits, advancing the input by a multiple of
2^g advances the index by the same multiple of 3^o. -/
theorem index_branch (k m : Nat) (h₀ : k ≠ 0) (h₄ : k ≠ 4) :
    let x := point k
    let a := k + 2^(gap x) * m
    gap (point a) = gap x ∧
    indexStep a = indexStep k + 3^(oddCount (gap x) x) * m := by
  have hs := (landing_stays (point_mem k)).mpr (by unfold point; omega)
  have h := landing_branch k m hs
  intro x a
  refine ⟨h.1,?_⟩
  unfold a x indexStep point
  rw [h.2.1]
  omega

/-- Explicit expanding and contracting branches, including the
repeated 111100 stress family from the source comparison. -/
theorem index_examples (m : Nat) :
    indexStep (16*m + 5) = 27*m + 9 ∧
    indexStep (16*m + 13) = 9*m + 7 ∧
    indexStep (64*m + 33) = 81*m + 42 := by
  have a : indexStep (5+16*m) = 9+27*m := (index_branch 5 m (by decide) (by decide)).2
  have b : indexStep (13+16*m) = 7+9*m := (index_branch 13 m (by decide) (by decide)).2
  have c : indexStep (33+64*m) = 42+81*m := (index_branch 33 m (by decide) (by decide)).2
  rw [Nat.add_comm _ 5, Nat.add_comm _ 13, Nat.add_comm _ 33, a, b, c]
  omega

theorem index_surjective (k : Nat) : ∃ m, indexStep m = k :=
  ⟨_, (index_section k).2⟩

end Collatz
