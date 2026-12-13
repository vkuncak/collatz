import Collatz.Valley
import Collatz.Excursion
import Collatz.Gap

/-!
# One selected marked state per prescribed band

Search for a point $y$ in the band $B<y\le2B$ such that the next $\ell$ values
are all **above** $y$ (`Thin.Good`). They may rise and fall relative to one
another. For $B\ge32$ and $\ell\ge2B$ this makes $y$ a mark
(`Thin.Good.mark`).

The search (`Thin.pick`) returns zero on failure. If we start at $x\le B$ and
reach at least $2B\cdot2^\ell+1$ within that many steps, the lemma on a low
point before a rise guarantees success (`Thin.pick_on_escape`). The large
budget makes the selection effective.
-/

namespace Collatz.Thin

open Gap

/-- A strict minimum looking forward for l steps in the band (B,2B]. -/
def Good (B l y : Nat) : Prop :=
  B < y ∧ y ≤ 2*B ∧ ∀ j < l, y < walk (j+1) y

instance (B l y : Nat) : Decidable (Good B l y) := by
  unfold Good
  infer_instance

theorem Good.mark {B l y : Nat} (good : Good B l y)
    (large : 32 ≤ B) (len : 2*B ≤ l) : Excursion.Exceptional y := by
  obtain ⟨low,top,up⟩ := good
  refine ⟨by omega,?_⟩
  rintro ⟨j,le,pos,few⟩
  have log : y.log2 < y := (Nat.log2_lt (by omega : y ≠ 0)).mpr Nat.lt_two_pow_self
  have higher : y < walk j y := by
    cases j with
    | zero => omega
    | succ j => exact up j (by omega)
  have above : ∀ i, i < j → 32 < walk i y := by
    intro i lt
    cases i with
    | zero => change 32 < y; omega
    | succ i => exact Nat.lt_trans (by omega) (up i (by omega))
  have h := Excursion.contract above few
  have v := Nat.le_mul_of_pos_left ((walk j y)^32) (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^j)
  exact Nat.not_lt_of_ge (Nat.le_trans v h) (Nat.pow_lt_pow_left higher (by decide : 32 ≠ 0))

/-- Search backwards in the time index. Zero signals absence. -/
def search (x B l : Nat) : Nat → Nat
  | 0 => if Good B l x then x else 0
  | t+1 => if Good B l (walk (t+1) x) then walk (t+1) x else search x B l t

theorem search_spec (x B l t : Nat) :
    (search x B l t = 0 ∧ ∀ i ≤ t, ¬ Good B l (walk i x)) ∨
    (Good B l (search x B l t) ∧ ∃ i ≤ t, walk i x = search x B l t) := by
  induction t with
  | zero =>
    rw [search]
    split
    · rename_i g
      exact .inr ⟨g,0,Nat.le_refl _,rfl⟩
    · rename_i g
      exact .inl ⟨rfl,fun i le => by rw [show i = 0 by omega]; exact g⟩
  | succ t ih =>
    rw [search]
    split
    · rename_i g
      exact .inr ⟨g,t+1,Nat.le_refl _,rfl⟩
    · rename_i miss
      rcases ih with ⟨eq,none⟩|⟨g,i,le,e⟩
      · refine .inl ⟨eq,?_⟩
        intro i lt
        by_cases last : i = t+1
        · rw [last]; exact miss
        · exact none i (by omega)
      · exact .inr ⟨g,i,by omega,e⟩

/-- A finite search budget for a low point in the band $(B,2B]$ followed by $\ell$ higher values. -/
def cap (B l : Nat) : Nat := 2*B * 2^l + 1

/-- Return the last suitable value found within the search budget from $x$, or
zero if the search fails. -/
def pick (x B l : Nat) : Nat := search x B l (cap B l)

theorem pick_good {x B l : Nat} (nz : pick x B l ≠ 0) :
    Good B l (pick x B l) ∧ ∃ i ≤ cap B l, walk i x = pick x B l :=
  (search_spec x B l _).resolve_left fun h => nz h.1

theorem pick_on_escape {x B l : Nat} (lo : x ≤ B)
    (esc : ∃ t ≤ cap B l, cap B l ≤ walk t x) : pick x B l ≠ 0 := by
  obtain ⟨t,le,hi⟩ := esc
  have step (i : Nat) : walk (i+1) x ≤ 2*walk i x := by
    rw [show walk (i+1) x = T (walk i x) from orbit_succ T _ _]
    unfold T
    split <;> omega
  obtain ⟨i,lt,low,high,up⟩ := Valley.extract (fun j => walk j x) step
    (B := B) (L := l) (t := t) lo hi
  have g : Good B l (walk i x) := by
    refine ⟨low,high,?_⟩
    intro j hj
    rw [show walk (j+1) (walk i x) = walk (i+(j+1)) x from (orbit_add T _ _ _).symm]
    exact up _ (by omega) (by omega)
  rcases search_spec x B l (cap B l) with ⟨_,none⟩|⟨ok,_⟩
  · exact False.elim (none i (by omega) g)
  · exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) ok.1)

/-- If the chosen state is solved, the source is solved within the
time spent finding it plus its own time bound. -/
theorem transfer {x B l b : Nat} (nz : pick x B l ≠ 0)
    (solved : Done (pick x B l) b) : Done x (cap B l + b) := by
  obtain ⟨_,i,le,arr⟩ := pick_good nz
  obtain ⟨j,lj,e⟩ := solved
  exact ⟨i+j, Nat.add_le_add le lj, (orbit_add T i j x).trans (by change walk j (walk i x) = 1; rw [arr,e])⟩

end Collatz.Thin
