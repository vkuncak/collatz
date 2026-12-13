import Collatz.Thin
import Collatz.Capped

/-!
# A selected set with prescribed gaps and prescribed ascent lengths

Assign each positive input its own band. Retain a nonzero output of its
bounded search (`Thin.Chosen`). With nondecreasing $G$, two selected points
$y<z$ satisfy $G(y)<z$ (`Thin.separated`). With nondecreasing $L$, the next
$y+L(y)$ values after a selected $y$ are all strictly above it (`Thin.high`).

The transfer of a convergence bound on selected points to all positive starts
(`Thin.global_bound`) assumes **absence of nontrivial cycles**
(`Capped.NoCycles`). A bounded cycle could stay below its assigned band
forever.
-/

namespace Collatz.Thin
open Gap

/-- The lower endpoint of the band reserved for this input. Successive bands are
separated using $G$. -/
def band (G : Nat → Nat) : Nat → Nat
  | 0 => 33
  | n+1 => 2*band G n + 1 + G (2*band G n)

/-- How many subsequent values must exceed a selected point in this band. The
length accounts for the requested function $L$. -/
def width (L : Nat → Nat) (B : Nat) := 2*B + L (2*B)

/-- Search from $x$ for a suitable low point in its assigned band, returning zero on failure. -/
def selectAt (G L : Nat → Nat) (x : Nat) : Nat :=
  pick x (band G x) (width L (band G x))

/-- Some positive start smaller than $y$ selects $y$. This gives a bounded membership test. -/
def Chosen (G L : Nat → Nat) (y : Nat) : Prop :=
  0 < y ∧ ∃ x < y, 0 < x ∧ selectAt G L x = y

instance (G L : Nat → Nat) (y : Nat) : Decidable (Chosen G L y) := by
  unfold Chosen
  infer_instance

theorem band_floor (G : Nat → Nat) (n : Nat) : n+33 ≤ band G n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [band]; omega

theorem band_step {G : Nat → Nat} {n m : Nat} (lt : n < m) :
    2*band G n + G (2*band G n) < band G m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [band]
    by_cases eq : n = m
    · subst n; omega
    · have := ih (by omega); omega

theorem selected {G L : Nat → Nat} {x : Nat} (pos : 0 < x) (nz : selectAt G L x ≠ 0) :
    Chosen G L (selectAt G L x) := by
  have big : band G x < selectAt G L x := (pick_good nz).1.1
  have := band_floor G x
  exact ⟨by omega,x,by omega,pos,rfl⟩

theorem marked {G L : Nat → Nat} {y : Nat} (h : Chosen G L y) :
    Excursion.Exceptional y := by
  rcases h with ⟨p,x,_,_,rfl⟩
  have g := (pick_good (Nat.ne_of_gt p)).1
  have := band_floor G x
  exact g.mark (by omega) (by unfold width; omega)

theorem high {G L : Nat → Nat} (mon : ∀ a b, a ≤ b → L a ≤ L b) {y : Nat}
    (h : Chosen G L y) {j : Nat} (pos : 0 < j) (le : j ≤ y + L y) : y < walk j y := by
  rcases h with ⟨p,x,_,_,rfl⟩
  have g := (pick_good (Nat.ne_of_gt p)).1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  exact g.2.2 i (Nat.lt_of_lt_of_le le (Nat.add_le_add g.2.1 (mon _ _ g.2.1)))

theorem separated {G L : Nat → Nat} (mon : ∀ a b, a ≤ b → G a ≤ G b)
    {y z : Nat} (a : Chosen G L y) (b : Chosen G L z) (lt : y < z) : G y < z := by
  rcases a with ⟨py,n,_,_,rfl⟩
  rcases b with ⟨pz,m,_,_,rfl⟩
  have ny : Good (band G n) _ (selectAt G L n) := (pick_good (Nat.ne_of_gt py)).1
  have mz : Good (band G m) _ (selectAt G L m) := (pick_good (Nat.ne_of_gt pz)).1
  have gm := mon _ _ ny.2.1
  rcases Nat.lt_trichotomy n m with h|h|h
  · have := band_step (G := G) h
    have := mz.1
    omega
  · subst m; omega
  · have := band_step (G := G) h
    have := ny.1
    have := mz.2.1
    omega

/-- An explicit total budget, including the time spent reaching the chosen point. -/
def global (G L f : Nat → Nat) (x : Nat) : Nat :=
  cap (band G x) (width L (band G x)) + f (selectAt G L x)

theorem global_bound (nc : Capped.NoCycles) {G L f : Nat → Nat}
    (onSet : ∀ y, Chosen G L y → Done y (f y)) (x : Nat) (pos : 0 < x) :
    Done x (global G L f x) := by
  by_cases nz : selectAt G L x ≠ 0
  · exact transfer nz (onSet _ (selected pos nz))
  have noEscape : Done x (cap (band G x) (width L (band G x))) := by
    apply Classical.byContradiction
    intro bad
    have := band_floor G x
    exact nz (pick_on_escape (by omega) (Capped.escape nc pos ((late_iff ..).mpr bad)))
  obtain ⟨t,le,e⟩ := noEscape
  exact ⟨t, Nat.le_trans le (Nat.le_add_right _ _), e⟩

end Collatz.Thin
