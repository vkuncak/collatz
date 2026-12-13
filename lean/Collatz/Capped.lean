import Collatz.Basic

/-!
Assume there are no nontrivial cycles. If a positive walk misses 1
through time $H$, its $H+1$ values are distinct. There are only $H$
integers from 2 through $H+1$, so at least one value is at least
$H+2$. The hypothesis about cycles is indispensable to the counting
argument.

Finite escape under the hypothesis that the shortcut has no positive
cycles outside the orbit of 1.
-/
namespace Collatz.Capped

/-- The hypothesis that every positive periodic point of the shortcut lies in the
loop through 1 and 2. -/
def NoCycles : Prop :=
  ∀ x t : Nat, 0 < x → 0 < t → walk t x = x → x ≤ 2

private theorem cycle (j : Nat) : walk j 1 = 1 ∨ walk j 1 = 2 := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih =>
    rw [show walk (j+1) 1 = T (walk j 1) from orbit_succ T j 1]
    rcases ih with e | e
    · rw [e]; exact .inr rfl
    · rw [e]; exact .inl rfl

theorem noCycles_of_conjecture (cc : CollatzConjecture) : NoCycles := by
  intro x t hx ht loop
  obtain ⟨j,e⟩ := (Collatz.conjecture_iff.mp cc) x hx
  have back := (show Periodic T x from ⟨t,ht,loop⟩).back j
  rw [e] at back
  obtain ⟨i,ret⟩ := back
  change walk i 1 = x at ret
  have := cycle i
  omega

theorem distinct (nc : NoCycles) {x H : Nat} (pos : 0 < x)
    (late : ∀ i, i ≤ H → walk i x ≠ 1) {i j : Nat} (lt : i < j) (le : j ≤ H) :
    walk i x ≠ walk j x := by
  intro e
  have loop : walk (j-i) (walk i x) = walk i x := by
    rw [← show walk (i+(j-i)) x = walk (j-i) (walk i x) from orbit_add T _ _ _,
        Nat.add_sub_of_le (by omega)]
    exact e.symm
  have p := walk_pos pos i
  have small := nc _ _ p (by omega) loop
  have ne := late i (by omega)
  have two : walk i x = 2 := by omega
  apply late (i+1) (by omega)
  rw [show walk (i+1) x = T (walk i x) from orbit_succ T i _, two]
  rfl

/-- Remove the last input and move its output into the slot of the top value. -/
private theorem pigeon (n : Nat) (f : Nat → Nat)
    (inj : ∀ i j, i < j → j ≤ n → f i ≠ f j)
    (low : ∀ i, i ≤ n → 2 ≤ f i) :
    ∃ i, i ≤ n ∧ n+2 ≤ f i := by
  induction n generalizing f with
  | zero => exact ⟨0, (Nat.le_refl _), low 0 (Nat.le_refl _)⟩
  | succ n ih =>
    apply Classical.byContradiction
    intro bad
    have high (i : Nat) (h : i ≤ n+1) : f i ≤ n+2 := by
      have : ¬ n+1+2 ≤ f i := fun h' => bad ⟨i,h,h'⟩
      omega
    let g (i : Nat) := if f i = n+2 then f (n+1) else f i
    have gi : ∀ i j, i < j → j ≤ n → g i ≠ g j := by
      intro i j ij jn
      have a := inj i j ij (by omega)
      have b := inj i (n+1) (by omega) (Nat.le_refl _)
      have c := inj j (n+1) (by omega) (Nat.le_refl _)
      unfold g
      split <;> split <;> omega
    have gl : ∀ i, i ≤ n → 2 ≤ g i := by
      intro i hi
      unfold g
      split <;> apply low <;> omega
    obtain ⟨i,hi,hg⟩ := ih g gi gl
    have a := inj i (n+1) (by omega) (Nat.le_refl _)
    have b := high i (by omega)
    have c := high (n+1) (Nat.le_refl _)
    unfold g at hg
    split at hg <;> omega

theorem escape_sharp (nc : NoCycles) {x H : Nat} (pos : 0 < x)
    (late : ∀ i, i ≤ H → walk i x ≠ 1) :
    ∃ i, i ≤ H ∧ H+2 ≤ walk i x := by
  apply pigeon H (fun i => walk i x) (fun _ _ lt le => distinct nc pos late lt le)
  intro i hi
  have p := walk_pos pos i
  have ne := late i hi
  omega

theorem escape (nc : NoCycles) {x H : Nat} (pos : 0 < x)
    (late : ∀ i, i ≤ H → walk i x ≠ 1) :
    ∃ i, i ≤ H ∧ H ≤ walk i x := by
  obtain ⟨i,hi,h⟩ := escape_sharp nc pos late
  exact ⟨i,hi,by omega⟩

end Collatz.Capped
