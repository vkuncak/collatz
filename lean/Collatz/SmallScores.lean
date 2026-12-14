import Collatz.RecordScores

/-!
# Checking small bands

When the floor is too low for a general comparison theorem,
we can test the few starts of a small band directly. Follow a
row only until it first falls below the upper edge $N=2^k$
at a positive time. Before that exit, we ask whether **each
new height on that row** sets a new counter record. This
suffices for `RecordScores`.

The checker stores the current value $x$, the largest value
$y$, the counter $s$ and its highest value $m$. The budget
$r$ counts how many further steps the checker is allowed to
take. Running out of steps is a failed check, even if every
comparison up to that point worked.
-/

namespace Collatz.WordComparison

open WordGrowth BandRecord

/-- Check a row using a running maximum for both the height and the counter. -/
def scan (N : Nat) : Nat → Nat → Nat → Int → Int → Bool
  | 0,_,_,_,_ => false
  | r+1,x,y,s,m =>
    let z := T x
    if z < N then true
    else
      let a := s + (if x%2=0 then -397573379 else 232565518)
      (decide (z ≤ y) || decide (m<a)) && scan N r z (max y z) a (max m a)

/-- Start both counters at zero. -/
def rowOK (k x : Nat) : Bool := scan (2^k) 132 x x 0 0

/-- The required finite set of checks, kept separate from its evaluation. -/
def SmallCheck : Prop := ∀ k < 19, ∀ x < 2^k, 2^(k-1) ≤ x → rowOK k x = true

theorem scan_sound {N t x r : Nat}
    (high : ∀ i, 0 < i → i ≤ t → N ≤ walk i x)
    (peak : ∀ i, i < t → walk i x < walk t x)
    {a y : Nat} {m : Int} (lt : a < t) (low : y < walk t x)
    (prior : ∀ i, i ≤ a → score 630138897 397573379 x i ≤ m)
    (ok : scan N r (walk a x) y (score 630138897 397573379 x a) m = true) :
    ∀ i, i < t → score 630138897 397573379 x i < score 630138897 397573379 x t := by
  induction r generalizing a y m with
  | zero => contradiction
  | succ r ih =>
    have h := high (a+1) (by omega) (by omega)
    have e : T (walk a x)=walk (a+1) x := (orbit_succ _ _ _).symm
    have eq : score 630138897 397573379 x (a+1) =
        score 630138897 397573379 x a +
        (if walk a x%2=0 then -397573379 else 232565518) := by
      rw [score_one]
      split <;> rfl
    simp only [scan,e,ite_eq_right (Nat.not_lt_of_ge h),← eq,Bool.and_eq_true,
      Bool.or_eq_true,decide_eq_true_eq] at ok
    by_cases u : a+1=t
    · intro i s
      have := prior i (by omega)
      have z := ok.1
      rw [u] at z
      omega
    refine ih (a:=a+1) (by omega) (Nat.max_lt.mpr ⟨low,peak _ (by omega)⟩) ?_ ok.2
    intro i le
    by_cases f : i=a+1
    · rw [f]; exact Int.le_max_right _ _
    exact Int.le_trans (prior _ (by omega)) (Int.le_max_left _ _)

theorem small_records (checked : SmallCheck) {k : Nat} (hk : 0 < k) (lt : k < 19)
    (L : Nat) : RecordScores 630138897 397573379 k L := by
  intro t x fresh sx win i le _
  have ok := checked k lt x sx.2 sx.1
  have peak (j : Nat) (l : j<t) : walk j x < walk t x := by
    rw [win]
    exact Nat.lt_of_le_of_lt ((maximum hk j).2 _ sx) (fresh j l)
  have p : 0 < t := by omega
  have first : score 630138897 397573379 x 0=0 := by simp [score,oddCount]
  apply scan_sound (r:=132) (a:=0) (y:=x) (m:=0) (outside hk fresh sx win)
    peak p (peak 0 p) _ _ i le
  · intro j e; rw [show j=0 by omega,first]; exact Int.le_refl _
  · rw [first]
    exact ok

end Collatz.WordComparison
