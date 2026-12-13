import Collatz.Basic

/-!
# A natural rank on pairs of dates

Fix a reference walk, an upper bound $B$ on sources and a time allowance
$L$. At time $t$ count sources $1\le m\le B$ that have yet to reach
the reference value by their own time $t+L$. Once a source qualifies,
one more step on each path preserves its qualification. The number
missing can only decrease. An unchanged count therefore excludes
**every** new arrival in that interval.

Count the still missing sources in [1,B]. A meeting that uses at
most t+L steps on the visitor's clock at date t remains valid at
every later date. The slack L and the source limit B stay fixed.
-/

namespace Collatz.Arrivals

/-- The visitor $m$ reaches the position of the reference path from $n$ at date
$t$, using at most $t+L$ steps of its own. -/
def Joined (n L t m : Nat) := ∃ j < t+L+1, walk j m = walk t n

instance (n L t m : Nat) : Decidable (Joined n L t m) := by
  unfold Joined
  infer_instance

variable {n L i j m B : Nat}

theorem persists (le : i ≤ j) (a : Joined n L i m) : Joined n L j m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨s,b,e⟩ := a
  refine ⟨s+d,by omega,?_⟩
  rw [show walk (s+d) m = walk d (walk s m) from orbit_add T _ _ _,
      show walk (i+d) n = walk d (walk i n) from orbit_add T _ _ _,e]

/-- Count the positive visitors up to the chosen bound that have yet to join by
date $t$ with slack $L$. -/
def missing (n L t : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => missing n L t b + if Joined n L t (b+1) then 0 else 1

theorem bound (n L t B : Nat) : missing n L t B ≤ B := by
  induction B with
  | zero => exact Nat.le_refl _
  | succ b ih => rw [missing]; split <;> omega

theorem weak (le : i ≤ j) (n L B : Nat) : missing n L j B ≤ missing n L i B := by
  induction B with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [missing,missing]
    by_cases h : Joined n L i (b+1)
    · rw [ite_eq_left h,ite_eq_left (persists le h)]; exact ih
    · rw [ite_eq_right h]; split <;> omega

theorem strict (le : i ≤ j) (pos : 0 < m) (small : m ≤ B)
    (old : ¬ Joined n L i m) (new : Joined n L j m) :
    missing n L j B < missing n L i B := by
  induction B with
  | zero => omega
  | succ b ih =>
    rw [missing,missing]
    by_cases eq : m = b+1
    · subst m
      rw [ite_eq_left new,ite_eq_right old]
      have := weak le n L b
      omega
    have lt := ih (by omega)
    by_cases h : Joined n L i (b+1)
    · rw [ite_eq_left h,ite_eq_left (persists le h)]
      exact lt
    · rw [ite_eq_right h]; split <;> omega

theorem unchanged_iff (le : i ≤ j) :
    missing n L j B = missing n L i B ↔
    ∀ m, 0 < m → m ≤ B → Joined n L j m → Joined n L i m := by
  constructor
  · intro eq m p s a
    exact Classical.byContradiction fun h => Nat.ne_of_lt (strict le p s h a) eq
  · intro rev
    induction B with
    | zero => rfl
    | succ b ih =>
      have e : Joined n L j (b+1) ↔ Joined n L i (b+1) :=
        ⟨rev _ (Nat.succ_pos _) (Nat.le_refl _), persists le⟩
      rw [missing,missing,ih (fun m p s => rev m p (by omega))]
      simp only [e]

/-- If a jump ends in the monitored interval but spends no new
source, then the endpoint already has a bounded route back to the
start of this jump. A positive period is explicit. -/
theorem period_of_unchanged (lt : i < j) (pos : 0 < n) (small : walk j n ≤ B)
    (eq : missing n L j B = missing n L i B) :
    ∃ p, 0 < p ∧ p ≤ j+L ∧ walk p (walk i n) = walk i n := by
  have back := (unchanged_iff (Nat.le_of_lt lt)).mp eq (walk j n)
    (walk_pos pos j) small ⟨0,by omega,rfl⟩
  obtain ⟨s,b,e⟩ := back
  refine ⟨j-i+s,by omega,by omega,?_⟩
  rw [show walk (j-i+s) (walk i n) = walk s (walk (j-i) (walk i n)) from orbit_add T _ _ _,
    show walk (j-i) (walk i n) = walk (i+(j-i)) n from (orbit_add T _ _ _).symm,
    Nat.add_sub_of_le (by omega)]
  exact e

/-- A recent visitor to the endpoint either lowers the rank or
creates a repetition on the main trajectory. The visitor's trip
must be shorter than the interval between the two dates. -/
theorem repeat_of_short {u : Nat} (gap : i+u < j) (pos : 0 < m) (small : m ≤ B)
    (meet : walk u m = walk j n) (eq : missing n L j B = missing n L i B) :
    ∃ v, i+u < v ∧ v ≤ j+i+L ∧ walk (i+u) n = walk v n := by
  have back := (unchanged_iff (by omega : i ≤ j)).mp eq m pos small ⟨u,by omega,meet⟩
  obtain ⟨s,b,e⟩ := back
  refine ⟨j+s,by omega,by omega,?_⟩
  rw [show walk (i+u) n = walk u (walk i n) from orbit_add T _ _ _,← e,
    show walk (j+s) n = walk s (walk j n) from orbit_add T _ _ _,← meet,
    show walk u (walk s m) = walk (s+u) m from (orbit_add T _ _ _).symm,
    show walk s (walk u m) = walk (u+s) m from (orbit_add T _ _ _).symm,
    Nat.add_comm s u]

/-- Uniform protection inside any interval of constant missing count.
The hypothesis only tests repetitions on a finite interval. -/
theorem protected_of_flat {k : Nat} (gap : i+k < j)
    (eq : missing n L j B = missing n L i B)
    (simple : ∀ a b, i ≤ a → a < b → b ≤ j+i+L → walk a n ≠ walk b n) :
    ∀ m u, 0 < m → u ≤ k → walk u m = walk j n → B+1 ≤ m := by
  intro m u pos le e
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨v,lt,hi,rep⟩ := repeat_of_short (by omega : i+u < j) pos small e eq
  exact simple _ _ (by omega) lt hi rep

end Collatz.Arrivals
