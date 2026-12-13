import Collatz.Shifted
import Collatz.Accelerate

/-!
# Skipping the whole expanding family

Recognize the expanding family by $12288\mid j+45$ (`Shifted.active`). For
$j=B(8q)$ with $q>0$ this holds, and one compressed step replaces $8q$ by
$9q$. Although the value increases, the number of factors of two in $j+45$
drops by three.

Use this count as the rank in the two accelerations (`Shifted.compress` and
`Shifted.compressH`). Starting from $B(8^r u)$ with $8\nmid u$, the skip
operation goes straight to $B(9^r u)$ (`Shifted.skip`). It is enough for the
original conjecture to prove termination from the selected representatives
outside this guard under the second accelerated map
(`Shifted.conjecture_iff`).
-/

namespace Collatz.Shifted

/-- The shifted index is divisible by $12288=1536\cdot 8$, allowing another compressed step. -/
def active (j : Nat) := (j+45)%12288 = 0
instance (j : Nat) : Decidable (active j) := by unfold active; infer_instance

theorem active_iff (j : Nat) : active j ↔ ∃ q, 0 < q ∧ j = B (8*q) := by
  unfold active B
  constructor
  · exact fun h => ⟨(j+45)/12288,by omega,by omega⟩
  · rintro ⟨q,h,rfl⟩
    omega

/-- Skip the guarded stretch of the single-class map using the decreasing power of
two in the shifted index. -/
def compress : Acceleration SingleClass.R where
  guard := active
  test := fun _ => inferInstance
  rank j := twos (j+45)
  zero := SingleClass.direct.retainedStep_zero
  drop := by
    intro k h
    obtain ⟨q,p,rfl⟩ := (active_iff k).mp h
    have := drop p
    omega

/-- Skip the same guarded stretch when retaining only the smaller set $H$. -/
def compressH : Acceleration Selected.direct.retainedStep where
  guard := active
  test := fun _ => inferInstance
  rank j := twos (j+45)
  zero := Selected.direct.retainedStep_zero
  drop := by
    intro k h
    obtain ⟨q,p,rfl⟩ := (active_iff k).mp h
    have := dropH p
    omega

private theorem finish {f : Nat → Nat} (c : Acceleration f)
    (g : c.guard = active)
    (s : ∀ {q}, 0 < q → f (B (8*q)) = B (9*q))
    {u : Nat} (h : u%8 ≠ 0) (r : Nat) :
    c.skip (B (8^r*u)) = B (9^r*u) ∧ c.count (B (8^r*u)) r = 0 ∧
    ¬ c.guard (B (9^r*u)) := by
  induction r generalizing u with
  | zero =>
    have a : ¬ c.guard (B u) := by rw [g]; unfold active B; omega
    simp only [Nat.pow_zero,Nat.one_mul,c.skip_fixed a,Acceleration.count]
    exact ⟨trivial,trivial,a⟩
  | succ r ih =>
    have p : 0 < 8^r*u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have a : c.guard (B (8*(8^r*u))) := by
      rw [g,active_iff]; exact ⟨_,p,rfl⟩
    rw [show 8^(r+1) = 8*8^r from Nat.pow_succ',Nat.mul_assoc,c.skip_guard a,Acceleration.count,
        ite_eq_left a,s p,Nat.pow_succ 9 r,Nat.mul_assoc,
        Nat.mul_left_comm 9 (8^r) u]
    exact ih (by omega)

theorem skip {u : Nat} (h : u%8 ≠ 0) (r : Nat) :
    compress.skip (B (8^r*u)) = B (9^r*u) ∧ compress.count (B (8^r*u)) r = 0 ∧
    ¬ active (B (9^r*u)) := finish compress rfl step h r

theorem skipH {u : Nat} (h : u%8 ≠ 0) (r : Nat) :
    compressH.skip (B (8^r*u)) = B (9^r*u) ∧ compressH.count (B (8^r*u)) r = 0 ∧
    ¬ active (B (9^r*u)) := finish compressH rfl stepH h r

theorem reaches (k : Nat) :
    Reaches compress.step k 0 ↔ Reaches indexStep k 0 :=
  (compress.reaches_iff k).trans (SingleClass.reaches_iff k)

theorem reachesH (k : Nat) :
    Reaches compressH.step k 0 ↔ Reaches indexStep k 0 :=
  (compressH.reaches_iff k).trans (Selected.direct.reaches_iff k)

theorem cycles :
    (∃ k, 0 < k ∧ Periodic compress.step k) ↔ ∃ k, 0 < k ∧ Periodic indexStep k :=
  compress.positive_cycle_iff.trans SingleClass.positive_cycle_iff

theorem cyclesH :
    (∃ k, 0 < k ∧ Periodic compressH.step k) ↔ ∃ k, 0 < k ∧ Periodic indexStep k :=
  compressH.positive_cycle_iff.trans Selected.direct.positive_cycle_iff

theorem conjecture_iff :
    (∀ k, Selected.H k → ¬ active k → Reaches compressH.step k 0) ↔ CollatzConjecture := by
  constructor
  · intro h
    apply Selected.sufficient.mp
    intro k hk
    rw [← Selected.direct.reaches_iff, ← compressH.skip_reaches_iff]
    have stop := compressH.skip_mem k
    obtain ⟨i,_,eq,_,_⟩ := compressH.skip_spec k
    have mem : compressH.skip k = 0 ∨ Selected.H (compressH.skip k) := by
      rw [← eq]
      cases i with
      | zero => exact .inr hk
      | succ i => rw [orbit_succ]; exact Selected.closed _
    rcases mem with e | m
    · exact ⟨0,e⟩
    · exact (compressH.reaches_iff _).mp (h _ m stop)
  · exact fun h k _ _ => (reachesH k).mpr (index_conjecture_iff.mpr h k)

end Collatz.Shifted
