import CollatzAnalysis.PowerSeparation
import Collatz.StreamWires

/-!
# Exact comparison at every prefix from ordinary input digits

Use the verified gap to remove the premise of Chapter 76.
These tests concern actual descent at or before the deadline.
-/

namespace CollatzAnalysis.StreamApply

open Collatz Collatz.Coverage Collatz.Survival

variable {k d x y w : ℕ}

theorem actual_drop (big : 2^k≤x) : Drops k x ↔ Contracts k x :=
  Survival.actual_drop power_gap big

theorem through (p : 0<k) (limit : 3^(lastBit k-w)≤2^w) (big : 2^k≤x) :
    Monitor k w (x%2^(lastBit k)) ↔ ¬Drops k x :=
  Survival.through power_gap p limit big

theorem full_state (p : 0<k) (l : d≤k) :
    (∀ u, u<2^(k-d) → (Drops k (x+2^d*u+2^k) ↔ Drops k (y+2^d*u+2^k))) ↔
      state k (lastBit k) d x=state k (lastBit k) d y :=
  Survival.full_state power_gap p l

/-- Test only one full block of actual inputs, with fixed high part one. -/
def Tests (k d : ℕ) (code : ℕ → ℕ) : Prop :=
  ∀ x, x<2^d → ∀ y, y<2^d → code x=code y →
    ∀ u, u<2^(k-d) → (Drops k (x+2^d*u+2^k) ↔ Drops k (y+2^d*u+2^k))

theorem faithful {code : ℕ → ℕ} (p : 0<k) (l : d≤k) (ok : Tests k d code) :
    Faithful k d code := by
  intro a ha b hb h
  exact (fixed (lastBit_spec p) l).mpr ((full_state p l).mp (ok a ha b hb h))

theorem storage {code : ℕ → ℕ} {n : ℕ} (p : 0<k) (l : d≤k) (two : 2≤d) (ok : Tests k d code)
    (bound : ∀ a, a<2^d → code a<n) : cost k (lastBit k) d (d+1)≤n :=
  Survival.storage (lastBit_spec p) l two (faithful p l ok) bound

theorem bits64 {code : ℕ → ℕ} {n : ℕ} (ok : Tests 64 31 code)
    (bound : ∀ x, x<2^31 → code x<2^n) : 23≤n :=
  Survival.bits64 (faithful (by decide) (by decide) ok) bound

theorem wires (p : 0<k) (bit : d<lastBit k) :
    ∃ a u, a<2^d ∧ u<2^(k-(d+1)) ∧
      ¬(Drops k (a+2^(d+1)*u+2^k) ↔ Drops k (a+2^d+2^(d+1)*u+2^k)) := by
  obtain ⟨a,u,l,b,w⟩ := Survival.wires (lastBit_spec p) bit
  refine ⟨a,u,l,b,?_⟩
  have same (z : ℕ) : Drops k (z+2^(d+1)*u+2^k) ↔ Contracts k (z+2^(d+1)*u) := by
    rw [actual_drop (Nat.le_add_left _ _)]
    simpa using contract_lift (Nat.le_refl k) (z+2^(d+1)*u) 1
  rw [same,same]
  exact fun eq => w (not_congr eq)

end CollatzAnalysis.StreamApply
