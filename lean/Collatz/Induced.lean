import Collatz.Canonical
import Collatz.Inverse

/-!
# Sampling only canonical inputs

Replace $n$ by the least source for its own next record, using zero on
termination. This projection (`Record.core`) does not increase the index. Its
fixed positive points are precisely those with $3n-1=4^s u$ and $u$ odd
(`Record.core_iff`).

One induced step (`Record.induced`) takes a record step and applies the
projection. After $t$ induced steps, taking one ordinary record step gives
exactly the result of $t+1$ record steps from the original source
(`Record.after`). Thus projection can change the index while preserving the
next record.
-/

namespace Collatz.Record

theorem Edge.realize {n m : Nat} (h : Edge n m) : step n = m := by
  obtain ⟨s,u,e,odd,f⟩ := h
  have := (canonical (n := n) (s := s) (by omega) odd).2
  omega

theorem least {n m : Nat} (hm : 0 < m) (e : step n = m) :
    0 < first m ∧ first m ≤ n ∧ step (first m) = m := by
  subst m
  obtain ⟨k,s,u,p,le,b,o,z⟩ := predecessor hm
  have h : Edge k (step n) :=
    ⟨s,u,by omega,o,by rw [← z]; exact (canonical b o).2⟩
  rw [h.recover]
  exact ⟨p,le,z⟩

theorem image_iff {m s u : Nat} (he : 2*m = 3^s*u + 1) (hu : u%3 ≠ 0) :
    (∃ n, step n = m) ↔ u%3 = 2 := by
  rw [← range_test he hu]
  constructor
  · rintro ⟨n,e⟩
    exact (least (by omega) e).1
  · exact fun h => ⟨_, (first_spec h).realize⟩

/-- Replace $n$ by the least source with the same record image. Use zero at termination. -/
def core (n : Nat) := first (step n)
/-- Advance the record map once, then replace the result by its canonical representative. -/
def induced (n : Nat) := core (step n)

theorem core_zero : core 0 = 0 := by rw [core,step_zero,first_zero]
theorem induced_zero : induced 0 = 0 := by rw [induced,step_zero,core_zero]

theorem core_le (n : Nat) : core n ≤ n := by
  by_cases h : step n = 0
  · rw [core,h,first_zero]; omega
  exact (least (Nat.pos_of_ne_zero h) rfl).2.1

theorem step_core (n : Nat) : step (core n) = step n := by
  by_cases h : step n = 0
  · rw [core,h,first_zero,step_zero]
  exact (least (Nat.pos_of_ne_zero h) rfl).2.2

theorem core_suffix {n : Nat} (h : 0 < step n) :
    ∃ t, excess t (Nine.point n) = 0 ∧ walk t (Nine.point n) = Nine.point (core n) := by
  obtain ⟨k,s,u,t,p,_,b,o,z,_,bal,v⟩ := canonical_suffix h
  have he : Edge k (step n) :=
    ⟨s,u,by omega,o,by rw [← z]; exact (canonical b o).2⟩
  rw [core,he.recover]
  exact ⟨t,bal,v⟩

theorem core_idem (n : Nat) : core (core n) = core n := by
  rw [core,step_core]; rfl

theorem core_iff {n : Nat} (h : 0 < n) :
    core n = n ↔ ∃ s u, 3*n-1 = 4^s*u ∧ u%2 = 1 := by
  constructor
  · intro hn
    obtain ⟨s,u,e,o,_⟩ := (edge_iff (m := step n)).mpr ⟨h,hn⟩
    exact ⟨s,u,by omega,o⟩
  · rintro ⟨s,u,e,o⟩
    have he : Edge n (step n) := ⟨s,u,by omega,o,(canonical e o).2⟩
    exact he.recover

theorem project (t n : Nat) :
    orbit induced t (core n) = core (orbit step t n) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit_succ,ih,induced,step_core,orbit_succ]

theorem project_pos (n : Nat) {t : Nat} (ht : 0 < t) :
    orbit induced t n = core (orbit step t n) := by
  cases t with
  | zero => omega
  | succ t => exact project t (step n)

theorem after (t n : Nat) :
    step (orbit induced t n) = orbit step (t+1) n := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [project_pos n (Nat.succ_pos t),step_core,orbit_succ step (t+1)]

theorem no_larger (t n : Nat) : orbit induced t n ≤ orbit step t n := by
  cases t with
  | zero => exact Nat.le_refl _
  | succ t => rw [project_pos n (Nat.succ_pos t)]; exact core_le _

theorem induced_reaches_iff (n : Nat) : Reaches induced n 0 ↔ Reaches step n 0 := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t+1,by rw [← after,h,step_zero]⟩
  · rintro ⟨t,h⟩
    have := no_larger t n
    exact ⟨t,by omega⟩

theorem induced_conjecture_iff :
    (∀ n, core n = n → Reaches induced n 0) ↔ CollatzConjecture := by
  rw [← step_conjecture_iff]
  constructor
  · intro h n
    obtain ⟨t,ht⟩ := h (core n) (core_idem n)
    have := after t (core n)
    rw [ht,step_zero,orbit,step_core] at this
    exact ⟨t+1,this.symm⟩
  · exact fun h n _ => (induced_reaches_iff n).mpr (h n)

end Collatz.Record
