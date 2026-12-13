import Collatz.Induced
import Collatz.RecordPeriod

/-!
# Conjugacy on the two periodic parts

On a cycle taking one step is invertible. From a periodic point of the record
map, projection (`Record.core`) gives an induced point of the same least
period (`Record.to_induced_least`). In the reverse direction take one record
step (`Record.from_induced_least`).

The two operations compose to a forward step on each periodic part. The
induced map still has least period $2q-p$ on the projection of a nontrivial
shortcut cycle with $q$ odd inputs in a least period $p$
(`Record.induced_project_least`).
-/

namespace Collatz.Record

theorem periodic_core {n : Nat} (h : Periodic induced n) : core n = n := by
  obtain ⟨t,ht,e⟩ := h
  rw [project_pos n ht] at e
  exact (congrArg core e.symm).trans ((core_idem _).trans e)

theorem from_step {n : Nat} (h : Periodic step n) : Periodic induced (core n) := by
  obtain ⟨t,ht,e⟩ := h
  exact ⟨t,ht,by rw [project,e]⟩

theorem to_step {n : Nat} (h : Periodic induced n) : Periodic step (step n) := by
  obtain ⟨t,ht,e⟩ := h
  refine ⟨t,ht,?_⟩
  change orbit step (t+1) n = step n
  rw [← after,e]

private theorem positive_image {f : Nat → Nat} (zero : f 0 = 0)
    {n : Nat} (p : 0 < n) (h : Periodic f n) : 0 < f n := by
  have zeros (k : Nat) : orbit f k 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [orbit_succ,ih,zero]
  obtain ⟨k,hk,e⟩ := h
  cases k with
  | zero => omega
  | succ k =>
    by_cases eq : f n = 0
    · rw [orbit,eq,zeros] at e; omega
    · omega

theorem core_positive {n : Nat} (p : 0 < n) (h : Periodic step n) :
    0 < core n := (least (positive_image step_zero p h) rfl).1

theorem induced_image_pos {n : Nat} (p : 0 < n) (h : Periodic induced n) : 0 < step n := by
  have hp := positive_image induced_zero p h
  exact Nat.lt_of_lt_of_le hp (core_le _)

theorem to_induced_least {n r : Nat} (h : LeastPeriod step n r) :
    LeastPeriod induced (core n) r := by
  refine ⟨h.1,by rw [project,h.2.1],?_⟩
  intro t ht e
  apply (h.forward 1).2.2 t ht
  have he := congrArg step e
  rw [project,step_core,step_core] at he
  change orbit step (t+1) n = step n
  rw [orbit_succ]
  exact he

theorem from_induced_least {n r : Nat} (h : LeastPeriod induced n r) :
    LeastPeriod step (step n) r := by
  refine ⟨h.1,?_,?_⟩
  · change orbit step (r+1) n = step n
    rw [← after,h.2.1]
  · intro t ht e
    apply (h.forward 1).2.2 t ht
    change orbit induced t (core (step n)) = core (step n)
    rw [project,e]

theorem induced_cycle_iff :
    (∃ n, 0 < n ∧ Periodic induced n) ↔ ∃ x, NontrivialCycle x := by
  rw [← positive_cycle_iff]
  exact ⟨fun ⟨_,p,h⟩ => ⟨_,induced_image_pos p h,to_step h⟩,
    fun ⟨_,p,h⟩ => ⟨_,core_positive p h,from_step h⟩⟩

theorem induced_project_least {x p : Nat} (h : NontrivialCycle x) (least : LeastPeriod T x p) :
    0 < excess p x ∧ ∃ n, 0 < n ∧ core n = n ∧ Reaches T x (Nine.point n) ∧
      LeastPeriod induced n (excess p x).toNat := by
  obtain ⟨pos,n,hn,path,_,lap⟩ := project_least_period h least
  have per : Periodic step n := ⟨_,lap.1,lap.2.1⟩
  obtain ⟨t,_,e⟩ := core_suffix (positive_image step_zero hn per)
  exact ⟨pos,_,core_positive hn per,core_idem _,path.trans ⟨t,e⟩,to_induced_least lap⟩

end Collatz.Record
