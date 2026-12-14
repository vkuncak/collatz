import CollatzAnalysis.DropLength

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# The accumulated effect of lowering a digit

Start with digit A and total zero. Decreasing a to c
adds 2^a - 2^c. Each step multiplies the resulting total
by 2/3. There are A-c unit drops. Once the first has
occurred, we factor out 2^c and a power of 2/3. The
remaining normalized sum remembers how many drops occurred.
-/

inductive Dropped (A : ℕ) : ℕ → ℚ → Prop where
  | empty : Dropped A A 0
  | some {a n k : ℕ} {x : ℚ} (cnt : A=a+n) (p : DropSum n x) :
      Dropped A a (2^a*decay^k*x)

theorem dropped_one {A a X} (p : Dropped A (a+1) X) :
    Dropped A a (X+2^a) := by
  cases p with
  | empty =>
    simpa using (Dropped.some (a:=a) (n:=1) (k:=0) rfl .one)
  | @some _ n k x cnt r =>
    convert Dropped.some (A:=A) (a:=a) (k:=0) (by omega) (DropSum.step k r) using 1
    rw [pow_succ]
    ring

theorem dropped_more {A a c X} (p : Dropped A a X) (l : c≤a) :
    Dropped A c (X+(2^a-2^c)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k generalizing X with
  | zero => simpa
  | succ k ih =>
    convert ih (dropped_one p) using 1
    rw [← add_assoc,pow_succ]
    ring

theorem dropped_decay {A a X} (p : Dropped A a X) : Dropped A a (decay*X) := by
  cases p with
  | empty => simpa using (Dropped.empty (A:=A))
  | @some a n k x cnt r =>
    convert Dropped.some (k:=k+1) cnt r using 1
    rw [pow_succ]
    ring

theorem dropped_step {A a c X} (p : Dropped A a X) (l : c≤a) :
    Dropped A c (decay*(X+(2^a-2^c))) :=
  dropped_decay (dropped_more p l)

theorem drop_scale_pos {x n} (p : DropSum n x) (a k : ℕ) : 0 < 2^a*decay^k*x := by
  have d := decay_pos
  have : 0 < x := lt_of_lt_of_le (by norm_num) (drop_bounds p).2.1
  positivity

theorem dropped_eq_zero {A a} (p : Dropped A a 0) : A=a := by
  generalize e : (0:ℚ) = x at p
  cases p with
  | empty => rfl
  | some _ s => exact ((drop_scale_pos s _ _).ne e).elim

theorem dropped_gap {A B a b X Y} (p : Dropped A a X) (q : Dropped B b Y)
    (ne : A≠B) (lt : a<b) (e : X=Y) :
    A=a ∧ B=b ∨ a+4 ≤ min A B := by
  cases p with
  | empty =>
    rw [← e] at q
    exact Or.inl ⟨rfl,dropped_eq_zero q⟩
  | @some a n k x h r =>
    cases q with
    | empty => exact ((drop_scale_pos r a k).ne' e).elim
    | @some b m l y g s =>
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lt.le
      have b' := (scaled_odd (drop_odd r) (drop_odd s) (a:=a) (e:=u) e).2
      have t := drop_gap r s (by omega) b' (by omega)
      exact Or.inr (by omega)

theorem dropped_min {A B a b X Y} (p : Dropped A a X) (q : Dropped B b Y)
    (ne : A≠B) (last : a≠b) (e : X=Y) :
    A=a ∧ B=b ∨ min a b+4 ≤ min A B := by
  rcases lt_or_gt_of_ne last with lt|gt
  · have := dropped_gap p q ne lt e
    omega
  · have := dropped_gap q p ne.symm gt e.symm
    omega

end

end CollatzAnalysis.Collisions
