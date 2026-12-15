import Collatz.GapOdd

/-!
# The three low positions

If $b=0,1,2$, we cannot keep three more digits
below the chosen position. We can afford to check
every possible $y<K$ directly (`Gap.smallCheck`).
Summing over the eleven gaps gives 28,658 starts.

Here are the sufficient deadlines $D$ in **steps**
(`Gap.delay`). We count both endpoints, so the
claim rules out $D+1$ consecutive values in the
band (`Gap.deadline`). No optimality is needed.

| Gap $j$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $D$ | 0 | 1 | 4 | 6 | 10 | $b+6$ |

| Gap $j$ | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|
| $D$ | 20 | 15 | 22 | 20 | 33 |
-/

namespace Collatz.Gap

open Wrap Digit

def band (b j x : Nat) := 2^b≤x ∧ x<2^(b+j) ∧ bit b x=0

def run (b j n x : Nat) : Prop := ∀ i≤n, band b j (orbit (step (b+j+1)) i x)

def there (b j x : Nat) := decide (2^b≤x ∧ x<2^(b+j) ∧ bit b x=0)

def follows (b j : Nat) : Nat → Nat → Bool
  | 0, x => there b j x
  | n+1, x => there b j x && follows b j n (step (b+j+1) x)

def smallCheck : Bool :=
  (List.range 3).all fun b =>
    (List.range 11).all fun k =>
      (List.range (2^(b+(k+1)))).all fun x => !follows b (k+1) (delay b (k+1)) x

def pass := good && smallCheck

variable {b j x n : Nat}

theorem scan_true (a : run b j n x) : follows b j n x=true := by
  have f : there b j x=true := decide_eq_true (a 0 (by omega))
  induction n generalizing x with
  | zero => exact f
  | succ n ih =>
    have r : run b j n (step (b+j+1) x) := fun i l => a (i+1) (by omega)
    rw [follows,f,ih r (decide_eq_true (r 0 (by omega))),Bool.true_and]

theorem deadline (ok : pass=true) (gap : 0<j) (limit : j≤11) :
    ¬run b j (delay b j) x := by
  obtain ⟨g,s⟩ := Bool.and_eq_true _ _ |>.mp ok
  by_cases low : b<3
  · intro a
    have size : band b j x := a 0 (by omega)
    have h := List.all_eq_true.mp s b (List.mem_range.mpr low)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt gap)
    have w := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
    have r := List.all_eq_true.mp w x (List.mem_range.mpr size.2.1)
    simp [scan_true a] at r
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
  rw [Nat.add_comm 3]
  exact escape g gap limit

end Collatz.Gap
