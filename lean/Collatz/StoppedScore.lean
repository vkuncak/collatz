import Collatz.ExactCharges

/-!
# If the program stops, the score is bounded

Write $L=2^b$. If every word stops (`Digit.Ends`),
each path starting below $L$ reaches 0 or 1
in at most $L$ steps. Otherwise a repeated state
would let us delete a loop from the shortest route
to the exit (`Digit.short_exit`).

When counting inputs we keep applying the machine
map after an exit. The remaining path stays at 0
or alternates between 1 and 2, with the possible
extra transition from 1 to 0 at the smallest width.
Every pair of successive inputs in this tail has
at most one odd member (`Digit.tail_score`).

Together these facts give $2h\le t+L+1$
(`Digit.Ends.balanced`) and in particular
$5h\le3t+3(L+1)$ (`Digit.Ends.score`).
At $b=63$ such a bound is too large for a useful
numerical estimate. For this direction of the
equivalence we only need finiteness.
-/

namespace Collatz.Digit

open Wrap

def Ends (b : Nat) := ∀ x < 2^(b+1), Stops (b+1) x

variable {b x t m l : Nat}

theorem short_exit (s : x<2^b) (a : Stops (b+1) x) :
    ∃ t ≤ 2^b, orbit (step (b+1)) t x ≤ 1 := by
  obtain ⟨n,h⟩ := a
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n≤2^b
    · exact ⟨n,e,h⟩
    have bound (i : Nat) (_ : i≤2^b) : orbit (step (b+1)) i x<2^b := by
      cases i with
      | zero => exact s
      | succ i => rw [orbit_succ];exact lower
    obtain ⟨i,j,d,c,f⟩ := pair _ bound
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show j≤n by omega)
    apply ih (i+u) (by omega)
    rw [orbit_add] at h
    rwa [orbit_add,f]

theorem tail_score (p : 0<b) (s : x≤2) (t : Nat) :
    2*odds (b+1) t x ≤ t+x%2 := by
  induction t generalizing x with
  | zero => change 2*0 ≤ _;omega
  | succ t ih =>
    have l : step (b+1) x ≤ 2 :=
      Nat.le_trans (Nat.mod_le _ _) (by unfold T;split <;> omega)
    have a := ih l
    rw [odds_succ]
    by_cases q : x%2=0
    · omega
    have u : step (b+1) x%2=0 := by
      change T x%2^b%2=0
      rw [parity p,show x=1 by omega]
      rfl
    omega

theorem machine_count (w t x : Nat) : odds w t x≤t := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [odds_succ]
    have := ih (step w x)
    omega

theorem Ends.balanced (p : 0<b) (a : Ends b) : Cap b 2 1 (2^b+1) := by
  intro x s t
  have h := a x (Nat.lt_of_lt_of_le s (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨j,l,q⟩ := short_exit s h
  by_cases u : t<j
  · have := machine_count (b+1) t x
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  have := tail_score p (Nat.le_trans q (by decide : 1≤2)) k
  have := machine_count (b+1) j x
  rw [odds_add]
  omega

theorem Ends.score (p : 0<b) (a : Ends b) : Cap b 5 3 (3*(2^b+1)) := by
  intro x s t
  have := a.balanced p x s t
  omega

end Collatz.Digit
