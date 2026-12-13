import Collatz.Loops

/-!
# Two exits and arbitrarily large expanding jumps

The two exceptional inputs in the section are 20 and 128. Their next
stop is 1. To verify the latter, halve 128 repeatedly. All intermediate
powers of two miss $S$. At the opposite extreme, $x+1$ containing many
factors of 2 can force a long upward run before the next visit. The
calculation `landing_burst` isolates the last two steps of that run.

These computations use only the first-hit contract, without assumptions
on convergence or on the existence of cycles.
-/

namespace Collatz

theorem gap_stop {x : Nat} (hx : 0 < x) (h : Stop (T x)) :
    gap x = 1 ∧ landing x = T x := by
  have s := gap_spec hx
  have g : gap x = 1 := by
    have := s.1
    by_cases lt : 1 < gap x
    · exact False.elim (s.2.2.2 1 (by decide) lt h)
    · omega
  exact ⟨g,by rw [landing,g]; rfl⟩

/-- A nonstopping step can be peeled off without changing the landing. -/
theorem gap_continue {x : Nat} (hx : 0 < x) (h : ¬ Stop (T x)) :
    gap x = gap (T x) + 1 ∧ landing x = landing (T x) := by
  obtain ⟨a,_,s,m⟩ := gap_spec hx
  obtain ⟨b,_,s',m'⟩ := gap_spec (T_pos hx)
  have g : gap x = gap (T x) + 1 := by
    cases e : gap x with
    | zero => omega
    | succ d =>
      unfold landing at s
      rw [e] at s
      have hd : 0 < d := by
        by_cases eq : d = 0
        · subst d; exact False.elim (h s)
        · omega
      by_cases hl : d < gap (T x)
      · exact False.elim (m' d hd hl s)
      by_cases hr : gap (T x) < d
      · exact False.elim (m (gap (T x)+1) (by omega) (by omega) s')
      omega
  exact ⟨g,by rw [landing,g]; rfl⟩

-- Reverse closure of the terminal chain among units modulo three.
private def Interior (x : Nat) : Prop :=
  x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 ∨ x = 16 ∨ x = 32 ∨ x = 64 ∨ x = 5 ∨ x = 10

private theorem prev_unit {x : Nat} (u : x%3 ≠ 0) (h : Interior (T x)) :
    Interior x ∨ x = 20 ∨ x = 128 := by
  unfold Interior T at *
  split at h <;> omega

private theorem back_to_exit {x t : Nat} (u : x%3 ≠ 0)
    (e : walk t x = 1) (no : ∀ i, 0 < i → i < t → ¬ Stop (walk i x)) :
    Interior x ∨ x = 20 ∨ x = 128 := by
  induction t generalizing x with
  | zero => exact .inl (.inl e)
  | succ t ih =>
    have nu : T x % 3 ≠ 0 := by unfold T; split <;> omega
    have h := ih (x:=T x) nu e (fun i _ hi => no (i+1) (by omega) (by omega))
    apply prev_unit u
    rcases h with h | h | h
    · exact h
    all_goals
      cases t with
      | zero =>
        change T x = 1 at e
        omega
      | succ t =>
        have ns : ¬ Stop (T x) := no 1 (by decide) (by omega)
        rw [h] at ns
        exact False.elim (ns (by decide))

/-- The two last possible S-states on any convergent orbit visiting S. -/
theorem landing_exits {x : Nat} (hx : InS x) :
    landing x = 1 ↔ x = 20 ∨ x = 128 := by
  unfold InS at hx
  constructor
  · intro h
    have e := back_to_exit (x:=x) (t:=gap x) (by omega) h
      (gap_spec (x:=x) (by omega)).2.2.2
    unfold Interior at e
    omega
  · rintro (rfl | rfl) <;> decide

theorem landing_stays {x : Nat} (hx : InS x) :
    InS (landing x) ↔ x ≠ 20 ∧ x ≠ 128 := by
  have pos : 0 < x := by unfold InS at hx; omega
  have exits := landing_exits hx
  have stop := (gap_spec pos).2.2.1
  unfold Stop InS at *
  omega

/-- The entire self-loop at residue 26, then 13 and the compulsory return. -/
theorem run26 (r u x : Nat) (ho : u % 2 = 1) (hr : x%27 = 26)
    (e : x+1 = 2^r * u) :
    gap x = r+2 ∧ landing x = walk 2 (3^r * u - 1) := by
  induction r generalizing u x with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at *
    have h13 : T x % 27 = 13 := by unfold T; split <;> omega
    have hs : Stop (T (T x)) := by
      right
      change T (T x) % 27 = 20
      rw [T]
      split <;> omega
    have p := gap_continue (x:=x) (by omega) (by unfold Stop InS; omega)
    have q := gap_stop (x:=T x) (by omega) hs
    rw [p.1,p.2,q.1,q.2,show u-1=x by omega]
    exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^r), Nat.mul_assoc] at e
    have hr' : T x % 27 = 26 := by unfold T; split <;> omega
    have e' : T x + 1 = 2^r * (3*u) := by
      rw [Nat.mul_left_comm]
      unfold T
      split <;> omega
    have p := gap_continue (x:=x) (by omega) (by unfold Stop InS; omega)
    have q := ih (3*u) (T x) (by omega) hr' e'
    rw [p.1,p.2,q.1,q.2,Nat.pow_succ,Nat.mul_assoc]
    exact ⟨rfl,rfl⟩

/-- All starts in S with at least two initial odd steps admit a closed
formula. Here r counts only the extra odd steps beyond the first two. -/
theorem landing_burst {x : Nat} (hx : InS x) (r u : Nat) (ho : u%2=1)
    (e : x+1 = 2^(r+2) * u) :
    gap x = r+4 ∧ landing x = walk 2 (3^(r+2) * u - 1) := by
  unfold InS at hx
  rw [Nat.pow_add, Nat.mul_comm (2^r), Nat.mul_assoc] at e
  have h17 : T x % 27 = 17 := by unfold T; split <;> omega
  have h26 : T (T x) % 27 = 26 := by unfold T; split <;> split <;> omega
  have e' : T (T x)+1 = 2^r*(9*u) := by
    rw [Nat.mul_left_comm]
    unfold T
    split <;> split <;> omega
  have p := gap_continue (x:=x) (by omega) (by unfold Stop InS; omega)
  have q := gap_continue (x:=T x) (by omega) (by unfold Stop InS; omega)
  have w := run26 r (9*u) (T (T x)) (by omega) h26 e'
  rw [p.1,p.2,q.1,q.2,w.1,w.2,Nat.pow_add,Nat.mul_assoc]
  exact ⟨rfl,rfl⟩

end Collatz
