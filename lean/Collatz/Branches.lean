import Collatz.Loops

/-!
# Two exits and arbitrarily large expanding jumps

Among the marked inputs (`InS`), exactly 20 and 128 lead directly
to 1 (`landing_exits`). To verify the latter, halve 128 repeatedly.
All intermediate powers of two miss $S$. At the opposite extreme, $x+1$ containing many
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

/-!
## Which numbers land directly at 1?

Here is a small inverse problem we can solve completely. Fix the output
1 and ask for all the possible starting values of **one** jump
(`landing`). This set is the *fibre over 1*. Reaching 1 after many jumps
is a different question.

Start at 1 and undo one step (`T`) at a time. We may double, and when
$y\equiv2\bmod3$ we can also go back to $(2y-1)/3$. A branch ends as
soon as we encounter a mark (`InS`). Pure doubling reaches 128. One
branch from 8 goes back through 5 and 10 to 20. The two other
branches reach 3 and 21. These last two are multiples of three, so
every further inverse step has to double. No such doubling can reach
a mark. Starting from 1 itself is allowed because its first **positive**
return goes through 2.

The full list (`TerminalFibre`) therefore has a finite part and two
infinite sequences. The equivalence (`terminal_fibre`) proves both that
the list works and that it is exhaustive. For example, $42$ goes
through $21,32,16,8,4,2$ to 1. By contrast, the next stop from 40 is
20, even though 40 also eventually reaches 1.
-/

/-- All candidates for a single landing at 1, without restricting the source. -/
def TerminalFibre (x : Nat) : Prop :=
  x ∈ [1, 2, 4, 8, 16, 32, 64, 128, 5, 10, 20] ∨
  ∃ j : Nat, x = 3 * 2^j ∨ x = 21 * 2^j

private theorem multiple_continue {x : Nat} (pos : 0 < x) (dvd : x % 3 = 0) :
    landing (2*x) = landing x := by
  have step : T (2*x) = x := by unfold T; split <;> omega
  have no : ¬ Stop (T (2*x)) := by rw [step]; unfold Stop InS; omega
  exact (gap_continue (by omega) no).2.trans (congrArg landing step)

private theorem multiple_terminal {x : Nat} (pos : 0 < x) (dvd : x % 3 = 0) :
    landing x = 1 ↔ ∃ j : Nat, x = 3 * 2^j ∨ x = 21 * 2^j := by
  constructor
  · intro last
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases even : x % 2 = 0
      · have h : 2*(x/2) = x := by omega
        have sub := multiple_continue (x:=x/2) (by omega) (by omega)
        rw [h] at sub
        obtain ⟨j,hj⟩ := ih (x/2) (by omega) (by omega) (by omega) (sub.symm.trans last)
        exact ⟨j+1, by rw [Nat.pow_succ]; omega⟩
      · have step : 2*T x = 3*x+1 := by rw [T, ite_eq_right even]; omega
        have no : ¬ Stop (T x) := by
          intro s
          have := (gap_stop pos s).2
          omega
        have tail := (gap_continue pos no).2.symm.trans last
        have pre := back_to_exit (x:=T x) (t:=gap (T x)) (by omega) tail
          (gap_spec (T_pos pos)).2.2.2
        unfold Interior at pre
        unfold Stop InS at no
        exact ⟨0, by rw [Nat.pow_zero]; omega⟩
  · rintro ⟨j,h⟩
    induction j generalizing x with
    | zero => rcases h with rfl | rfl <;> decide
    | succ j ih =>
      rw [Nat.pow_succ] at h
      have eq : 2*(x/2) = x := by omega
      have sub := multiple_continue (x:=x/2) (by omega) (by omega)
      rw [eq] at sub
      exact sub.trans (ih (by omega) (by omega) (by omega))

theorem terminal_fibre {x : Nat} (hx : 0 < x) :
    landing x = 1 ↔ TerminalFibre x := by
  constructor
  · intro h
    by_cases dvd : x % 3 = 0
    · exact Or.inr ((multiple_terminal hx dvd).mp h)
    · have pre := back_to_exit (x:=x) (t:=gap x) dvd h (gap_spec hx).2.2.2
      unfold Interior at pre
      left
      simp only [List.mem_cons, List.not_mem_nil]
      omega
  · rintro (h | ⟨j,h⟩)
    · have finite : ∀ y ∈ [1, 2, 4, 8, 16, 32, 64, 128, 5, 10, 20], landing y = 1 := by
        decide
      exact finite x h
    · exact (multiple_terminal hx (by omega)).mpr ⟨j,h⟩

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
