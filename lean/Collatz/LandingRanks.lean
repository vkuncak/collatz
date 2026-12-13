import Collatz.FloorRank
import Collatz.Arrivals
import Collatz.Landing

/-!
# The two ranks on shortcut steps and on visits to residue 20

A mark tests the upcoming parities (`Excursion.Exceptional`). A landing tests
a remainder of the value itself (`InS`). A nondecreasing jump of more than
three steps between consecutive marks, staying above 32, must include a visit
to $S$ after its start and at or before its end (`Excursion.long_jump_lands`).

There is a converse connection for rank failures. Use a nondecreasing deadline
at least as long as the binary logarithm. Suppose all inputs before a landing
exceed 32. If the label from Chapter 10 fails to decrease across this landing,
some mark before the endpoint also fails its comparison with the next
marked-or-base jump (`FloorRank.landing_miss`).
-/

namespace Collatz.FloorRank

open Excursion TupleBound

variable {x t : Nat} {D : Nat → Nat}

/-- The same miss criterion holds at the original shortcut clock.
No logarithm hypothesis is needed until we compare with the marks. -/
theorem step_miss (mon : Mono D) (big : 32 < x) :
    ¬ Lex (rank D (T x)) (rank D x) ↔ Hard D x ∧ x ≤ next D x := by
  by_cases h : Hard D x
  · have clk := (first mon x).1.unique (show First D x 0 from
      ⟨Or.inr h,fun i hi => by omega⟩)
    have tgt : target D x = x := by rw [target,clk]; rfl
    simp [rank,Lex,tgt,clk,h,next]
  · have b := shift mon (x := x) (s := 1) (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact fun e => e.elim (Nat.not_le_of_gt big) h)
    change target D (T x) = target D x ∧ clock D (T x) + 1 = clock D x at b
    have lt : clock D (T x) < clock D x := by omega
    simp [rank,Lex,b.1,lt,h]

theorem step_jump_iff (mon : Mono D) (long : Long D) (big : 32 < x) :
    ¬ Lex (rank D (T x)) (rank D x) ↔
    Exceptional x ∧ ¬ Lex (rank D (jump x)) (rank D x) := by
  rw [step_miss mon big]
  constructor
  · intro b
    have e := marked long b.1
    exact ⟨e,(miss_iff mon long e).mpr b⟩
  · rintro ⟨e,h⟩
    exact (miss_iff mon long e).mp h

/-- A missed decrease on any sampled interval contains a missed
marked departure. Its return may be after the interval. -/
theorem sample_miss (mon : Mono D) (long : Long D) (pos : 0 < t)
    (above : ∀ i, i < t → 32 < walk i x)
    (miss : ¬ Lex (rank D (walk t x)) (rank D x)) :
    ∃ i < t, Exceptional (walk i x) ∧
      ¬ Lex (rank D (jump (walk i x))) (rank D (walk i x)) := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    by_cases h : Lex (rank D (T x)) (rank D x)
    · cases t with
      | zero => exact (miss h).elim
      | succ t =>
        have fail : ¬ Lex (rank D (walk (t+1) (T x))) (rank D (T x)) := by
          intro b
          apply miss
          change Lex (rank D (walk (t+1) (T x))) (rank D x)
          simp [rank,Lex] at h b ⊢
          rcases h with h|⟨h,h'⟩ <;> rcases b with b|⟨b,b'⟩ <;> omega
        obtain ⟨i,le,w⟩ := ih (Nat.succ_pos t)
          (fun i l => above (i+1) (Nat.succ_lt_succ l)) fail
        exact ⟨i+1,Nat.succ_lt_succ le,w⟩
    · exact ⟨0,Nat.succ_pos _,(step_jump_iff mon long (above 0 (Nat.succ_pos _))).mp h⟩

theorem landing_miss (mon : Mono D) (long : Long D) (hx : 0 < x)
    (above : ∀ i, i < gap x → 32 < walk i x)
    (miss : ¬ Lex (rank D (landing x)) (rank D x)) :
    ∃ i < gap x, Exceptional (walk i x) ∧
      ¬ Lex (rank D (jump (walk i x))) (rank D (walk i x)) :=
  sample_miss mon long (gap_spec hx).1 above miss

end Collatz.FloorRank

namespace Collatz.Excursion

/-- From residue 26, odd inputs preserve the residue. The first
even step leads to residue 13 and the next step to residue 20. -/
private theorem from26 {x t : Nat} (r : x%27 = 26)
    (zeros : oddCount t x + 2 ≤ t) : ∃ i, 0 < i ∧ i ≤ t ∧ InS (walk i x) := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    rw [oddCount] at zeros
    by_cases even : x%2 = 0
    · have a : T x % 27 = 13 := by rw [T,ite_eq_left even]; omega
      have b : T (T x) % 27 = 20 := by rw [T]; split <;> omega
      exact ⟨2,by decide,by omega,b⟩
    · have a : T x % 27 = 26 := by rw [T,ite_eq_right even]; omega
      obtain ⟨i,p,l,s⟩ := ih a (by omega)
      exact ⟨i+1,by omega,by omega,s⟩

/-- Every growing marked return longer than three shortcut steps
contains a positive-time visit to 20 mod 27, possibly at the end. -/
theorem long_jump_lands {x t : Nat} (long : 3 < t) (start : Exceptional x)
    (endpt : Exceptional (walk t x))
    (before : ∀ i, 0 < i → i < t → 32 < walk i x ∧ ¬ Exceptional (walk i x))
    (grow : x ≤ walk t x) : ∃ i, 0 < i ∧ i ≤ t ∧ InS (walk i x) := by
  obtain ⟨cases,prefixes⟩ := jump_growth_cases (by omega) start endpt before grow
  have h := prefixes 3 (by decide) (by omega)
  have odds : oddCount 3 x = 3 := by
    have bound : oddCount 3 x ≤ 3 := by simp [oddCount]; omega
    omega
  have r : walk 3 x % 27 = 26 := by
    simp [oddCount] at odds
    change T (T (T x)) % 27 = 26
    have a : 2*T x = 3*x+1 := by rw [T]; split <;> omega
    have b : 2*T (T x) = 3*T x+1 := by
      by_cases z : T x % 2 = 0
      · omega
      rw [T,ite_eq_right z]; omega
    have c : 2*T (T (T x)) = 3*T (T x)+1 := by
      by_cases z : T (T x) % 2 = 0
      · omega
      rw [T,ite_eq_right z]; omega
    omega
  have s := oddCount_add 3 (t-3) x
  rw [Nat.add_sub_of_le (by omega)] at s
  obtain ⟨i,p,l,hit⟩ := from26 (t := t-3) r (by omega)
  refine ⟨3+i,by omega,by omega,?_⟩
  rw [show walk (3+i) x = walk i (walk 3 x) from orbit_add T _ _ _]
  exact hit

end Collatz.Excursion
