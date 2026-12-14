import CollatzAnalysis.IsolatedPeaks

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# The rise count in words weighted by squared slopes

Center ten times the rise count at nine times the length.
Prepending a new bit adds either minus nine or one with
probabilities one tenth and nine tenths. The centered
square increases by nine in expectation.
-/

def centered (w : Word) := 10*(ones w:ℝ)-9*w.length

theorem centered_fall (w : Word) : centered (false::w) = centered w - 9 := by
  simp only [centered,ones_fall,List.length_cons,Nat.cast_add,Nat.cast_one]
  ring

theorem centered_rise (w : Word) : centered (true::w) = centered w + 1 := by
  simp only [centered,ones_rise,List.length_cons,Nat.cast_add,Nat.cast_one]
  ring

theorem centered_second (n : ℕ) :
    (draw nine n).mean (fun w => centered w ^ 2) = 9*n := by
  induction n with
  | zero => rw [draw_zero]; simp [centered,ones]
  | succ n ih =>
    have f (w : Word) : centered (false::w)^2 = centered w^2 - 18*centered w + 81 := by
      rw [centered_fall]
      ring
    have r (w : Word) : centered (true::w)^2 = centered w^2 + 2*centered w + 1 := by
      rw [centered_rise]
      ring
    rw [draw_step]
    simp only [f,r]
    rw [Law.add,Law.sub,Law.lmul,Law.const,Law.add,Law.add,Law.lmul,Law.const,ih]
    push_cast
    ring

def typical (w : Word) : Prop := centered w ^ 2 ≤ 3600*(w.length:ℝ)

def safe (w : Word) : Prop :=
  typical w ∧ room w ≤ 100 ∧ 1/27 ≤ Mixing.endpoint w

def loss (n : ℕ) (w : Word) :=
  centered w ^ 2 / (3600*n) + room w / 100 + 1/729

theorem loss_mean {n : ℕ} (h : 0<n) : (draw nine n).mean (loss n) ≤ 1/100 := by
  unfold loss
  rw [Law.add,Law.add,Law.div,Law.div,Law.const,centered_second]
  have e : 9*(n:ℝ)/(3600*n) = 1/400 := by field_simp; norm_num
  rw [e]
  have b := first_bound n
  unfold first at b
  linarith

theorem loss_nonneg (n : ℕ) (w : Word) : 0 ≤ loss n w := by
  have := room_nonneg w
  unfold loss
  positivity

theorem loss_covers {n : ℕ} {w : Word} (l : w.length=n) (p : ¬safe w) :
    Mixing.endpoint w ^ 2 ≤ loss n w := by
  have r := room_nonneg w
  obtain ⟨e,a⟩ := endpoint_mem w
  have u : Mixing.endpoint w^2 ≤ 1 := by nlinarith
  have t : 0 ≤ centered w ^ 2 / (3600*n) := by positivity
  unfold loss
  simp only [safe,typical,l,not_and,not_le] at p
  by_cases b : centered w^2 ≤ 3600*(n:ℝ)
  · by_cases g : room w ≤ 100
    · nlinarith [p b g]
    linarith
  have pos : 0 < n := by
    by_contra! f
    have : w=[] := List.length_eq_zero_iff.mp (by omega)
    simp [this,centered,ones] at b
  have k : 1 ≤ centered w ^ 2 / (3600*n) :=
    (one_le_div (by positivity)).mpr (le_of_not_ge b)
  linarith

end

end CollatzAnalysis.Pairs
