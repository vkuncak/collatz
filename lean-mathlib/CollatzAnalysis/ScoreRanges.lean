import CollatzAnalysis.Accurate
import Collatz.IntegerScore
import Collatz.CoefficientSearch

/-!
# Two integer counters, and a first-drop comparison

The proof in `Farey.lower` uses only a determinant and a rigorous
enclosure of $\log_2 3$. The same two fractions give a small
integer counter. They certify both comparisons, one between
powers, and one between the states themselves on high stretches.

The last theorem states the published small-start result of Rozier
and Terracol as an explicit hypothesis. The order comparisons for
high stretches and band records do not use it.
-/

namespace CollatzAnalysis.Comparison

open Collatz Collatz.LastSource Collatz.WordComparison Gelfond Real

theorem score_of_farey {p q r s N : ℕ} {D : ℚ} (ok : Farey.check p q r s N D) :
    Separates p q (N-1) := by
  obtain ⟨neg,high⟩ := Farey.edges ok
  unfold Farey.check at ok
  obtain ⟨qpos,spos,adj,size,_,dp,_⟩ := of_decide_eq_true ok
  have ph : 0 < Lam p q := lt_trans (by exact_mod_cast dp) high
  have l2 := log_pos (show (1:ℝ) < 2 by norm_num)
  intro t h tp len
  have rel : 2^t < 3^h ↔ Lam t h < 0 := by
    have e : (2:ℝ)^t < 3^h ↔ Lam t h < 0 := by
      rw [← log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow]
      exact (sub_neg).symm
    rw [← e]
    norm_cast
  rw [rel]
  constructor
  · intro ne
    by_contra! bad
    have le : (p:ℝ)*h ≤ q*t := by exact_mod_cast bad
    have a := mul_lt_mul_of_pos_left ne (show (0:ℝ)<q by positivity)
    have b := mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) ph.le
    unfold Lam at a b
    linarith only [a,b,mul_le_mul_of_nonneg_right le l2.le]
  intro gt
  have hp : 0 < h := by
    by_contra! no
    rw [show h=0 by omega,mul_zero] at gt
    omega
  have b : s*t ≤ r*h := Nat.le_of_not_gt fun w =>
    Nat.not_le_of_gt (show t < p+r by omega) (Farey.numerator adj gt w)
  have a := mul_lt_mul_of_pos_left neg (show (0:ℝ)<h by positivity)
  have le : (s:ℝ)*t ≤ r*h := by exact_mod_cast b
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ s by positivity)
  unfold Lam at a ⊢
  linarith only [a,mul_le_mul_of_nonneg_right le l2.le]

theorem long_counter : Separates 10439860591 6586818670 114208327603 := by
  have cert : Farey.check 10439860591 6586818670 103768467013 65470613321
      114208327604 (1/100000000000) := by decide +kernel
  exact score_of_farey cert

theorem long_block {k n : ℕ} (large : 71 ≤ k) (len : n < 114208327604) (a : ℕ) :
    runningMax k (a+n) = max (runningMax k a) (scoreBlock 10439860591 6586818670 k a n) :=
  by_score at_71 long_counter (by omega) (Nat.pow_le_pow_right (by decide) large)
    (by omega) a

theorem short_cert : Farey.check 630138897 397573379 9809721694 6189245291
    10439860591 (1/10000000000) := by decide +kernel

theorem short_counter : Separates 630138897 397573379 10439860590 :=
  score_of_farey short_cert

theorem short_gap : GapThrough 10439860590 10000000000 := by
  intro t h _ le _ lt
  apply Suffix.from_log (by decide) lt
  intro p
  have a := Farey.lower short_cert p (by omega)
  push_cast at a ⊢
  exact a

theorem at_64 : Accurate (2^64) (2^33) := by
  have g : GapThrough (2^33) 10000000000 :=
    fun t h tp le up low => short_gap t h tp (le.trans (by decide)) up low
  apply accurate (N:=2^64) g <;> decide

theorem short_block {k n : ℕ} (large : 64 ≤ k) (len : n ≤ 2^33) (a : ℕ) :
    runningMax k (a+n) = max (runningMax k a) (scoreBlock 630138897 397573379 k a n) := by
  rw [short_counter.block (len.trans (by decide)),at_64.extend
    (k:=k) (by omega) (Nat.pow_le_pow_right (by decide) large) len]

/-- Consequence of Rozier and Terracol, Corollary 5.4, in bounded-search language. -/
def SmallStartCST : Prop := ∀ x, 2 ≤ x → x ≤ 28*10^18 → Agrees x

theorem at_record : Accurate (28*10^18) 10439860590 :=
  accurate short_gap (by decide) (by decide)

theorem all_starts (rt : SmallStartCST) {x b : ℕ} (pos : 2 ≤ x)
    (le : b < 10439860591) : Lesson.dropTime? x b = coefficientDrop? x b := by
  rcases Nat.le_total x (28*10^18) with small|large
  · exact rt x pos small b
  exact at_record.search large (by omega)

end CollatzAnalysis.Comparison
