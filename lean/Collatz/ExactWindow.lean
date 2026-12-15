import Collatz.HalfInput

/-!
# Count the right words, then correct a short interval

There is an advantage to the stricter test
$3^{h_i}>2^i$. For $t\ge2$ every selected word
really is still waiting (`DropScan.passes_wait`).
But could a rejected start still be waiting?
An additive term in the affine formula might prevent
a small multiplier from giving a real drop.

Suppose we can exclude that possibility above a
threshold $F$. Count the strict words by ranks,
then test only $2\le x<\min(F,N)$ for a waiting start
that failed the strict test (`DropScan.directCorrection`).
Add the two counts. This is exact (`DropScan.exact_count`),
including when the correction is nonzero. Through step
447 the rank count alone suffices (`DropScan.exact_small`).
-/

namespace Collatz.DropScan

open WordGrowth WordComparison

variable {t F x L n a b : Nat}

theorem above_half (e : aboveLine t x) : halfLine t x :=
  Nat.lt_of_lt_of_le e (by omega)

theorem passes_wait (m : 2≤t) (p : ∀ i≤t, 0<i → aboveLine i (oddCount i x)) :
    Waiting t x := by
  refine ⟨?_,grows_above p⟩
  have d := p 2 m (by decide)
  apply Nat.le_of_not_gt
  intro low
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> revert d <;> decide

theorem exact_high (g : Accurate F L) (m : 2≤t) (l : t≤L) (h : F≤x) :
    Waiting t x ↔ ∀ i≤t, 0<i → aboveLine i (oddCount i x) := by
  constructor
  · intro r i p u
    have a := high_timely g h (Nat.le_trans p l) (fun j z => r.2 j (by omega))
    exact Nat.lt_of_le_of_ne a (unequal u _)
  exact passes_wait m

theorem high_cover (g : Accurate F L) (m : 2≤t) (l : t≤L) :
    Covers aboveLine F t :=
  ⟨fun _ w h => (exact_high g m l h).mp w,fun _ _ _ _ => above_half⟩

def directCorrection (n t : Nat) :=
  ((List.range n).filter fun x => decide
    (Waiting t x ∧ ¬∀ i≤t, 0<i → aboveLine i (oddCount i x))).length

theorem correction_split (m : 2≤t) (n : Nat) :
    (lateRows n t).length=(exactRows aboveLine t n).length+directCorrection n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lateRows,directCorrection,exactRows,List.range_succ,List.filter_append,
      List.length_append,List.filter_cons,List.filter_nil,decide_eq_true_eq] at ih ⊢
    by_cases p : ∀ i≤t, 0<i → aboveLine i (oddCount i n)
    · have q : ¬(Waiting t n ∧ ¬∀ i≤t, 0<i → aboveLine i (oddCount i n)) :=
        fun z => z.2 p
      rw [ite_eq_left (passes_wait m p),ite_eq_left p,ite_eq_right q,List.length_singleton,
        List.length_nil]
      omega
    rw [ite_eq_right p,List.length_nil]
    simp only [and_iff_left p]
    omega

theorem correction_stops (c : Covers aboveLine F t) (n : Nat) :
    directCorrection n t=directCorrection (min F n) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.lt_or_ge n F with r|r
    · rw [Nat.min_eq_right r]
    rw [Nat.min_eq_left r] at ih
    rw [Nat.min_eq_left (by omega),← ih]
    have f : ¬(Waiting t n ∧ ¬∀ i≤t, 0<i → aboveLine i (oddCount i n)) :=
      fun b => b.2 (c.1 n b.1 r)
    simp only [directCorrection,List.range_succ,List.filter_append,List.filter_cons,
      List.filter_nil,decide_eq_true_eq,ite_eq_right f,List.append_nil]

theorem exact_count (c : Covers aboveLine F (a+b)) (m : 2≤a+b) (size : n≤2^(a+b)) :
    (lateRows n (a+b)).length =
      ranked aboveLine a b n + directCorrection (min F n) (a+b) := by
  rw [ranked_eq _ size,correction_split m,correction_stops c]

theorem exact_small (m : 2≤a+b) (l : a+b≤447) (size : n≤2^(a+b)) :
    (lateRows n (a+b)).length = ranked aboveLine a b n := by
  rw [ranked_eq _ size]
  simp only [lateRows,exactRows,above_exact m l]

end Collatz.DropScan
