import CollatzAnalysis.AllBands
import CollatzAnalysis.PolynomialCopies
import Collatz.LaterScore
import Collatz.OneBinary
import Collatz.WaitingRows

/-!
# The smallest start for its own endpoint

Use `GapThrough n C` to exclude a first loss with
$3x\ge Cn$. For $x\ge 2^n$ we can supply the bound for
every $n$. A small integer check handles $n<12$, one
Farey certificate reaches 2500 and the existing effective
estimate handles the remaining deadlines.

As a result a word wins if and only if its first positive
copy is the least starting number for its endpoint by
that same deadline. All longer copies agree. The separate
polynomial threshold for smaller starts takes `RhinTwo`
as an explicit input.
-/

namespace CollatzAnalysis.Survival

open Collatz Multiplier FirstRows LastSource

theorem short_binary_gap :
    ∀ n<12, ∀ t≤n, ∀ b≤t, 0<t → 3^b<2^t →
      3^b<(3*2^n/n)*(2^t-3^b) := by
  decide +kernel

theorem gap_at_binary (n : ℕ) : ∃ C, GapThrough n C ∧ C*n≤3*2^n := by
  by_cases short : n<12
  · exact ⟨3*2^n/n,fun t b p l a => short_binary_gap n short t l b a p,
      Nat.div_mul_le_self ..⟩
  by_cases mid : n≤2500
  · refine ⟨1024, fun t b p l => Comparison.medium_gap t b p (by omega),?_⟩
    suffices ∀ d, 12 ≤ d → 1024*d ≤ 3*2^d from this _ (by omega)
    intro d lo
    induction lo with
    | refl => decide
    | @step d h ih =>
      have z : 12≤d := h
      rw [Nat.pow_succ]
      omega
  let u := n/2
  have a : 341≤u := by unfold u;omega
  have b : n≤u*2^79 := by unfold u;omega
  have c := b.trans (Suffix.half_bits a)
  refine ⟨2^u,Suffix.long_gap a b,?_⟩
  calc
    _ ≤ 2^u*2^u := Nat.mul_le_mul_left _ c
    _ = 2^(u+u) := (Nat.pow_add ..).symm
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (by unfold u;omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

theorem binary_minimum {x n : ℕ} (high : 2^n≤x) :
    (LeastBy n (walk n x) x ↔ ¬Loss x n) ∧ (OwnRow x n ↔ ¬Loss x n) := by
  obtain ⟨C,g,b⟩ := gap_at_binary n
  exact least_at_size g b high

theorem binary_copy (x n : ℕ) :
    (LeastBy n (walk n (x+2^n)) (x+2^n) ↔ ¬Loss x n) ∧
    (OwnRow (x+2^n) n ↔ ¬Loss x n) := by
  have a := binary_minimum (x:=x+2^n) (n:=n) (by omega)
  rwa [loss_step] at a

theorem shift_loss_exact (x n : ℕ) : ShiftLoss x n ↔ Loss x n := by
  rw [shift_loss_iff,(binary_copy x n).1,not_not]

theorem shift_loss_later {x n m : ℕ} (p : ShiftLoss x n) (l : n≤m) : ShiftLoss x m := by
  rw [shift_loss_exact,← rejected_iff_loss]
  exact rejected_later ((rejected_iff_loss ..).mpr p.loss) l

theorem shift_wait (x i n : ℕ) :
    i<waitLoss x n ↔ i<n ∧ ¬ShiftLoss x i := by
  rw [waitLoss_gt,rejected_iff_loss,shift_loss_exact]

theorem start_period {x n : ℕ} (b : 2^n≤x) :
    OwnRow (x+2^n) n ↔ OwnRow x n := by
  rw [(binary_copy x n).2,(binary_minimum b).2]

theorem all_prefixes (x n : ℕ) : (¬ShiftLoss x n) ↔ ∀ i≤n, OwnRow (x+2^n) i := by
  rw [shift_loss_exact,← (binary_copy x n).2]
  exact ⟨fun p i l => First.prefix p l,fun p => p n le_rfl⟩

theorem polynomial_minimum (rh : RhinTwo) {x n : ℕ} (lo : 2≤n)
    (big : (2+n^14)*n≤3*x) :
    (LeastBy n (walk n x) x ↔ ¬Loss x n) ∧ (OwnRow x n ↔ ¬Loss x n) :=
  least_own_iff (Comparison.rhin_gap rh lo) (polynomial_covers rh n)
    (by rw [show n^14+1+1=2+n^14 by omega];exact big) big

theorem early_minimum {n x y s : ℕ} (big : 2^n≤x)
    (a : LeastBy n y x) (u : s≤n) (e : walk s x=y) : AtProfile n y x s := by
  have b : 2^s≤x := (Nat.pow_le_pow_right (by decide) u).trans big
  have p := (binary_minimum b).1.mp (a.at_visit u e)
  exact visit_max (C:=0) a u e p ((Nat.two_pow_pos _).trans_le big) (Or.inl big)

theorem early_polynomial (rh : RhinTwo) {n x y s : ℕ}
    (lo : 2≤n) (big : (2+n^14)*n≤3*x)
    (a : LeastBy n y x) (u : s≤n) (e : walk s x=y) : AtProfile n y x s := by
  have b : (n^14+1)*n≤3*x := (Nat.mul_le_mul_right _ (by omega : n^14+1≤2+n^14)).trans big
  have p : 0<(2+n^14)*n := Nat.mul_pos (by omega) (by omega)
  exact visit_with_gaps (Comparison.rhin_gap rh lo) (polynomial_covers rh n)
    b big (by omega) a u e

theorem early_first {n x y s : ℕ} (big : 2^n≤x)
    (a : LeastBy n y x) (u : s≤n) (e : walk s x=y) : OwnRow x s :=
  first_from_profile a (fun _ l => early_minimum big a l) u e

theorem excess_at_large_start {n y : ℕ} (big : 2^n≤leastInput n y) :
    excess n (y+3^n)=excess n y := by
  have a := least_spec n y
  obtain ⟨s,u,e⟩ := a.1
  exact (excess_eq_iff n y).mpr
    ⟨⟨s,early_minimum big a u e⟩,fun v t p => input_le p.1 p.2.1⟩

theorem check_first_starts (n : ℕ) :
    (∀ y, Preferred n y (leastInput n y)) ↔
    (∀ x<2^n, ∀ s≤n, LeastBy n (walk s x) x → Preferred n (walk s x) x) := by
  constructor
  · intro g x _ s _ a
    have k := g (walk s x)
    rw [(least_spec ..).unique a] at k
    exact k
  intro g y
  have a := least_spec n y
  obtain ⟨s,u,e⟩ := a.1
  by_cases b : 2^n≤leastInput n y
  · exact ⟨⟨s,early_minimum b a u e⟩,fun _ _ p => input_le p.1 p.2.1⟩
  have h := g (leastInput n y) (by omega) s u
  rw [e] at h
  exact h a

end CollatzAnalysis.Survival
