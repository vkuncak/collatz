import CollatzAnalysis.Farey
import Collatz.LastSource

/-!
# From a small start to a large multiplier on a suffix

In the shortcut map, take any path ending at $3^h A-1$ whose
start is at most $A-1$. Through 114,208,327,603 steps, if
$A\ge 2^{71}$, a nonempty suffix has multiplier strictly larger
than $3^h$. Its start is strictly smaller than $A-1$.

This assertion about paths needs no computational verification
of an initial interval. One application is to a closed path
based at its minimum. The application to *all* nontrivial
cycles uses an external lower bound for that minimum.
-/

namespace CollatzAnalysis.Suffix

open Collatz Collatz.LastSource Gelfond

/-- Convert the real logarithmic comparison into an integer one.
The parameter may depend on the length of the path. -/
theorem from_log {t b c : ℕ} (cp : 0<c) (lt : 3^b<2^t)
    (lower : 0 < Lam t b → 1/(c:ℝ) < Lam t b) :
    3^b<c*(2^t-3^b) := by
  have hi : (3:ℝ)^b < 2^t := by exact_mod_cast lt
  have pos : 0 < (3:ℝ)^b := by positivity
  have id : Real.log ((2:ℝ)^t / 3^b) = Lam t b := by
    rw [Real.log_div (by positivity) pos.ne',Real.log_pow,Real.log_pow]
    rfl
  have l := Real.log_pos ((one_lt_div pos).mpr hi)
  rw [id] at l
  have g := lower l
  rw [← id] at g
  have rhs := g.trans_le (Real.log_le_sub_one_of_pos (by positivity))
  rw [div_sub_one pos.ne',div_lt_div_iff₀ (by positivity) pos,one_mul,mul_comm _ (c:ℝ)] at rhs
  have e : ((2^t-3^b:ℕ):ℝ) = (2:ℝ)^t-3^b := by
    rw [Nat.cast_sub lt.le]
    push_cast
    rfl
  rw [← e] at rhs
  exact_mod_cast rhs

/-- A single pair of neighbors covers every positive length below
the cutoff. The strict inequality on the length matters. -/
theorem bounded : GapThrough 114208327603 100000000000 := by
  intro t b _ le _ lt
  refine from_log (by decide) lt (fun pos => ?_)
  have cert : Farey.check 10439860591 6586818670 103768467013 65470613321
      114208327604 (1/100000000000) := by decide +kernel
  have lower := Farey.lower cert pos (by omega)
  push_cast at lower ⊢
  exact lower

theorem suffix {t x h A : ℕ} (size : 2^71≤A)
    (ht : 0<t) (upper : t<114208327604)
    (hit : walk t x+1=3^h*A) (hi : x+1≤A) :
    ∃ i, i<t ∧ walk i x+1<A ∧ walk (t-i) (walk i x)+1=3^h*A ∧
      Gain (t-i) (walk i x) (3^h) :=
  extract hit (suffix_precise bounded ht (by omega) hit hi (by omega) (by omega))

/-- For any prescribed exponent, existence of a smaller positive
source is equivalent to existence of a multiplier witness. -/
theorem criterion {h A : ℕ} (size : 2^71≤A) :
    (∃ t x, 0<x ∧ 0<t ∧ t<114208327604 ∧ walk t x+1=3^h*A ∧ x+1<A) ↔
    (∃ t x, 0<x ∧ 0<t ∧ t<114208327604 ∧ walk t x+1=3^h*A ∧ Gain t x (3^h)) := by
  constructor
  · rintro ⟨t,x,hx,ht,up,hit,less⟩
    obtain ⟨i,lt,_,e,gain⟩ := suffix size ht up hit (by omega)
    exact ⟨t-i,walk i x,walk_pos hx i,by omega,by omega,e,gain⟩
  · rintro ⟨t,x,hx,ht,up,hit,gain⟩
    exact ⟨t,x,hx,ht,up,hit,small hit gain⟩

/-- Period in steps of the shortcut, with an explicit size hypothesis.
No hypothesis about least period, visits or the number of local minima. -/
theorem min_period {P x : ℕ} (size : 2^71≤x+1) (hp : 0<P)
    (cyc : walk P x=x) (minimum : ∀ i, i<P → x≤walk i x) :
    114208327604 ≤ P :=
  no_return bounded hp cyc minimum (by omega) (by omega)

/-!
## A range that grows with the size of the reference

A single row for the middle range and Marshall’s effective
estimate for the rest give an unbounded family of such comparisons.
For $u\ge341$ one may take $c=2^u$ up to $u2^{79}$ steps.
-/

set_option maxRecDepth 4000 in
theorem long_gap {u N : ℕ} (large : 341≤u) (cost : N≤u*2^79) :
    GapThrough N (2^u) := by
  intro t b ht up le lt
  by_cases low : 2*b≤t
  · have a := weak_gap (q:=b) (W:=1) ht (by omega) (by decide)
    rw [Nat.mul_one] at a
    exact a.trans_le (Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 200≤2^8)
      (Nat.pow_le_pow_right (by decide) (by omega))))
  refine from_log (by positivity) lt (fun pos => ?_)
  push_cast
  by_cases small : t<2*10^100
  · exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) large))
        (Farey.middle pos small)
  have h := effMeasure100 t b (by omega)
  change Real.exp _ < |Lam t b| at h
  rw [abs_of_pos pos] at h
  apply lt_of_le_of_lt _ h
  rw [one_div,← Real.exp_log (by positivity : (0:ℝ) < 2^u),
    Real.log_pow,← Real.exp_neg,Real.exp_le_exp]
  have m : (b:ℝ)≤u*2^79 := by exact_mod_cast le.trans (up.trans cost)
  have l : 1/(2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [m,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) u)]

theorem half_bits {u : ℕ} (large : 341≤u) : u*2^79≤2^u := by
  induction large with
  | refl => decide +kernel
  | @step n high ih =>
    rw [Nat.pow_succ 2 n,Nat.succ_mul,Nat.mul_two (2^n)]
    exact Nat.add_le_add ih (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) high))

/-- At $2u$ bits the suffix test reaches $u2^{79}$ steps. -/
theorem growing {t x h u A : ℕ} (large : 341≤u) (size : 2^(2*u)≤A)
    (ht : 0<t) (upper : t≤u*2^79) (hit : walk t x+1=3^h*A) (hi : x+1≤A) :
    HasSuffix t x (3^h) := by
  have cnt := WordGrowth.split_count t x
  refine LastSource.suffix (long_gap large (Nat.le_refl _)) ht upper hit hi ?_
  have n := half_bits large
  have one : 0<2^u := by positivity
  have a : WordGrowth.falls t x*(2^u+1) ≤ 2^u*(2*2^u) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_left_comm,← Nat.pow_add,← two_mul] at a
  exact a.trans (Nat.mul_le_mul_left _ size)

end CollatzAnalysis.Suffix
