import CollatzAnalysis.Cofactor
import CollatzAnalysis.CyclePair
import Collatz.Prefix
import Collatz.PeriodTransfer
import Collatz.MovingRow

/-!
# The time needed to repeat a height

For the inverse problem the comparison is with the bit
length of a source. A nontrivial period with every value
at least $2^k$ must exceed $10(2k+5)$. The factor ten
is convenient for counting correct dates. We use the
kernel prefix through $2^{20}$ and the proved separation
of powers in `Cofactor.distance`. Neither a conjectural
gap nor a large external verification is required.
-/

namespace CollatzAnalysis.Survival

open Collatz Multiplier FirstRows FloorRank WordGrowth LastSource

variable {x a k P n L : ℕ}

theorem lap_price (c : MinCycle x P) : 2*(x+1)<P*2^(10+P/1300) := by
  let G := 2^(10+P/1300)-1
  have f := split_count P x
  have gap := Cofactor.distance P P (oddCount P x) c.pos (le_refl _) (by omega)
    (CyclePair.positive c).1
  have g : P*3^oddCount P x<P*G*(2^P-3^oddCount P x) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left gap c.pos
  have u := (CyclePair.price c g).trans_le
    (Nat.mul_le_mul_right _ (show falls P x≤P by omega))
  rw [← Nat.mul_succ, Nat.succ_eq_add_one G, show G+1=2^(10+P/1300) from Nat.sub_add_cancel (Nat.two_pow_pos _),
    Nat.mul_comm (2*(x+1))] at u
  exact Nat.lt_of_mul_lt_mul_left u

theorem lap_scale (h : 20≤k) (b : P≤10*(2*k+5)) :
    P*2^(10+P/1300)≤2^k := by
  have half (i : ℕ) (l : 10 ≤ i) : 23*(2*i+1)≤2^i := by
    induction i, l using Nat.le_induction with
    | base => decide
    | succ i l ih =>
      rw [Nat.pow_succ]
      omega
  have hp : P≤2^(k/2) := le_trans (by omega) (half _ (by omega))
  calc
    _ ≤ 2^(k/2)*2^(10+P/1300) := Nat.mul_le_mul_right _ hp
    _ ≤ 2^k := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem long_laps : LongLaps := by
  intro x P k pos nc posP loop floor
  obtain ⟨t,least⟩ := LapPeriod.minimum x
  obtain ⟨back,_,_,_⟩ := Anchor.rotate loop t
  have big : 2^20≤walk t x := by
    by_contra! h
    exact nc (Reaches.trans ⟨t,rfl⟩ (Prefix.reaches20 _ (walk_pos pos t) h.le))
  have lap : MinCycle (walk t x) P := ⟨by omega,posP,back,fun i _ => least i⟩
  have lo : 2^(max k 20)≤walk t x := by
    rcases le_total k 20 with e|e
    · rwa [max_eq_right e]
    rw [max_eq_left e]
    exact floor t
  by_contra! h
  have u := lap_price lap
  have w := lap_scale (le_max_right k 20) (P:=P) (by omega)
  omega

/-!
## Consequences on the actual trajectory

The easiest statistic to state is the length of runs
on which the estimated starting row is correct. These
runs can occur arbitrarily far apart, with different
least rows. Existence of arbitrarily long runs is
equivalent to visiting one.
-/

theorem block_before_one (p : 0<x) (h : 1<a) (l : L≤10*rowLimit a)
    (f : ∀ t, n≤t → t<n+L → rowAt x t=a) :
    (zeroTimes x n L).length≤rowLimit a := by
  apply long_laps.block p f _ l
  intro t i j
  have := (row_at_bounds x t).2
  rw [f t i j] at this
  omega

theorem convergence_iff_runs (p : 0<x) : Reaches T x 1 ↔ ExactRuns x :=
  ⟨fun h => (reached_exact h).runs, long_laps.of_runs p⟩

theorem convergence_iff_exact (p : 0<x) : Reaches T x 1 ↔ EventuallyExact x :=
  ⟨reached_exact,fun h => long_laps.of_runs p h.runs⟩

theorem convergence_iff_flat (p : 0<x) : Reaches T x 1 ↔ ∃ n a, FlatBlock x n a :=
  ⟨flat_of_reaches p,long_laps.of_flat p⟩

theorem nonconvergence_iff_sparse (p : 0<x) : ¬Reaches T x 1 ↔ SparseExact x :=
  ⟨long_laps.sparse p,fun h r => (reached_exact r).runs.frequent h⟩

theorem inverse_collatz : CollatzConjecture ↔ ∀ x, 0<x → EventuallyExact x := by
  unfold CollatzConjecture Conjecture
  exact forall_congr' fun x => forall_congr' fun p =>
    (reaches_one_iff x).trans (convergence_iff_exact p)

theorem runs_collatz : CollatzConjecture ↔ ∀ x, 0<x → ExactRuns x := by
  unfold CollatzConjecture Conjecture
  exact forall_congr' fun x => forall_congr' fun p =>
    (reaches_one_iff x).trans (convergence_iff_runs p)

/-!
## A single window with a prescribed length

The block may start anywhere. Only its length is
fixed by the input. A bound on the starting date
would be a different assertion.
-/

theorem window_bound (p : 0<x) (nc : ∀ t, n≤t → t<n+L → walk t x≠1) :
    10*(zeroTimes x n L).length≤L+9*rowBudget (rowAt x n) :=
  long_laps.moving_bound p nc

theorem linear_window (p : 0<x) (nc : ∀ t, n≤t → t<n+L → walk t x≠1) :
    10*(zeroTimes x n L).length≤L+45*x :=
  long_laps.linear_bound p nc

theorem known_window (p : 0<x) (f : CorrectBlock x n (5*x+1)) :
    ∃ t, n≤t ∧ t<n+(5*x+1) ∧ walk t x=1 :=
  long_laps.known_window p f

theorem convergence_iff_window (p : 0<x) :
    Reaches T x 1 ↔ ∃ n, CorrectBlock x n (5*x+1) :=
  long_laps.one_window p

theorem window_collatz : CollatzConjecture ↔ ∀ x, 0<x → ∃ n, CorrectBlock x n (5*x+1) := by
  unfold CollatzConjecture Conjecture
  exact forall_congr' fun x => forall_congr' fun p =>
    (reaches_one_iff x).trans (convergence_iff_window p)

end CollatzAnalysis.Survival
