import Collatz.TwoPowers

/-!
# Scan the neighboring starts

At height $y=T^n(x)$ with $h$ rises, which cells
need checking? Given a visitor from row $v$, time
$s$, rise count $a$ and height $z$, compare powers
only if $z=y$ and $a\le h$. At that cell we rule out
a lower multiplier from $v\le x$ or a higher one
from $v>x$ (`Multiplier.visitorPair`).

For each $0\le j<e$, test starts $x-j$ and $x+j$
through times $0\le s<2n$. Natural subtraction
stops at zero. This can visit zero or $x$ several
times. Repetition is harmless. We carry the current
height and rise count forward so that a whole visitor
path costs at most $2n$ updates (`Multiplier.scanTimes`).
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {x n v s h a M e k N i j y z b : Nat}

def visitorPair (x n h y v s a z : Nat) : Prop :=
  z=y → a≤h →
    (v≤x → 3^h*2^s≤3^a*2^n) ∧
    (x<v → 3^a*2^n≤3^h*2^s)

instance (x n h y v s a z : Nat) : Decidable (visitorPair x n h y v s a z) := by
  unfold visitorPair
  infer_instance

def scanTimes (x n h y v : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | f+1, s, a, z =>
      decide (visitorPair x n h y v s a z) &&
      scanTimes x n h y v f (s+1) (a+z%2) (T z)

theorem times_ok (r : scanTimes x n h y v b i (oddCount i v) (walk i v)=true)
    (l : i≤s) (g : s<i+b) : visitorPair x n h y v s (oddCount s v) (walk s v) := by
  induction b generalizing i with
  | zero => omega
  | succ b ih =>
    simp only [scanTimes,Bool.and_eq_true,decide_eq_true_eq] at r
    rcases Nat.eq_or_lt_of_le l with t|t
    · rw [← t];exact r.1
    apply ih (i:=i+1) _ t (by omega)
    rw [InverseTime.last_count,show walk (i+1) v=T (walk i v) from orbit_succ ..]
    exact r.2

def scanNear (x n h y : Nat) : Nat → Bool
  | 0 => true
  | j+1 =>
    scanTimes x n h y (x-j) (2*n) 0 0 (x-j) &&
    scanTimes x n h y (x+j) (2*n) 0 0 (x+j) &&
    scanNear x n h y j

theorem near_ok (r : scanNear x n h y e=true) (u : x<v+e) (g : v<x+e) :
    scanTimes x n h y v (2*n) 0 0 v=true := by
  induction e with
  | zero => omega
  | succ e ih =>
    simp only [scanNear,Bool.and_eq_true] at r
    by_cases t : v=x-e
    · rw [t];exact r.1.1
    by_cases z : v=x+e
    · rw [z];exact r.1.2
    exact ih r.2 (by omega) (by omega)

theorem local_ok (r : scanNear x n (oddCount n x) (walk n x) (falls n x)=true) :
    NearCheck x n := by
  intro v s u g t a z
  exact times_ok (i:=0) (near_ok r u g) (Nat.zero_le _) (by omega) z a

/-!
# One forward pass until the row returns

Start one step along the row, continuing until the
current value is at or below $x$. All four tests
then fail at that time and forever after. Before
that return, `Multiplier.scanRow` checks the nearby
starts only if $x<Me$. Running out of time without
seeing a return makes the check fail.

**Example.** For $x=27$ and $M=1024$ the initial
rises require no comparisons. At time three we reach
31 after two rises and one fall. The necessary
distance is strictly less than one. Thus at this
endpoint we need only test the row of 27 itself,
at times zero through five.
-/

def scanRow (M x : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | b+1, n, h, y =>
    if y≤x then true
    else (decide (M*(n-h)≤x) || scanNear x n h y (n-h)) &&
      scanRow M x b (n+1) (h+y%2) (T y)

theorem row_ok (r : scanRow M x b i (oddCount i x) (walk i x)=true) :
    ∃ t, i≤t ∧ t<i+b ∧ walk t x≤x ∧ ∀ j, i≤j → j<t → ClearAt M x j := by
  induction b generalizing i with
  | zero => simp [scanRow] at r
  | succ b ih =>
    rw [scanRow] at r
    split at r
    next g => exact ⟨i,Nat.le_refl _,by omega,g,by intro;omega⟩
    next g =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at r
      have k : scanRow M x b (i+1) (oddCount (i+1) x) (walk (i+1) x)=true := by
        rw [InverseTime.last_count,show walk (i+1) x=T (walk i x) from orbit_succ ..]
        exact r.2
      obtain ⟨t,u,j,l,q⟩ := ih k
      refine ⟨t,by omega,by omega,l,?_⟩
      intro v p f
      rcases Nat.eq_or_lt_of_le p with rfl|h
      · exact Or.inr (Or.imp_right local_ok r.1)
      exact q v h f

def checkRow (M b x : Nat) := scanRow M x b 1 (x%2) (T x)

theorem checked_row (p : 0<x) (c : CoversGaps N M) (g : LastSource.GapThrough N M)
    (m : 2≤M) (u : b≤N) (r : checkRow M b x=true) (n : Nat) : AgreeTests x n := by
  have a : scanRow M x b 1 (oddCount 1 x) (walk 1 x)=true := by
    simpa only [checkRow, oddCount,Nat.add_zero,walk,orbit] using r
  obtain ⟨t,i,j,k,l⟩ := row_ok a
  rcases Nat.le_total t n with d|d
  · exact closed_after p i k d
  by_cases h : n=t
  · exact closed_after p i k (by omega)
  apply tests_at p c g m (by omega)
  intro v f
  by_cases z : v=0
  · exact Or.inl (by rw [z];exact Nat.le_refl _)
  exact l _ (by omega) (by omega)

/-!
# From a finite table to all rows

Suppose we cover both power gaps through exponent $N$
with $M\ge2$, and certify the first $MN$ starting
rows using at most $N$ steps each. These rows are
settled for every time. At any larger start $x\ge MN$
we have $x\ge Me$ as soon as $e\le N$.

Consequently `Multiplier.full_table` gives agreement
in **any one** of three ranges:
$$
             x<MN,\quad n\le N,\quad 3e+1\le N.
$$
Either of the last two inequalities covers the
required power gaps at every prefix. For $M=N=1024$
the finite table has $2^{20}$ rows, and we will
allow just 256 steps per row.
-/

theorem full_table (p : 0<x) (c : CoversGaps N M) (g : LastSource.GapThrough N M)
    (m : 2≤M) (u : b≤N)
    (r : ∀ x : Fin (M*N), checkRow M b x.val=true)
    (l : x<M*N ∨ n≤N ∨ 3*falls n x+1≤N) : AgreeTests x n := by
  by_cases low : x<M*N
  · exact checked_row p c g m u (r ⟨x,low⟩) n
  apply tests_at p c g m (by omega)
  intro i f
  have a := Spacing.monotone f x
  have w := split_count n x
  exact Or.inr (Or.inl (Nat.le_trans (Nat.mul_le_mul_left _ (by omega : falls i x≤N))
    (Nat.le_of_not_gt low)))

theorem three_tests (p : 0<x)
    (r : ∀ x : Fin (2^20), checkRow 1024 256 x.val=true)
    (l : x<2^20 ∨ n≤1024 ∨ falls n x≤341) : AgreeTests x n :=
  full_table p gap_pair.1 gap_pair.2 (by decide) (by decide : 256≤1024) r (by omega)

end Collatz.Multiplier
