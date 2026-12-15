import Collatz.ExactWindow

/-!
# A threshold we can actually compute

Suppose $3^h<2^i$. For such a pair the earlier
inequality with $A=2(F+1)$ is impossible exactly when
$$
           F\ge\left\lfloor
           \frac{(i-h)2^i}{2(2^i-3^h)}
           \right\rfloor.
$$
Take the maximum of these integers over $1\le i\le t$
and $0\le h\le i$ with $3^h<2^i$
(`DropScan.correctionLimit`). This gives a valid
threshold at **every** time (`DropScan.computable_count`).
It depends only on $t$, and computing it takes
polynomial time in $t$.

For example the maximum is 1,052 both at 65 and
at 122 steps (`DropScan.limit_examples`). It does
not follow that there are 1,052 mistakes. In fact the
short proof tells us there are none. We can bound the
size of the correction interval for arbitrarily large
$t$ using the [separation of powers](results.html#r-period-log)
and `DropScan.limit_gap`.
-/

namespace Collatz.DropScan

open WordGrowth WordComparison BandRecord LastSource

variable {i h t F c n x a b : Nat}

def costAt (i h : Nat) :=
  if 3^h<2^i then (i-h)*2^i/(2*(2^i-3^h)) else 0

def rowCost (i : Nat) : Nat → Nat
  | 0 => costAt i 0
  | j+1 => max (rowCost i j) (costAt i (j+1))

def correctionLimit : Nat → Nat
  | 0 => 0
  | j+1 => max (correctionLimit j) (rowCost (j+1) (j+1))

theorem row_le (i h F : Nat) :
    rowCost i h≤F ↔ ∀ j≤h, costAt i j≤F := by
  induction h with
  | zero => simp [rowCost]
  | succ h ih =>
    rw [rowCost,Nat.max_le,ih]
    constructor
    · rintro ⟨a,b⟩ j u
      rcases Nat.lt_or_eq_of_le u with p|rfl
      · exact a j (by omega)
      exact b
    exact fun g => ⟨fun j p => g j (by omega),g _ (by omega)⟩

theorem limit_le (t F : Nat) :
    correctionLimit t≤F ↔ ∀ i≤t, 0<i → ∀ h≤i, costAt i h≤F := by
  induction t with
  | zero => simp [correctionLimit]
  | succ t ih =>
    rw [correctionLimit,Nat.max_le,ih,row_le]
    constructor
    · rintro ⟨a,b⟩ i u p
      rcases Nat.lt_or_eq_of_le u with l|rfl
      · exact a i (by omega) p
      exact b
    exact fun g => ⟨fun i l => g i (by omega),g _ (by omega) (by omega)⟩

theorem forbids (b : 3^h<2^i) :
    costAt i h≤F ↔ ¬paidLine F i h := by
  rw [costAt,ite_eq_left b,← Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul (show 0<2*(2^i-3^h) by omega),
    ← Nat.mul_assoc,Nat.mul_comm F.succ 2,Nat.mul_sub]
  unfold paidLine
  rw [Nat.sub_mul (2*(F+1)) (i-h),Nat.succ_eq_add_one]
  omega

theorem limit_cover (t : Nat) : Covers aboveLine (correctionLimit t) t := by
  refine ⟨?_,fun _ _ _ _ => above_half⟩
  intro x w l i m p
  have h := pays w l m
  have k := (limit_le t _).mp (Nat.le_refl _) i m p (oddCount i x)
    (by have := split_count i x;omega)
  apply Nat.lt_of_le_of_ne _ (unequal p _)
  exact Nat.le_of_not_gt fun r => (forbids r).mp k h

theorem limit_gap (g : GapThrough t c) (s : t*(c+1)≤2*(F+1)) :
    correctionLimit t≤F := by
  rw [limit_le]
  intro i u p h l
  by_cases e : 3^h<2^i
  · rw [forbids e]
    intro bad
    have j := price (t:=1) (D:=c) (by omega) bad (by rw [Nat.one_mul];exact g _ _ p u l e)
    have k := Nat.mul_le_mul_right (c+1) (show i-h≤t by omega)
    rw [Nat.mul_one] at j
    omega
  simp [costAt,e]

theorem computable_count (m : 2≤a+b) (s : n≤2^(a+b)) :
    (lateRows n (a+b)).length = ranked aboveLine a b n +
      directCorrection (min (correctionLimit (a+b)) n) (a+b) :=
  exact_count (limit_cover _) m s

theorem limit_examples : correctionLimit 65=1052 ∧ correctionLimit 122=1052 := by
  decide +kernel

end Collatz.DropScan
