import Collatz.PeakPosition
import Collatz.LastSource

/-!
# Can a parity word tell us which value is larger?

From 386 it takes 27 steps and 17 rises to reach 395.
The multiplier $3^{17}/2^{27}$ predicts a decrease. This is a
paradoxical sequence in the sense of Rozier and Terracol. We
want to know when a mistake of this kind is impossible. This
question also arises if we use the time of greatest multiplier
to predict the peak.

Use a floor $N$ for the **outputs of falls** in the portion
we study (`BandRecord.Floor`). There is no restriction on
the start or on the outputs of rises. These are exactly the
data one gets on a winning path to a new record for $M$.

## How far below the target can the multiplier lie?

Write $h$ for the number of rises in $t$ steps, $e$ for the
falls and $y=T^t x$. Put $A=2(N+1)$. Every halving costs
a factor of two on the original state. On the state plus one
its factor is a little larger. The floor bound gives
$$
       (A-e)2^t(y+1)\le A3^h(x+1).
$$
Suppose $y+1\ge W(x+1)$ for a positive integer $W$. Setting
$B=2^tW$ and $Q=3^h$ gives $A(B-Q)\le eB$.
Therefore a power gap $Q<c(B-Q)$ forces $A<e(c+1)$.

A cycle is one way to meet the target $W=1$. The argument
also works on a segment that ends higher than it began.
-/

namespace Collatz.WordComparison

open WordGrowth BandRecord LastSource

theorem ratio {N t W x : Nat} (high : Floor N t x)
    (hit : W*(x+1) ≤ walk t x+1) :
    (2*(N+1)-falls t x)*(2^t*W) ≤ 2*(N+1)*3^oddCount t x := by
  have a := allowance high (Nat.le_refl _)
  have h : t-falls t x = oddCount t x := by have := split_count t x; omega
  rw [h] at a
  have b := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hit)) a
  rw [← Nat.mul_assoc (2^t),← Nat.mul_assoc,← Nat.mul_assoc (2*(N+1))] at b
  exact Nat.le_of_mul_le_mul_right b (Nat.succ_pos _)

theorem gap_cost {A e B Q : Nat} (eq : (A-e)*B ≤ A*Q) :
    A*(B-Q) ≤ e*B := by
  rw [Nat.mul_sub]
  rw [Nat.sub_mul] at eq
  omega

theorem price {A e B Q D t : Nat} (pos : 0 < A)
    (eq : (A-e)*B ≤ A*Q) (gap : t*Q < D*(B-Q)) : A*t < e*(D+t) := by
  have g := gap_cost eq
  have u : 0 < B-Q := Nat.pos_of_ne_zero fun z => by rw [z,Nat.mul_zero] at gap; omega
  have v : 0 < e := Nat.pos_of_ne_zero fun z => by
    have r := Nat.mul_pos pos u
    rw [z,Nat.zero_mul] at g
    omega
  have step : t*B < (D+t)*(B-Q) := by rw [Nat.add_mul,Nat.mul_sub t]; omega
  have l := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left t g)
    (by rw [Nat.mul_left_comm t e]; exact Nat.mul_lt_mul_of_pos_left step v :
      t*(e*B) < e*((D+t)*(B-Q)))
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm t A] at l
  exact Nat.lt_of_mul_lt_mul_right l

theorem miss {N t W x c : Nat} (high : Floor N t x)
    (gap : 3^oddCount t x < c*(2^t*W-3^oddCount t x))
    (budget : falls t x*(c+1) ≤ 2*(N+1)) :
    walk t x+1 < W*(x+1) := by
  apply Nat.lt_of_not_ge
  intro hit
  have bad := price (t:=1) (D:=c) (by omega) (ratio high hit) (by rw [Nat.one_mul]; exact gap)
  rw [Nat.mul_one] at bad
  omega

/-!
## Comparing with many targets at once

The gap certificate (`LastSource.GapThrough`) bounds how
closely $3^b$ can approach $2^s$ from below for $s\le L$.
It also works with an extra $3^g$ on the right. To test
$W=2^a3^g$ we need just $t+a\le L$.

The comparison is exact on **shifted** values $x+1,y+1$.
For $a=g=0$ this also orders $x,y$ themselves. For positive
$a$ or $g$ the shift matters.
-/

/-- A range of exact decisions for growth of a positive number plus one. -/
def Accurate (N L : Nat) : Prop :=
  ∀ {t a g x : Nat}, 0 < t → t+a ≤ L → Floor N t x →
    (walk t x + 1 < 2^a*3^g*(x+1) ∧ 3^oddCount t x < 2^(t+a)*3^g) ∨
    (2^a*3^g*(x+1) < walk t x + 1 ∧ 2^(t+a)*3^g < 3^oddCount t x)

theorem bigger {t x W : Nat} (gt : 2^t*W < 3^oddCount t x) :
    W*(x+1) < walk t x+1 := by
  have a := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right gt (Nat.succ_pos x))
    (Nat.le_trans (Nat.le_add_right _ _) (shifted_lower t x))
  rw [Nat.mul_assoc] at a
  exact Nat.lt_of_mul_lt_mul_left a

theorem accurate {N L c : Nat} (gap : GapThrough L c)
    (coarse : L*201 ≤ 2*(N+1)) (fine : 3*L*(c+1) ≤ 16*(N+1)) :
    Accurate N L := by
  intro t a g x ht time high
  have cnt := split_count t x
  have p : 0 < 3^g := Nat.pow_pos (by decide)
  have rule : 2^t*(2^a*3^g)=2^(t+a)*3^g := by rw [Nat.pow_add,Nat.mul_assoc]
  rcases Nat.lt_or_ge (2^(t+a)*3^g) (3^oddCount t x) with gt|le
  · exact Or.inr ⟨bigger (by rw [rule]; exact gt),gt⟩
  have q := scaled_gap gap (by omega) time (by omega) g le
  have lt : 3^oddCount t x < 2^(t+a)*3^g := by
    apply Nat.lt_of_not_ge
    intro ne
    rw [Nat.sub_eq_zero_of_le ne,Nat.mul_zero] at q
    omega
  refine Or.inl ⟨?_,lt⟩
  by_cases low : 8*oddCount t x ≤ 5*t
  · exact miss (c:=200) high (weak_gap ht low (Nat.mul_pos (Nat.two_pow_pos _) p)) (by omega)
  have h := Nat.mul_le_mul_right (c+1) (show 8*falls t x ≤ 3*L by omega)
  rw [Nat.mul_assoc] at h
  exact miss (c:=c) high (by rw [rule]; exact q) (by omega)

theorem Accurate.higher_floor {N L M K : Nat} (ok : Accurate N L)
    (up : N ≤ M) (sub : K ≤ L) : Accurate M K :=
  fun p le high => ok p (Nat.le_trans le sub)
    (fun i lt e => Nat.le_trans up (high i lt e))

theorem Accurate.comparison {N L x t : Nat} (ok : Accurate N L) (ht : 0 < t)
    (time : t ≤ L) (high : Floor N t x) :
    (walk t x < x ∧ 3^oddCount t x < 2^t) ∨ (x < walk t x ∧ 2^t < 3^oddCount t x) := by
  have o := ok (a:=0) (g:=0) ht time high
  simp only [Nat.add_zero,Nat.pow_zero,Nat.one_mul,Nat.mul_one] at o
  omega

/-!
## The order of all the states

A floor passes to every subsegment. The ratio of the two
prefix multipliers is the multiplier of that subsegment.
Consequently **any pair** of states at most $L$ steps apart
has exactly the same strict order as its two multipliers.
Ties at distinct times are excluded in this range.
-/

theorem subfloor {N i r n x : Nat} (high : Floor N n x) (le : i+r ≤ n) :
    Floor N r (walk i x) := by
  intro j lt even
  rw [show walk j (walk i x)=walk (i+j) x from (orbit_add _ _ _ _).symm] at even
  rw [show walk (j+1) (walk i x)=walk (i+j+1) x from (orbit_add _ _ _ _).symm]
  exact high (i+j) (by omega) even

theorem Accurate.pair {N L n x i j : Nat} (ok : Accurate N L)
    (high : Floor N n x) (lt : i < j) (top : j ≤ n) (time : j-i ≤ L) :
    (walk j x < walk i x ∧ WordShape.weight x n j < WordShape.weight x n i) ∨
    (walk i x < walk j x ∧ WordShape.weight x n i < WordShape.weight x n j) := by
  have c := ok.comparison (by omega) time (subfloor (i:=i) high (by omega))
  rw [show walk (j-i) (walk i x)=walk (i+(j-i)) x from (orbit_add _ _ _ _).symm,
      Nat.add_sub_of_le (Nat.le_of_lt lt)] at c
  rw [WordShape.weight_gt_iff (Nat.le_of_lt lt) top,WordShape.weight_lt_iff (Nat.le_of_lt lt) top]
  exact c

theorem Accurate.strict {N L n x : Nat} (ok : Accurate N L) (time : n ≤ L)
    (high : Floor N n x) : Simple (n+1) x := by
  intro i j lt le
  rcases ok.pair high lt (by omega) (by omega) with o|o <;> omega

theorem Accurate.near {N L n x : Nat} (ok : Accurate N L) (pos : 0 < x)
    (high : Floor N n x)
    (time : WordShape.peakTime x n - WordShape.coefficientTime x n ≤ L) :
    WordShape.coefficientTime x n = WordShape.peakTime x n := by
  have b := (WordShape.bracket pos n).1
  apply Nat.le_antisymm b
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨le,_,early⟩ := WordShape.peak_spec x n
  have w := WordShape.weight_max (x:=x) le
  have p := early _ lt
  unfold WordShape.height at p
  rcases ok.pair high lt le time with o|o <;> omega

theorem Accurate.peak {N L n x : Nat} (ok : Accurate N L) (pos : 0 < x)
    (time : n ≤ L) (high : Floor N n x) :
    WordShape.coefficientTime x n = WordShape.peakTime x n :=
  ok.near pos high (Nat.le_trans (Nat.sub_le _ _)
    (Nat.le_trans (WordShape.peak_spec x n).1 time))

end Collatz.WordComparison
