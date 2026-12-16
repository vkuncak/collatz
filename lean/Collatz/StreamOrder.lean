import Collatz.StreamExchange

/-!
# Do the signs predict the order of the actual heights?

Yes, on the stated blocks. Suppose $X\ge 2^k$ and
$i<j\le k$. At time $i$ we have $2^i T^i(X)\ge X$, since
no step reduces a number by a factor greater than two. So
$T^i(X)\ge2^{j-i}$. The
[endpoint comparison](Chapter70.html) applies again, now
on the segment from $i$ to $j$. The later value is higher
if and only if the segment has multiplier greater than one.
Otherwise it is strictly lower.

This proves more than detecting drops from the initial point.
It determines **the entire order**. The integer counter of
[Chapter 76](Chapter76.html) determines the same order if
an earlier time wins each tie in the score. The heights
themselves never tie.

As before, the core proof takes `PowerGap.Separation` as a
hypothesis and the Mathlib version supplies the proof.
-/

namespace Collatz.OrderWalk

open ResidueProduct DropScan WordComparison

def Follows (x : Nat) (w : Word) := ∀ i, i≤w.length → oddCount i x=ones (w.take i)

def start (N : Nat) (w : Word) := address w+2^w.length*N

variable {x k i t N p q : Nat} {u v w : Word}

theorem follows (N : Nat) (w : Word) : Follows (start N w) w := by
  intro i l
  rw [start,Coverage.lift l,prefix_address w l]

theorem large (b : 0<N) (w : Word) : 2^w.length≤start N w :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ b) (Nat.le_add_left _ _)

theorem enough (big : 2^k≤x) (l : i+t≤k) : 2^t≤walk i x := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) l) (Nat.le_trans big
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3)))
      (TwoSided.backward i x)))

theorem order (sep : PowerGap.Separation) (big : 2^k≤x) (l : i+t≤k) (pos : 0<t) :
    (walk i x<walk (i+t) x ↔ 2^t<3^oddCount t (walk i x)) ∧
    (walk (i+t) x<walk i x ↔ 3^oddCount t (walk i x)<2^t) := by
  have b := enough big l
  rw [show walk (i+t) x=walk t (walk i x) from orbit_add ..]
  have down := Bands.descent sep b
  have odd := WordGrowth.odd_three_pow (oddCount t (walk i x))
  have even : 2^t%2=0 := by cases t with
    | zero => omega
    | succ t => rw [Nat.pow_succ];omega
  refine ⟨⟨fun _ => by omega,fun up => ?_⟩,down⟩
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right up (Nat.lt_of_lt_of_le (Nat.two_pow_pos t) b))
    (TwoSided.backward t (walk i x)))

theorem no_equal (sep : PowerGap.Separation) (big : 2^k≤x) (l : i+t≤k) (pos : 0<t) :
    walk i x≠walk (i+t) x := by
  have cmp := order sep big l pos
  have odd := WordGrowth.odd_three_pow (oddCount t (walk i x))
  have even : 2^t%2=0 := by cases t with
    | zero => omega
    | succ t => rw [Nat.pow_succ];omega
  omega

theorem by_score (sep : PowerGap.Separation) (big : 2^k≤x) (l : i+t≤k) (pos : 0<t)
    (price : Separates p q k) :
    walk i x<walk (i+t) x ↔ score p q x i<score p q x (i+t) := by
  rw [(order sep big l pos).1,price _ _ pos (by omega),score_add]
  have e : score p q (walk i x) t =
      (p*oddCount t (walk i x):Nat) - ((q*t:Nat):Int) := by
    unfold score; rw [Int.natCast_mul,Int.natCast_mul]
  rw [e];omega

theorem segment (all : Follows x (u++v++w)) :
    oddCount v.length (walk u.length x)=ones v := by
  have a := all u.length (by simp)
  have b := all (u.length+v.length) (by simp)
  rw [List.append_assoc,List.take_left] at a
  rw [oddCount_add,a,← List.length_append,List.take_left,ones_append] at b
  omega

theorem sign (sep : PowerGap.Separation) (big : 2^(u++v++w).length≤x)
    (all : Follows x (u++v++w)) (pos : 0<v.length) :
    (walk u.length x<walk (u.length+v.length) x ↔ up v=true) ∧
    (walk (u.length+v.length) x<walk u.length x ↔ up v=false) := by
  have q := order sep big (i:=u.length) (by simp) pos
  rw [segment all] at q
  have ne := no_tie (List.ne_nil_of_length_pos pos)
  simp only [up,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

end Collatz.OrderWalk
