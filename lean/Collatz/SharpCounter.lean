import Collatz.ShortRange
import Collatz.ExtendCounts

/-!
# The exact point of failure

A two-increment rule adds $a$ on a rise and subtracts
$b$ on a fall. It tests for a nonpositive score
from time one on (`DropScan.RightSigns`).
Try words consisting of $h$ rises followed only by
falls through date $t$. Checking the final point of
the descending part also controls the earlier points.

| $h$ | $t$ | Score | Actual outcome for sufficiently large starts |
|---:|---:|---:|---|
| 31,867 | 50,508 | 1 | Still waiting |
| 47,468 | 75,235 | 0 | First drop |
| 79,335 | 125,743 | 1 | First drop |

The first row forces $31867a>18641b$.
The second forces $47468a\le27767b$ and shows
that the equality test matters. Together they
give $a\ge27767$ and $b\ge47468$ for natural
increments (`DropScan.minimal`). The third row
defeats the proposed rule on arbitrarily large
integers. It does not refute the coefficient
test. The failure is in the rational approximation.
-/

namespace Collatz.DropScan

open WordGrowth WordComparison BandRecord

variable {h t x a b L i : Nat}

def FirstAt (t x : Nat) := (∀ i<t, x≤walk i x) ∧ walk t x<x

def RightSigns (a b L : Nat) := ∀ x, 2≤x → ∀ i, 0<i → i≤L →
    (∀ j<i, x≤walk j x) → (x≤walk i x ↔ b*i < (a+b)*oddCount i x)

theorem high_climb (e : ∀ i≤t, oddCount i x=min i h)
    (u : i≤t) (l : i≤125743) (w : 47468*i≤75235*h) :
    ∀ j<i, x≤walk j x := by
  intro j z
  rcases Nat.eq_zero_or_pos j with rfl|p
  · exact Nat.le_refl _
  have f : 2^j<3^oddCount j x := by
    rw [local_counter _ _ p (by omega),e j (by omega)]
    omega
  exact Nat.le_of_not_gt fun g => Nat.not_lt_of_ge (Nat.le_of_lt f) (drops g)

theorem climb_then_drop (u : h≤t) (l : t≤125743)
    (w : 47468*t≤75235*h) (c : 3^h<2^t) (B : Nat) :
    ∃ x, B≤x ∧ 2≤x ∧ FirstAt t x ∧ ∀ i≤t, oddCount i x=min i h := by
  obtain ⟨x,size,e⟩ := high_word t h (max B (3^t+1))
  have z := Nat.pow_pos (n:=t) (by decide : 0<3)
  refine ⟨x,by omega,by omega,⟨?_,large_drop (by omega) ?_⟩,e⟩
  · exact high_climb e (Nat.le_refl _) l w
  rwa [e _ (Nat.le_refl _),Nat.min_eq_right u]

set_option exponentiation.threshold 80000

theorem zero_matters (B : Nat) :
    ∃ x, B≤x ∧ 2≤x ∧ FirstAt 75235 x ∧ WordComparison.score 75235 47468 x 75235=0 := by
  obtain ⟨x,e,p,z,u⟩ := climb_then_drop (by decide : 47468≤75235) (by decide)
    (by decide) (by decide +kernel) B
  refine ⟨x,e,p,z,?_⟩
  unfold WordComparison.score
  rw [u _ (Nat.le_refl _)]
  decide

theorem one_too_late (B : Nat) :
    ∃ x, B≤x ∧ 2≤x ∧ FirstAt 125743 x ∧ WordComparison.score 75235 47468 x 125743=1 ∧
      ∀ i, 0<i → i≤125743 → 0<WordComparison.score 75235 47468 x i := by
  obtain ⟨x,e,p,z,u⟩ := climb_then_drop (by decide : 79335≤125743) (by decide)
    (by decide) (by decide +kernel) B
  refine ⟨x,e,p,z,?_,?_⟩
  · unfold WordComparison.score
    rw [u _ (Nat.le_refl _)]
    decide
  intro i v l
  unfold WordComparison.score
  rw [u _ l]
  omega

theorem minimal (w : RightSigns a b 75235) : 27767≤a ∧ 47468≤b := by
  obtain ⟨x,_,p,⟨g,l⟩,u⟩ := climb_then_drop (by decide : 47468≤75235) (by decide)
    (by decide) (by decide +kernel) 0
  have v := (not_congr (w x p 75235 (by decide) (by decide) g)).mp (Nat.not_le_of_gt l)
  rw [u _ (Nat.le_refl _),show min 75235 47468=47468 by decide] at v
  obtain ⟨y,m,e⟩ := high_word 50508 31867 2
  have d := high_climb e (Nat.le_refl _) (by decide) (by decide)
  have yhigh : y≤walk 50508 y := by
    apply Nat.le_of_not_gt
    intro h
    have f := drops h
    rw [e _ (Nat.le_refl _)] at f
    revert f
    decide +kernel
  have z := (w y m 50508 (by decide) (by decide) d).mp yhigh
  rw [e _ (Nat.le_refl _),show min 50508 31867=31867 by decide] at z
  omega

theorem right_signs (g : ∀ x, 2≤x → ∀ t≤L, Timely x t) (l : L≤125742) :
    RightSigns 27767 47468 L := by
  intro x h i p m before
  rw [show 27767+47468=75235 by decide,← local_counter _ _ p (by omega)]
  constructor
  · intro u
    apply Nat.lt_of_le_of_ne _ (unequal p _)
    apply g x h i m
    intro j k
    rcases Nat.lt_or_eq_of_le k with z|rfl
    · exact before _ z
    exact u
  exact fun e => Nat.le_of_not_gt fun d => Nat.not_lt_of_ge (Nat.le_of_lt e) (drops d)

theorem sharp_limit (w : RightSigns 27767 47468 L) : L≤125742 := by
  obtain ⟨x,_,p,⟨g,l⟩,v,_⟩ := one_too_late 0
  apply Nat.le_of_not_gt
  intro h
  apply Nat.not_le_of_gt l
  apply (w x p 125743 (by decide) h g).mpr
  unfold WordComparison.score at v
  omega

end Collatz.DropScan
