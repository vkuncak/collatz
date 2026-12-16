import Collatz.StreamDecision
import Collatz.IntegerScore

/-!
# A small signed counter for all deadlines

So far we used powers of two and three to compare the
multiplier with one. For a circuit we can replace these
comparisons with a single signed counter. The
[integer score](results.html#r-integer-score)
from the earlier search uses two increments. Here we show
how to choose small increments for **any** specified horizon.

Consider all fractions $q/p$ with $1\le p\le L$ and
$3^q<2^p$. There are finitely many since $q<p$. Choose the
largest. For $0<t\le L$, a contraction with $h$ rises
forces $h/t\le q/p$ by maximality. In the other direction
$2^t\le3^h$ implies $qt<ph$ by raising the inequalities
to powers. Thus starting at zero we add $p-q$ per rise and
subtract $q$ per fall, rejecting on the first nonpositive
score after a step.

We can choose $p$ as small as possible among ties. In fact
**no** pair of integer increments of this form, with the same
strict test and a smaller $p$, can give the right answer for
every endpoint comparison. The candidate $q'/p'$ itself
would be rejected by its own test, putting it among the
fractions we maximized. It must match the maximum to reject
the true maximizing pair.
-/

namespace Collatz.Survival

open WordComparison

structure Optimum (L p q : Nat) : Prop where
  pos : 0<p
  time : p≤L
  low : 3^q<2^p
  largest : ∀ i h, i≤L → 3^h<2^i → p*h≤q*i
  first : ∀ i h, i≤L → 3^h<2^i → p*h=q*i → p≤i

variable {L p q : Nat}

theorem smaller {t h : Nat} (lt : 3^h<2^t) : h<t :=
  (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide) _) lt)

theorem by_powers (lt : 3^q<2^p) {t h : Nat} (pos : 0<t) (up : 2^t≤3^h) :
    q*t<p*h := by
  have a := Nat.pow_lt_pow_left lt (Nat.ne_zero_of_lt pos)
  have b := Nat.pow_le_pow_left up p
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm t,Nat.mul_comm h] at b
  rw [← Nat.pow_mul,← Nat.pow_mul] at a
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp (Nat.lt_of_lt_of_le a b)

theorem Optimum.sign (best : Optimum L p q) {t h : Nat} (pos : 0<t) (l : t≤L) :
    Good t h ↔ q*t<p*h := by
  exact ⟨by_powers best.low pos,fun up => Nat.le_of_not_gt
    (fun low => Nat.not_lt_of_ge (best.largest _ _ l low) up)⟩

theorem Optimum.separates (best : Optimum L p q) : Separates p q L := by
  intro t h pos l
  rw [← best.sign pos l,Good]
  have odd := WordGrowth.odd_three_pow h
  have even : 2^t%2=0 := by
    cases t with
    | zero => omega
    | succ t => rw [Nat.pow_succ];omega
  omega

theorem Optimum.least (best : Optimum L p q) {a b : Nat} (z : 0<a)
    (sep : Separates a b L) : p≤a := by
  by_cases done : p≤a
  · exact done
  have le : a≤L := Nat.le_trans (by omega) best.time
  have low : 3^b<2^a := by
    apply Nat.lt_of_not_ge
    intro hi
    have odd := WordGrowth.odd_three_pow b
    have even : 2^a%2=0 := by
      cases a with
      | zero => omega
      | succ a => rw [Nat.pow_succ];omega
    have impossible := (sep a b z le).mp (by omega)
    rw [Nat.mul_comm] at impossible
    omega
  have a1 := best.largest _ _ le low
  have a2 : a*q≤b*p := Nat.le_of_not_gt (fun hit =>
    Nat.not_lt_of_ge (Nat.le_of_lt best.low) ((sep _ _ best.pos best.time).mpr hit))
  rw [Nat.mul_comm a q,Nat.mul_comm b p] at a2
  exact best.first _ _ le low (Nat.le_antisymm a1 a2)

end Collatz.Survival
