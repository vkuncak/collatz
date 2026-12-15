import Collatz.PieceSum
import Collatz.DropDates

/-!
# Restrictions at intermediate times

To count a drop for the **first** time at $t$, merely
counting odd inputs at time $t$ is insufficient. We need
to know the count $h_i$ after every earlier step $i$.

Fix any rule $P(i,h_i)$. Given the starting time and
the count at the start of a piece, check $P$ within it
(`DropScan.passes`). At fixed boundary lengths and counts,
this can be done separately for each of the four pieces.
The pieces and the modular sum then decide the entire
test (`DropScan.four_test`).

For a first drop at time $t$ we ask for
$$
  3^{h_i}>2^i\quad(1\le i<t),\qquad 3^{h_t}<2^t.
$$
This is exact for $x\ge 2$ and $1\le t\le447$
(`DropScan.end_iff`) by the
[kernel proof in Chapter 48](Chapter48.html).
We keep the longer range that needs a compiled check
out of this argument.
-/

namespace Collatz.DropScan

open WordGrowth ResidueProduct Coordinated BandRecord

variable {a h i j t x k y b : Nat} {u v w z : Word} {P : Nat → Nat → Prop}

def passes (P : Nat → Nat → Prop) (a h : Nat) (w : Word) :=
  ∀ i≤w.length, 0<i → P (a+i) (h+ones (w.take i))

theorem pass_pair (P : Nat → Nat → Prop) (a h : Nat) (u v : Word) :
    passes P a h (u++v) ↔
      passes P a h u ∧ passes P (a+u.length) (h+ones u) v := by
  have e (j : Nat) : (u++v).take (u.length+j)=u++v.take j := by
    rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  constructor
  · intro r
    constructor
    · intro i l p
      have k := r i (by rw [List.length_append];omega) p
      rwa [List.take_append_of_le_length l] at k
    intro i l p
    have k := r (u.length+i) (by rw [List.length_append];omega) (by omega)
    rwa [e,ones_append,← Nat.add_assoc,← Nat.add_assoc] at k
  rintro ⟨f,g⟩ i l p
  rw [List.length_append] at l
  by_cases z : i≤u.length
  · rw [List.take_append_of_le_length z]
    exact f i z p
  have j := g (i-u.length) (by omega) (by omega)
  have q := e (i-u.length)
  rw [Nat.add_sub_of_le (by omega : u.length≤i)] at q
  rw [q,ones_append,← Nat.add_assoc h]
  rwa [Nat.add_assoc,Nat.add_sub_of_le (by omega : u.length≤i)] at j

def passesFour (P : Nat → Nat → Prop) (u v w z : Word) :=
  passes P 0 0 u ∧ passes P u.length (ones u) v ∧
  passes P (u.length+v.length) (ones u+ones v) w ∧
  passes P (u.length+v.length+w.length) (ones u+ones v+ones w) z

theorem pass_four (P : Nat → Nat → Prop) (u v w z : Word) :
    passes P 0 0 (joinFour u v w z) ↔ passesFour P u v w z := by
  simp only [joinFour,passesFour,pass_pair,List.length_append,ones_append,Nat.zero_add,and_assoc]

theorem pass_iff (e : matchesWord x w) :
    passes P 0 0 w ↔ ∀ i≤w.length, 0<i → P i (oddCount i x) := by
  exact forall_congr' (fun i => forall_congr' fun l => by
    rw [prefix_count e l,Nat.zero_add,Nat.zero_add])

theorem four_test (l : (joinFour u v w z).length=t)
    (n : ones (joinFour u v w z)=h) (p : x<2^t) :
    (passesFour P u v w z ∧ fourSum (factor t h) u v w z%2^t=x) ↔
    (matchesWord x (joinFour u v w z) ∧ ∀ i≤t, 0<i → P i (oddCount i x)) := by
  rw [← pass_four,four_match l p n,and_comm]
  refine and_congr_right fun e => ?_
  rw [pass_iff e,l]

def endsAt (t i h : Nat) := if i=t then 3^h<2^i else 2^i<3^h

theorem end_iff (h : 2≤x) (p : 0<t) (l : t≤447) :
    FirstAt t x ↔ ∀ i≤t, 0<i → endsAt t i (oddCount i x) := by
  constructor
  · rintro ⟨a,b⟩ i r z
    unfold endsAt
    split
    next e => subst i;exact WordComparison.drops b
    next e =>
      apply Nat.lt_of_le_of_ne _ (unequal z _)
      exact timely447 x h i (by omega) (fun j m => a j (by omega))
  intro g
  have a : ∀ i<t, x≤walk i x := by
    intro i r
    rcases Nat.eq_zero_or_pos i with rfl|z
    · exact Nat.le_refl _
    have c := g i (by omega) z
    rw [endsAt,ite_eq_right (by omega)] at c
    exact Nat.le_of_not_gt fun b => Nat.not_lt_of_ge (Nat.le_of_lt c) (WordComparison.drops b)
  have c := g t (Nat.le_refl _) p
  rw [endsAt,ite_eq_left rfl] at c
  refine ⟨a,Nat.lt_of_not_ge fun w => Nat.not_lt_of_ge (timely447 x h t l ?_) c⟩
  intro i z
  rcases Nat.lt_or_eq_of_le z with r|rfl
  · exact a i r
  exact w

end Collatz.DropScan
