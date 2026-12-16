import Collatz.StreamStorage

/-!
# Does every remaining wire matter?

Here is a lower bound on the whole-input circuit. The
paired lifts $x$ and $x+2^d$ have opposite next parities.
At **every** undecided surviving prefix there is a common
high part which distinguishes the next two choices.

Indeed, the child taking a rise survives. The other child
still has too few rises to guarantee success. If both children
are still waiting, their rise counts are different. In every
case the two children have different states in our minimal
machine. Since we can stay undecided through any length
$d<s$, each of the first $s$ ordinary input bits can affect
the output, even though the question asks for just one bit.
-/

namespace Collatz.Survival

open Coverage

variable {k H s d x y : Nat}

theorem child (ok : ¬Contracts d x) (rise : oddCount (d+1) x=oddCount d x+1) :
    ¬Contracts (d+1) x := by
  rintro ⟨i,l,fail⟩
  by_cases p : i≤d
  · exact ok ⟨i,p,fail⟩
  have a : 2^d≤3^oddCount d x := alive ok
  rw [show i=d+1 by omega,rise,Nat.pow_succ,Nat.pow_succ] at fail
  omega

theorem different (l : d+1≤k) (s : Nat)
    (ok : ¬Contracts (d+1) x) (low : 3^oddCount (d+1) y<2^k)
    (diff : oddCount (d+1) x≠oddCount (d+1) y) :
    state k s (d+1) x≠state k s (d+1) y := by
  by_cases fail : Contracts (d+1) y
  · exact (mixed l s ok fail).2
  rw [live_state k s ok,live_state k s fail,label,label,ite_eq_right (Nat.not_le_of_gt low)]
  split
  · simp
  · exact fun same => diff (Bands.Key.wait.inj same).1

theorem branch (a : Date k H s) (l : d+1≤k) (ok : ¬Contracts d x)
    (wait : 3^oddCount d x<2^k) :
    ∃ u, u<2^(k-(d+1)) ∧ ¬(query k (d+1) x u ↔ query k (d+1) (x+2^d) u) := by
  apply Classical.byContradiction
  intro none
  have same : state k s (d+1) x=state k s (d+1) (x+2^d) := by
    apply (fixed a l).mp
    intro u small
    exact Classical.byContradiction fun bad => none ⟨u,small,bad⟩
  obtain ⟨f,g⟩ := Modification.binary_lifts d x
  rcases Nat.mod_two_eq_zero_or_one (walk d x) with bit|bit
  · have next := (BandRecord.grow_lift d x).mpr (Coverage.growing.mpr ok)
    have e : oddCount d (x+2^d)=oddCount d x := by simpa using (walk_lift d x 1).2
    have rise := child (Coverage.growing.mp next) (by omega)
    exact different l s rise (by rwa [f,bit,Nat.add_zero]) (by omega) same.symm
  · have rise := child ok (by omega)
    exact different l s rise (y:=x+2^d) (by rwa [g,bit,Nat.sub_self,Nat.add_zero]) (by omega) same

theorem wires (a : Date k H s) (bit : d<s) :
    ∃ x u, x<2^d ∧ u<2^(k-(d+1)) ∧
      ¬(query k (d+1) x u ↔ query k (d+1) (x+2^d) u) := by
  have good : Good d (min d H) := by
    rcases Nat.le_total d H with l|l
    · rw [Nat.min_eq_left l]
      exact Nat.pow_le_pow_left (by decide) _
    rw [Nat.min_eq_right l]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a.start
  obtain ⟨x,small,alive,eq⟩ := realize (Nat.min_le_left _ _) good
  have wait : 3^oddCount d x<2^k := by
    rw [eq]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)) a.low
  obtain ⟨u,j,p⟩ := branch a (Nat.le_trans bit a.dates.2.1) alive wait
  exact ⟨_,u,small,j,p⟩

end Collatz.Survival
