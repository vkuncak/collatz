import Collatz.StreamNotice
import Collatz.FirstWinner
import Collatz.SmallRivals
import Collatz.SameSource

/-!
# The same edge measures the delay of a discovery

What does the tree have to do with [first appearances
in a table](Chapter21.html)? Fix a winning path to $y$
at date $s$. Its parent at $d$ attains the best multiplier
strictly before $s$. Indeed, some ordinary winner attains
that maximum, and none can lie between these two nodes.

If the edge has gaps $i=s-d$ and $j$ rises, the ratio
of the earlier multiplier to the winning one is exactly
$2^i/3^j$. This reads the quantity used to decide how
many periods of starts suffice for a new height from
the very same labels that tell us when a rival arrives.
-/

namespace Collatz.Credit

open Multiplier

variable {d x s v : Nat}

theorem Edge.attains (e : Edge d x (s+1) v) :
    AtProfile s (walk (s+1) v) x d := by
  obtain ⟨u,t,f,b⟩ := profile_winner s (walk (s+1) v)
  have a : t≤d := by
    apply Nat.le_of_not_gt
    intro l
    have m := later_rises l b (e.1.1.trans f.2.1.symm)
    have n := later_rises (Nat.lt_succ_of_le f.1) e.2.1 f.2.1
    exact e.2.2.2 _ m n ⟨t,u,f.2.1,rfl,b⟩
  exact f.of_reverse (Nat.le_of_lt_succ e.later) e.1.1
    (AtProfile.comparison (winner_profile e.1.2.2) a (f.2.1.trans e.1.1.symm))

theorem Edge.profile (e : Edge d x s v) :
    Multiplier.previous s (walk s v)=3^oddCount d x*2^(s-d) := by
  cases s with
  | zero => have := e.later;omega
  | succ s =>
    have g := e.attains.2.2
    have a := Nat.le_of_lt e.later
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d)
    rw [Multiplier.previous,Nat.mul_left_comm (2^d),← g,
      Nat.mul_left_comm (2^d),← Nat.pow_add,Nat.add_sub_of_le a,Nat.pow_succ']
    ac_rfl

end Collatz.Credit
