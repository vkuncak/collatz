import Collatz.StreamNoTicket
import Collatz.InverseCertificate
import Collatz.Adjacent

/-!
# A test and its range of validity

`Credit.Meeting` asks whether a smaller positive start
arrives at our $d$-th height by its own time $d+c$.
This includes **any earlier meeting** with the same
allowance. Append the rest of the path from there.

The direct test (`Credit.test`) compares the least
ancestor in the finite inverse tree with the actual
start. On the whole range $X\ge P$, this gives exactly
the periodic multiplier test. Thus the table at
$P,\ldots,2P-1$ suffices forever. Check $1,\ldots,P-1$
directly if needed. As usual, a meeting rules out the
least counterexample, by transferring convergence from
the smaller start. It need not exhibit a drop from $X$
within the deadline.
-/

namespace Collatz.Credit

open Multiplier

variable {d c x v s r i j u : Nat}

def test (d c x : Nat) : Bool := decide (leastInput (d+c) (walk d x)<x)

theorem test_spec (p : 0<x) : test d c x=true ↔ Meeting d c x := by
  rw [test,decide_eq_true_eq]
  constructor
  · intro q
    obtain ⟨s,b,e⟩ := (least_spec (d+c) (walk d x)).1
    exact ⟨_,_,Competitor.positive_source e (walk_pos p d),q,b,e⟩
  rintro ⟨v,s,_,q,b,e⟩
  exact Nat.lt_of_le_of_lt (input_le b e) q

theorem Meeting.later (h : Meeting i j x) (a : i≤d) (b : j≤c) : Meeting d c x := by
  obtain ⟨v,s,p,l,t,e⟩ := h
  refine ⟨v,s+(d-i),p,l,by omega,?_⟩
  exact (orbit_add T s (d-i) v).trans ((congrArg (walk (d-i)) e).trans
    ((orbit_add T i (d-i) x).symm.trans (by rw [Nat.add_sub_of_le a])))

theorem Meeting.eliminate (h : Meeting d c x)
    (smaller : ∀ v, 0<v → v<x → Reaches T v 1) : Reaches T x 1 := by
  obtain ⟨v,s,p,l,_,e⟩ := h
  exact reaches_one_of_merger e.symm (smaller v p l)

theorem high_iff (gap : PowerGap.Separation) (l : Matched c r) (a : stride d r≤x) :
    Meeting d c x ↔ byTime d c x := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm,period l]
  simpa using exact_meeting gap l d z (u:=1) (by decide)

theorem high_copies (gap : PowerGap.Separation) (l : Matched c r) (a : stride d r≤x)
    (u : Nat) : Meeting d c (x+stride d r*u) ↔ Meeting d c x := by
  rw [high_iff gap l (show stride d r≤x+stride d r*u by omega),copies l,high_iff gap l a]

theorem plateau (p : 2^c<3^r) (q : 3^r<2^(c+1)) (d x : Nat) :
    byTime d c x ↔ byTime d (c+1) x := by
  have a : Matched c r := ⟨by omega,q⟩
  have b : Matched (c+1) r := by
    constructor
    · rw [Nat.pow_succ];omega
    rw [Nat.pow_succ]
    omega
  rw [clocks a,clocks b]

theorem flat (gap : PowerGap.Separation) (a : stride d 3≤x) :
    (Meeting d 3 x ↔ Meeting d 4 x) ∧ (Meeting d 4 x ↔ Meeting d 5 x) := by
  have b : stride d 2≤x := Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 3^2≤3^3)) a
  rw [high_iff gap (show Matched 3 2 by decide) b,
    high_iff gap (show Matched 4 2 by decide) b,
    high_iff gap (show Matched 5 3 by decide) a]
  exact three_four_five d x

end Collatz.Credit
