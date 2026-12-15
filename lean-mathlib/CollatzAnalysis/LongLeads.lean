import CollatzAnalysis.Accurate
import CollatzAnalysis.Cofactor
import Collatz.SharedDates

/-!
# A large lead at a common height

The rows of `Reversals` are distinct and in the same escaping
component. They need not all meet for the first time at the
same target. The ordered dates are for **every sufficiently
late** target on one fixed path. The threshold for joining
the path may depend on all the chosen rows.
-/

namespace CollatzAnalysis.Survival

open Collatz Multiplier FirstRows LastSource

variable {x k d C L : ℕ}

theorem common_reversals (b : 40*d+642≤k) (p : x<2^k) (e : Escapes T x)
    (g : GapThrough L C) (c : C<2^(d+5)) :
    JointIn x k ∨ OrderedDates x k (2^d) L :=
  (joint_or_many b p e g c).imp_right (fun h => h.dates p)

theorem uniform_leads (b : 40*d+642≤k) (p : x<2^k) (e : Escapes T x)
    (lo : 5≤d) :
    JointIn x k ∨ OrderedDates x k (2^d) (1300*(d-5)) := by
  apply common_reversals b p e (Cofactor.distance _)
  rw [show 10+1300*(d-5)/1300=d+5 by omega]
  have := Nat.two_pow_pos (d+5)
  omega

/-- At unbounded scales the required lead exceeds the number of pairs. -/
theorem large_leads (D : ℕ) :
    ∃ d, D≤d ∧ ∀ {k x}, 40*d+642≤k → x<2^k → Escapes T x →
      JointIn x k ∨ OrderedDates x k (2^d) (2^d) := by
  obtain ⟨L,b,g⟩ := Comparison.arbitrarily_good (2^D)
  have p := lt_of_lt_of_le (Nat.two_pow_pos _) b
  let d := L.log2
  have l : D≤d := (Nat.le_log2 p.ne').mpr b
  have f : 2^d≤L := Nat.log2_self_le p.ne'
  have h : L<2^(d+1) := Nat.lt_log2_self
  have u : L+1<2^(d+5) := lt_of_le_of_lt h
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have a : GapThrough (2^d) (L+1) :=
    fun t j r w s e => g t j r (w.trans f) s e
  exact ⟨d,l,fun b p e => common_reversals b p e a u⟩

/-- With Rhin's estimate there is a power lower bound at every large scale. -/
theorem rhin_leads (rh : RhinTwo) (b : 40*d+642≤k) (p : x<2^k) (e : Escapes T x)
    (l : 14≤d) :
    JointIn x k ∨ OrderedDates x k (2^d) (2^(d/14)) := by
  have t : 2≤2^(d/14) := Nat.one_lt_two_pow (by omega)
  apply common_reversals b p e (Comparison.rhin_gap rh t)
  rw [← Nat.pow_mul, Nat.pow_add 2 d 5]
  have u := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d/14*14≤d)
  have := Nat.two_pow_pos d
  omega

end CollatzAnalysis.Survival
