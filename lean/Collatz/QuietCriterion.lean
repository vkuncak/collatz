import Collatz.QuietPower
import Collatz.QuietPeak

/-!
# One return, or arbitrarily large growth

It suffices to find **one** run with bit $b$ clear
where the endpoint is larger than the start and has
the same low $b+1$ bits (`Quiet.GainReturn`). The
projected residues form a lap. By the ratio comparison
a lap without overflow could never do this. Conversely,
one lap with overflow lifts to just such an exact
segment. So the following are equivalent.

1. Some unsigned cycle overflows.
2. Some exact segment returns to the same low bits
   with a gain, keeping bit $b$ clear.
3. The gains on exact runs with this bit clear have
   no finite upper bound.

In particular there is no intermediate case with
unbounded gains but no exponentially growing families.
See `Quiet.return_iff` and `Quiet.equivalence`. The core
proofs show where the multiplier estimate
(`Overflow.SmallError`) enters. The companion
[Mathlib proof](results.html#r-quiet-height) supplies
it from Chapter 55, including the two earlier compiled
checks in exact arithmetic.
-/

namespace Collatz.Quiet

open Digit Overflow

variable {b x p q : Nat}

theorem Climb.rises {i n : Nat} (a : Climb b p q n x)
    (t : 0<i) (l : i≤n) : x < walk i x := by
  apply Nat.lt_of_not_ge
  intro h
  have lim := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 10≤11) (q*i))
    (Nat.pow_le_pow_left h p)
  exact Nat.not_lt_of_ge lim (a.2.2 i t l)

theorem Wraps.families (small : SmallError b) (a : Wraps b) :
    ∃ p>0, ∃ q>0, Families b p q := by
  obtain ⟨_,p,h,lap,hit⟩ := a
  exact ⟨p,h,_,hit,from_lap small h lap hit⟩

theorem Families.unbounded (hp : 0<p) (hq : 0<q) (a : Families b p q) :
    Unbounded b := by
  intro K
  obtain ⟨x,l,_,z,h⟩ := a.doublings hp (Nat.succ_pos K)
  have w : K≤2^(q*(K+1)) := Nat.le_trans (Nat.le_of_lt (by
    have := Nat.le_mul_of_pos_left (K+1) hq
    omega : K<q*(K+1))) (Nat.le_of_lt Nat.lt_two_pow_self)
  exact ⟨x,l,_,z,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ w) h⟩

theorem equivalence (small : SmallError b) : Wraps b ↔ Unbounded b := by
  constructor
  · intro a
    obtain ⟨p,hp,q,hq,g⟩ := a.families small
    exact g.unbounded hp hq
  intro h
  apply Classical.byContradiction
  intro no
  obtain ⟨x,l,t,z,c⟩ := h (2^(2^b))
  exact Nat.not_lt_of_ge (Nat.le_of_lt (bounded no l z)) c

theorem peak_iff (small : SmallError b) :
    ¬Wraps b ↔ PeakBy b (2^b) := by
  refine ⟨fun no _ _ _ z => early_peak no z,fun a h => a.lower ?_⟩
  exact (equivalence small).mp h

def GainReturn (b : Nat) : Prop :=
  ∃ x > 0, ∃ t, ZeroRun b t x ∧ x%2^(b+1) = walk t x%2^(b+1) ∧ x<walk t x

theorem return_iff (small : SmallError b) : Wraps b ↔ GainReturn b := by
  constructor
  · rintro ⟨r,p,h,lap,hit⟩
    have size : r<2^b := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
      rw [← lap,orbit_succ]
      exact Wrap.lower
    let s := seed b r p + 2^(b+1+p)*1
    have sp : 0<s := Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
    have a : shadow (b+1) p r s := realize (Nat.lt_of_lt_of_le size
      (Nat.pow_le_pow_right (by decide) (by omega))) p 1
    refine ⟨s,sp,p,quiet size a,(a 0 (by omega)).trans (lap.symm.trans
      (a p (by omega)).symm),?_⟩
    have gain := lap_gain small h lap ((hit_iff b p r).mp hit)
    have eq : Wrap.odds (b+1) p r * p ≤ p*oddCount p s := by
      rw [shadow_count a,Nat.mul_comm]
      exact Nat.le_refl _
    have l := steep gain eq sp h
    apply Nat.lt_of_not_ge
    intro rev
    exact Nat.not_lt_of_ge (Nat.mul_le_mul (Nat.pow_le_pow_left
      (by decide : 10≤11) _) (Nat.pow_le_pow_left rev _)) l
  rintro ⟨x,_,t,z,s,rise⟩
  apply Classical.byContradiction
  intro no
  have pos : 0<t := by cases t with
    | zero => exact False.elim (Nat.lt_irrefl _ rise)
    | succ n => omega
  exact Nat.not_le_of_gt rise (lap_drop no z pos
    ((z.trace t (Nat.le_refl _)).symm.trans s.symm))

end Collatz.Quiet
