import Collatz.QuietBound

/-!
# Finding the largest relative gain

For a fixed time $i$ one need only consider starts
$$
                     1\le s\le 2^{b+1+i}.
$$
Indeed, subtract multiples of $2^{b+1+i}$ until reaching
the least positive representative $s$ of the class of
the original start $x$. The low $b+1$ bits agree for
$i$ steps, including the endpoint. This follows from
the [class description](Chapter53.html).

This time compare **unshifted** values. If two positive
integers have the same parity and $x\ge s$, then
$T(x)/T(s)\le x/s$. Even steps preserve the ratio and
an odd step adds one to both tripled numbers before
division. Induction gives
$$
                 \frac{T^i x}{x}\le\frac{T^i s}{s}
$$
(`Quiet.least_ratio`). If no cycle overflows, combine
the two reductions. The largest gain is attained for
some $i<2^b$ and some $s$ in the range above
(`Quiet.finite`). These are finite limits. At 64 bits
the time limit alone makes direct enumeration infeasible.
-/

namespace Collatz.Quiet

open Digit Overflow

variable {b t x i : Nat}

theorem smallest {x d : Nat} (pos : 0<x) (dp : 0<d) :
    ∃ s, 0<s ∧ s≤d ∧ s≤x ∧ s%d=x%d := by
  by_cases h : x<d
  · exact ⟨x,pos,Nat.le_of_lt h,Nat.le_refl _,rfl⟩
  by_cases e : x%d=0
  · exact ⟨d,dp,Nat.le_refl _,Nat.le_of_not_lt h,by rw [e,Nat.mod_self]⟩
  exact ⟨x%d,by omega,Nat.le_of_lt (Nat.mod_lt x dp),Nat.mod_le _ _,Nat.mod_mod ..⟩

theorem least_ratio {s : Nat} (z : ZeroRun b t x) (sx : s≤x)
    (h : s%2^(b+1+t)=x%2^(b+1+t)) :
    ZeroRun b t s ∧ ∀ i≤t, s*walk i x≤x*walk i s := by
  have w := class_iff (b:=b) (Nat.mod_lt x (Nat.two_pow_pos (b+1))) t
  have lift : shadow (b+1) t (x%2^(b+1)) s :=
    (w s).mp (h.trans ((w x).mpr z.trace))
  refine ⟨quiet (quiet_low z) lift,fun k u => ?_⟩
  have par (i : Nat) (l : i<k) : walk i x%2=walk i s%2 := by
    have y := (z.trace i (by omega)).trans (lift i (by omega)).symm
    have d := congrArg (·%2) y
    rw [Digit.parity (by omega), Digit.parity (by omega)] at d
    exact d
  exact ratio (s:=0) (by decide) sx par (Nat.le_of_eq (Nat.mul_comm _ _))

theorem compact (z : ZeroRun b t x) (pos : 0<x) :
    ∃ s, 0<s ∧ s≤2^(b+1+t) ∧ ZeroRun b t s ∧ s*walk t x ≤ x*walk t s := by
  obtain ⟨s,sp,sl,sx,h⟩ := smallest pos (Nat.two_pow_pos (b+1+t))
  obtain ⟨a,c⟩ := least_ratio z sx h
  exact ⟨s,sp,sl,a,c _ (Nat.le_refl _)⟩

theorem finite (no : ¬Wraps b) (z : ZeroRun b t x) (pos : 0<x) :
    ∃ i<2^b, ∃ s, 0<s ∧ s≤2^(b+1+i) ∧ ZeroRun b i s ∧ s*walk t x ≤ x*walk i s := by
  obtain ⟨i,l,h,u⟩ := early_peak no z
  obtain ⟨s,a,c,e,v⟩ := compact (z.shorter h) pos
  exact ⟨i,l,s,a,c,e,Nat.le_trans (Nat.mul_le_mul_left _ u) v⟩

def PeakBy (b n : Nat) : Prop :=
  ∀ x > 0, ∀ t, ZeroRun b t x → ∃ i<n, i≤t ∧ walk t x≤walk i x

theorem PeakBy.lower {n : Nat} (h : PeakBy b n) : ¬Unbounded b := by
  intro unbd
  obtain ⟨x,l,t,z,q⟩ := unbd (2^n)
  obtain ⟨i,v,_,u⟩ := h x l t z
  exact Nat.not_le_of_gt q (Nat.le_trans u (Nat.le_trans (doubles i x)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt v)))))

end Collatz.Quiet
