import Collatz.OneFallEstimate

/-!
# One visit in the entire rectangle

An error of one at the cutoff can hide a visit.
Could another row of the original table have reached
the same height? Could the same row have been there
before? Both answers are **no** for the one-fall path
above. Here is a useful comparison in ordinary heights.

For a visit of length $s<t$ with at least one halving,
[charging just one fall](results.html#r-sharp) gives
$$
  2^s(T^s(v)+1)\le 3^{s-1}(v+2).
$$
Moving the bound to time $t$ costs $2^{t-s}$ instead
of $3^{t-s}$. Just one step of slack suffices since
$2(v+2)\le3(x+1)$ for $v\le x$ and $x\ge1$.
If $s=t$, we need $v<x$ instead. Either way we get
an upper bound $3^{t-1}(x+1)$ in units of $2^{-t}$.
The true height plus one on the chosen row strictly
exceeds this bound, by `WordGrowth.shifted_lower`.

All-rise rivals have at least three steps of slack by
`Multiplier.single_short`. They fall short for the
same reason as in the multiplier comparison.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {a u m x s t v : Nat}

theorem earlier_paid (l : s<t) (g : 0<x) (b : v≤x) (p : 0<falls s v) :
    2^t*(walk s v+1) ≤ 3^(t-1)*(x+1) := by
  have := split_count s v
  have e := charged_upper (b:=1) p
  have q : 2*(v+2^1)≤3*(x+1) := by omega
  have d : 2^(t-s)*(v+2^1)≤3^(t-s)*(x+1) := by
    rw [show t-s=t-s-1+1 by omega,Nat.pow_succ 2,Nat.pow_succ 3,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) q
  calc
    _ = 2^(t-s)*(2^s*(walk s v+1)) := by
      rw [← Nat.mul_assoc,← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ 2^(t-s)*(3^(s-1)*(v+2^1)) := Nat.mul_le_mul_left _ e
    _ = 3^(s-1)*(2^(t-s)*(v+2^1)) := Nat.mul_left_comm ..
    _ ≤ 3^(s-1)*(3^(t-s)*(x+1)) := Nat.mul_le_mul_left _ d
    _ = _ := by rw [← Nat.mul_assoc,← Nat.pow_add, show s-1+(t-s)=t-1 by omega]

theorem much_earlier (l : s+3≤t) (b : v≤x) :
    2^t*(walk s v+1) ≤ 3^(t-1)*(x+1) := by
  have r : 2^(t-s)*3^s≤3^(t-1) := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (two_three _)) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = 2^(t-s)*(2^s*(walk s v+1)) := by
      rw [← Nat.mul_assoc,← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ 2^(t-s)*(3^s*(v+1)) := Nat.mul_le_mul_left _ (PeakTail.envelope ..)
    _ ≤ _ := by rw [← Nat.mul_assoc];exact Nat.mul_le_mul r (by omega)

theorem one_visit (g : 0<x) (p : falls t x=1)
    (h : ∀ v s, walk s v=walk t x → falls s v=0 → s+3≤t)
    (b : v≤x) (l : s≤t) (e : walk s v=walk t x) : v=x ∧ s=t := by
  have a := shifted_lower t x
  have := split_count t x
  rw [show oddCount t x=t-1 by omega,← e] at a
  by_cases z : falls s v=0
  · have := much_earlier (h v s e z) b
    omega
  have q : 0<falls s v := by omega
  by_cases j : s<t
  · have := earlier_paid j g b q
    omega
  have r : s=t := by omega
  subst s
  refine ⟨Nat.le_antisymm b (Nat.le_of_not_gt fun d => ?_),rfl⟩
  exact Nat.ne_of_lt (behind q p (by decide) (by omega)) e

theorem single_visit (f : x+1=2^a*m) (l : 2≤a) (b : m%2=1)
    (d : 2^(u+1) ∣ 3^a*m+1) (g : v≤x) (r : s≤a+1+u)
    (e : walk s v=walk (a+1+u) x) : v=x ∧ s=a+1+u := by
  have q := Nat.pow_le_pow_right (by decide : 0<2) l
  have j := Nat.le_mul_of_pos_right (2^a) (show 0<m by omega)
  exact one_visit (by omega) ((single_iff f b u).mpr d) (single_short f l b d) g r e

theorem single_least (f : x+1=2^a*m) (l : 2≤a) (b : m%2=1)
    (d : 2^(u+1) ∣ 3^a*m+1) :
    leastInput (a+1+u) (walk (a+1+u) x)=x := by
  obtain ⟨s,g,e⟩ := (least_spec (a+1+u) (walk (a+1+u) x)).1
  exact (single_visit f l b d (input_le (Nat.le_refl _) rfl) g e).1

end Collatz.Multiplier
