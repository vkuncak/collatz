import Collatz.DropNative
import Collatz.SharpFarey

/-!
# Chapter overview

The [preceding chapter](Chapter54.html) controlled the
effect of the added ones along a high path. What
happens if the path comes all the way down to 1?

Use exact $T$, start at $x>0$ and put $x_i=T^i x$.
For $t$ steps suppose the inputs $x_0,\ldots,x_{t-1}$
are **distinct and greater than 1** (`BandRecord.Simple`,
`ResidueBound.Before`). The endpoint $x_t$ is unrestricted.
Let $h$ count the odd inputs (`oddCount`). We have
$$
  1\le R_t=\frac{2^t x_t}{3^h x}<e .
$$
At the first visit to 1, $R_t$ is [Roosendaal's
residue](related-work.html#lit-growth). No assumption
that this visit happens is needed for the inequality.
The estimate is deliberately coarse. We need a factor
strictly below three.

Why three? A single [unsigned overflow](Chapter01A.html)
in the lower half of the word costs a factor greater than
three relative to the parity prediction. We can now
compare that loss with the **entire** preceding error
at every word width. Back in exact arithmetic the
[bit test](Chapter53.html) will have no missing cases.

We split the proof at the first input at or below
$2^{32}$. Below that threshold we reuse the first-drop
calculation and add a short compiled check through $2^{20}$.
Above it we count fewer exceptional starts by considering
remainders modulo three. The Mathlib proofs are linked
in the [result cards](results.html#r-global-correction).
-/

/-!
# Large drops from a finite deadline

For $2^{20}\le x\le2^{32}$ consider the first time
$j$ at which the trajectory drops below $x$
(`ResidueBound.First`). By the earlier
[compiled check](results.html#r-drop32), $j\le447$.
We can actually guarantee
$$
                       500 T^j x \le 499 x
$$
(`ResidueBound.first32`). This extra information lets
us add the costs of many successive drops.

The multiplier at a drop is below one. By the
[power gap](results.html#r-drop-through-447) at these lengths
(`DropScan.through447`) it is then below $400/401$.
All inputs until the drop are at least $x$, so the
outputs of the even steps are at least $2^{19}$.
The shifted bound `BandRecord.allowance` shows that
the actual endpoint retains a definite contraction,
even with the added ones. This argument needs a bound
on the time to the **first drop**, without a table of
times to 1 across the 32-bit interval.
-/

namespace Collatz.ResidueBound

open DropScan BandRecord WordGrowth

def First (x j : Nat) := walk j x < x ∧ ∀ i < j, x ≤ walk i x

theorem first {x t : Nat} (h : walk t x < x) :
    ∃ j ≤ t, First x j := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases u : ∀ i < t, x ≤ walk i x
    · exact ⟨t,Nat.le_refl _,h,u⟩
    apply Classical.byContradiction
    intro no
    apply u
    intro i l
    apply Nat.le_of_not_lt
    intro a
    obtain ⟨j,v,b⟩ := ih i l a
    exact no ⟨j,by omega,b⟩

theorem shrinking {x t : Nat} (lo : 2^20 ≤ x) (d : First x t) (time : t ≤ 447) :
    500 * walk t x ≤ 499 * x := by
  have high : Floor (2^19) t x := by
    intro i l e
    have a := d.2 i l
    rw [walk,orbit_succ]
    change 2^19 ≤ T (walk i x)
    rw [T,ite_eq_left e]
    omega
  have h := allowance high (Nat.le_refl (falls t x))
  have count := split_count t x
  rw [show t-falls t x=oddCount t x by omega] at h
  have fall := d.1
  have strict := Nat.lt_of_le_of_lt (TwoSided.backward t x)
    (Nat.mul_lt_mul_of_pos_left fall (Nat.two_pow_pos t))
  have gap := through447 t (oddCount t x) (by
    by_cases a : 0<t
    · exact a
    rw [show t=0 by omega] at fall
    exact False.elim (Nat.lt_irrefl x fall)) time (by omega) (Nat.lt_of_mul_lt_mul_right strict)
  have q := Nat.mul_le_mul_right (x+1) (show 401*3^oddCount t x ≤ 400*2^t by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc] at q
  have f : 1048131*(2^t*(walk t x+1)) ≤ 1048578*(3^oddCount t x*(x+1)) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (show 1048131 ≤ 2*(2^19+1)-falls t x by omega)) h
  have w : 500*(2^t*(walk t x+1)) ≤ 499*(2^t*(x+1)) := by omega
  rw [Nat.mul_left_comm,Nat.mul_left_comm 499] at w
  have := Nat.le_of_mul_le_mul_left w (Nat.two_pow_pos _)
  omega

theorem first32 {x : Nat} (lo : 2^20 ≤ x) (hi : x ≤ 2^32) :
    ∃ j ≤ 447, First x j ∧ 500 * walk j x ≤ 499 * x := by
  obtain ⟨t,l,a⟩ := ((deadline32 447).mpr (by decide)) x (by omega) hi
  obtain ⟨j,v,h⟩ := first a
  exact ⟨j,by omega,h,shrinking lo h (by omega)⟩

end Collatz.ResidueBound
