import Collatz.OddVisitors
import Collatz.Spacing
import Collatz.RecoveryRows

/-!
# The size of a possible exception

A binary period has length $2^n$. Can we give a shorter
range in which to look for an exception? We will use only
the number $e$ of **even** inputs. Let the original path
use $h$ odd inputs and $e$ even ones. A competing path from
$v\le x$ has $a\le h$ odd inputs and $f$ even ones. Write
$n=h+e$ and $s=a+f$. Put the two multipliers over a common
denominator $2^{n+s}$, with numerators
$$
          P=3^h2^s,\qquad Q=3^a2^n.
$$
For a winning word a different visit forces $Q<P$.
Indeed, if $Q\ge P$ then $s\le n$ and the word test
rules it out, including the tie from below. Equal
multipliers require equal clocks.

## How much does one missing odd step cost?

Use the following inequality for powers of two and three.
$$
      2^d<3^k \quad\Longrightarrow\quad
      2^k\le4(3^k-2^d).
$$
There is equality at $k=2,d=3$. This is the hypothesis
`Multiplier.GapBelow` in the core project.
[The Mathlib proof](results.html#r-power-below)
uses an effective bound on two logarithms and kernel
arithmetic for $1\le k\le683$.

When $s\le n$, take $k=h-a$, $d=n-s$ and multiply
by $3^a2^s$. When $s>n$, use $P\ge2Q$ directly.
In both cases this gives
$$
  3^a2^s2^{h-a}\le4(P-Q).
$$
Multiplying by $2^e$ puts exactly $Q2^f$ on the left.
This is where the visitor's even count disappears.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct WordGrowth

variable {n h a s v x k : Nat}

def GapBelow : Prop := ∀ k d : Nat, 2^d<3^k → 2^k≤4*(3^k-2^d)

theorem cost_gap (g : GapBelow) (q : a≤h)
    (b : 3^a*2^n<3^h*2^s) : 3^a*2^s*2^(h-a) ≤ 4*(3^h*2^s-3^a*2^n) := by
  rcases Nat.lt_or_ge n s with l|l
  · have u : 2*(3^a*2^n) ≤ 3^h*2^s := by
      rw [Nat.mul_left_comm,← Nat.pow_succ']
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) q)
        (Nat.pow_le_pow_right (by decide) l)
    refine Nat.le_trans ?_ (show 3^h*2^s ≤ _ by omega)
    rw [Nat.mul_right_comm]
    apply Nat.mul_le_mul_right
    exact Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 2≤3) _))
        (by rw [← Nat.pow_add,Nat.add_sub_of_le q];exact Nat.le_refl _)
  have i : 3^h*2^s=3^a*2^s*3^(h-a) := by
    rw [Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_of_le q]
  have j : 3^a*2^n=3^a*2^s*2^(n-s) := by
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le l]
  rw [i,j] at b ⊢
  rw [← Nat.mul_sub,Nat.mul_left_comm 4]
  exact Nat.mul_le_mul_left _ (g _ _ (Nat.lt_of_mul_lt_mul_left b))

theorem envelope_gap (g : GapBelow) (q : oddCount s v≤oddCount n x)
    (l : 3^oddCount s v*2^n<3^oddCount n x*2^s) :
    3^oddCount s v*2^n*2^falls s v ≤
      (3^oddCount n x*2^s-3^oddCount s v*2^n)*(4*2^falls n x) := by
  have := split_count s v
  have := split_count n x
  have i : n+falls s v=s+(oddCount n x-oddCount s v)+falls n x := by omega
  have h := Nat.mul_le_mul_right (2^falls n x) (cost_gap g q l)
  rw [Nat.mul_comm 4 (_-_),Nat.mul_assoc (_ - _)] at h
  apply Nat.le_trans _ h
  simp only [Nat.mul_assoc,← Nat.pow_add,i,Nat.add_assoc,Nat.le_refl]

/-!
# Comparing actual heights

Call the common height $y$. The shifted lower and upper
bounds from [Chapter 3](Chapter03.html) give
$$
  P(x+1)\ \le\ 2^{n+s}(y+1)\ \le\ Q(v+2^f)
  \ \le\ Q(x+2^f).
$$
Thus $(P-Q)x<Q2^f$. The missing odd steps are already
paid for, so $x<4\cdot 2^e$. Every prefix has at most
$e$ even steps, giving a single sufficient condition
for all prefixes at once (`Multiplier.odd_all_falls`).

For example any winning word with three falls is
safe for $x\ge32$, no matter how many rises it has.
The inequality is only a necessary condition for
an exception. It gives no example of one.
-/

theorem meet_cost (e : walk s v=walk n x) (u : v≤x) :
    3^oddCount n x*2^s*(x+1) ≤ 3^oddCount s v*2^n*(x+2^falls s v) := by
  calc
    _ = 2^s*(3^oddCount n x*(x+1)) := by ac_rfl
    _ ≤ 2^s*(2^n*(walk n x+1)) := Nat.mul_le_mul_left _
      (Nat.le_trans (Nat.le_add_right _ _) (shifted_lower n x))
    _ = 2^n*(2^s*(walk s v+1)) := by rw [e];ac_rfl
    _ ≤ 2^n*(3^oddCount s v*(v+2^falls s v)) := Nat.mul_le_mul_left _ (envelope s v)
    _ = 3^oddCount s v*2^n*(v+2^falls s v) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem smaller_exception (g : GapBelow) (b : v≤x) (q : oddCount s v≤oddCount n x)
    (e : walk s v=walk n x) (l : 3^oddCount s v*2^n<3^oddCount n x*2^s) :
    x<4*2^falls n x := by
  have u := envelope_gap g q l
  have z := meet_cost e b
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at z
  apply Nat.lt_of_mul_lt_mul_left (a:=3^oddCount n x*2^s-3^oddCount s v*2^n)
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right x (Nat.le_of_lt l)
  omega

theorem odd_from_falls (g : GapBelow) (p : ¬Loss x n) (large : 4*2^falls n x≤x) :
    OddMinimum x n := by
  intro v s b q e
  rcases Nat.lt_or_ge (3^oddCount s v*2^n) (3^oddCount n x*2^s) with l|l
  · exact (Nat.not_lt_of_ge large (smaller_exception g b q e l)).elim
  have t : s≤n := by
    apply Nat.le_of_not_gt
    intro f
    exact Nat.not_lt_of_ge l (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) q))
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) f)
        (Nat.pow_pos (by decide))))
  have j := Nat.le_antisymm l (Nat.le_of_not_gt (fun a => p ⟨v,s,t,q,e,Or.inl a⟩))
  exact ⟨Nat.le_antisymm b (Nat.le_of_not_gt (fun a =>
    p ⟨v,s,t,q,e,Or.inr ⟨j,a⟩⟩)),(tie_counts t j).1⟩

theorem odd_all_falls (g : GapBelow) (p : ¬Loss x n) (large : 4*2^falls n x≤x) :
    OddPrefixes x n :=
  fun i l => odd_from_falls g (no_loss_prefix p l) (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Spacing.monotone l x))) large)

end Collatz.Multiplier
